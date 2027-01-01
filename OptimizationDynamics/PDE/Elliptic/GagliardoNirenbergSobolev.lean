/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Multidimensional Loomis–Whitney and Gagliardo–Nirenberg–Sobolev Inequalities (1 ≤ p < d)

Formalizes Evans §5.6.1 / Brezis Thm. 9.9 on `Fin d → ℝ` for **all dimensions `d ≥ 1`** and
**all exponents `1 ≤ p < d`** (plus the endpoint `d = 1, p = 1`), with critical Sobolev
conjugate `p* = d p / (d - p)`:

1. **Generalized Hölder inequality on `ℝ≥0∞` (`lintegral_finset_prod_le`)**:
   for any nonempty `s : Finset ι` and `AEMeasurable` functions `f i : α → ℝ≥0∞`:
   `∫⁻ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫⁻ x, f i x ^ s.card ∂μ) ^ (s.card)⁻¹`.
2. **Exact `d`-D Loomis–Whitney inequality (`loomis_whitney_lintegral`, ALL `d ≥ 2`)**:
   for any `g : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞`:
   `∫⁻ x, ∏ i, g i (i.removeNth x) ≤ ∏ i, (∫⁻ y, g i y ^ (n + 1)) ^ (n + 1)⁻¹`.
3. **Sharp `p = 1` Gagliardo–Nirenberg–Sobolev inequality (`gns_p1_lintegral`, ALL `d ≥ 2`)**:
   for compactly supported `C¹` `u`, extended to all of `W^{1,1}(ℝ^d)` in `gns_p1_w11_lintegral`
   and `gns_p1_w11_sum_le` (sharp constants `1 / 2` and `1 / (2 * d)`).
4. **General `1 < p < d` Gagliardo–Nirenberg–Sobolev inequality (`gns_lp_lintegral`, ALL `d ≥ 2`)**:
   for compactly supported `C¹` `u`, extended to all of `W^{1,p}(ℝ^d)` in `gns_lp_w1p_lintegral`
   with exact constant `γ / (2 * d)`.
5. **Dimension `d = 1` endpoint (`gns_d1_p1_linfty_cc`, `gns_d1_p1_w11_linfty`)**:
   `‖u‖_{L^∞(ℝ)} ≤ (1 / 2) * ‖u'‖_{L¹(ℝ)}` for both `C_c¹(ℝ)` and full `W^{1,1}(ℝ)`!
6. **Full `W^{1,p}(ℝ^d)` density extension** via `ContDiffBump` mollification, exact weak-derivative
   commutation `∂_i (η_n ⋆ u) = η_n ⋆ g_i`, Young/Jensen `L^p` bound, smooth cutoffs `χ_{n+1}`,
   Lebesgue differentiation (`ae_convolution_tendsto_right_of_locallyIntegrable`), and Fatou!

Background references: [evans2010] and [brezis2011].
-/

@[expose] public section

set_option linter.style.longFile 1800

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev

/-- Partial derivative `∂_i u(x) := fderiv ℝ u x (Pi.single i 1)` on `Fin d → ℝ`. -/
def partialDeriv {d : ℕ} (u : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- The critical Sobolev conjugate `p* := d * p / (d - p)`. -/
def sobolevConj (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) * p / ((d : ℝ) - p)

/-- The Gagliardo–Nirenberg–Sobolev exponent `γ := p * (d - 1) / (d - p)`. -/
def gnsGamma (d : ℕ) (p : ℝ) : ℝ := p * ((d : ℝ) - 1) / ((d : ℝ) - p)

lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, ENNReal.mul_rpow_of_nonneg _ _ hr, ih, Finset.prod_insert hat]

lemma ennreal_geom_mean_le_arith_mean {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ≥0∞) :
    ∏ i : Fin d, a i ^ ((d : ℝ)⁻¹) ≤ ((d : ℝ≥0∞)⁻¹) * ∑ i : Fin d, a i := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases htop : ∃ i : Fin d, a i = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hsum : ∑ i : Fin d, a i = ⊤ :=
      eq_top_iff.mpr (hi₀ ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
    have hd_inv_ne0 : (d : ℝ≥0∞)⁻¹ ≠ 0 := by simp [ENNReal.natCast_ne_top d]
    rw [hsum, ENNReal.mul_top hd_inv_ne0]; exact le_top
  · push Not at htop
    have hr := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
      (w := fun _ : Fin d ↦ (d : ℝ)⁻¹)
      (z := fun i : Fin d ↦ (a i).toReal)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hd_pos.ne'])
      (fun _ _ ↦ ENNReal.toReal_nonneg)
    have hL : ∏ i : Fin d, a i ^ ((d : ℝ)⁻¹) =
        ENNReal.ofReal (∏ i : Fin d, (a i).toReal ^ ((d : ℝ)⁻¹)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal (htop i)]
    have hR : ((d : ℝ≥0∞)⁻¹) * ∑ i : Fin d, a i =
        ENNReal.ofReal (∑ i : Fin d, (d : ℝ)⁻¹ * (a i).toReal) := by
      rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (htop i)).symm
    rw [hL, hR]; exact ENNReal.ofReal_le_ofReal hr

/-- **Generalized Hölder inequality on `ℝ≥0∞`** for any nonempty finite product `s`
and any measure `μ`:
`∫⁻ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫⁻ x, f i x ^ s.card ∂μ) ^ (s.card)⁻¹`. -/
@[main_result, folklore]
theorem lintegral_finset_prod_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∏ i ∈ s, f i x ∂μ ≤
      ∏ i ∈ s, (∫⁻ x, f i x ^ (s.card : ℝ) ∂μ) ^ ((s.card : ℝ)⁻¹) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · set k : ℕ := t.card
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast Finset.card_pos.mpr ht
      have hcard : (insert a t).card = k + 1 := Finset.card_insert_of_notMem hat
      rw [hcard]
      set p : ℝ := (k : ℝ) + 1
      set q : ℝ := ((k : ℝ) + 1) / (k : ℝ)
      have hp_pos : 0 < p := by positivity
      have hq_pos : 0 < q := by positivity
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        exact ⟨by dsimp [p]; linarith, by dsimp [p, q]; field_simp [hk_pos.ne']; ring⟩
      have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, AEMeasurable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hprod_m : AEMeasurable (fun x ↦ ∏ i ∈ t, f i x) μ := by
        have hgen : ∀ (u : Finset ι), (∀ i ∈ u, AEMeasurable (f i) μ) →
            AEMeasurable (fun x ↦ ∏ i ∈ u, f i x) μ := fun u ↦ by
          induction u using Finset.induction_on with
          | empty => intro _; simp
          | @insert b u' hbu ihu =>
            intro hu'
            have heq : (fun x ↦ ∏ i ∈ insert b u', f i x) =
                fun x ↦ f b x * ∏ i ∈ u', f i x := funext fun x ↦ Finset.prod_insert hbu
            rw [heq]
            exact (hu' b (Finset.mem_insert_self b u')).mul
              (ihu fun i hi ↦ hu' i (Finset.mem_insert_of_mem hi))
        exact hgen t hft
      have h1 : ∫⁻ x, ∏ i ∈ insert a t, f i x ∂μ ≤
          (∫⁻ x, f a x ^ p ∂μ) ^ (1 / p) *
          (∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ) ^ (1 / q) := by
        have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
          funext fun x ↦ Finset.prod_insert hat
        rw [heq]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hfa hprod_m
      have hpow_prod : ∀ x, (∏ i ∈ t, f i x) ^ q = ∏ i ∈ t, f i x ^ q := fun x ↦
        ennreal_finset_prod_rpow t (fun i ↦ f i x) hq_pos.le
      have hih := ih ht (fun i x ↦ f i x ^ q) (fun i hi ↦ (hft i hi).pow_const q)
      have h2 : ∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ ≤
          ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ ((k : ℝ)⁻¹) := by
        calc ∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ
            = ∫⁻ x, ∏ i ∈ t, f i x ^ q ∂μ := by simp_rw [hpow_prod]
          _ ≤ ∏ i ∈ t, (∫⁻ x, (f i x ^ q) ^ (k : ℝ) ∂μ) ^ ((k : ℝ)⁻¹) := hih
          _ = ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ ((k : ℝ)⁻¹) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              congr 1; refine lintegral_congr fun x ↦ ?_
              rw [← ENNReal.rpow_mul, show q * (k : ℝ) = p by dsimp [p, q]; field_simp [hk_pos.ne']]
      have h3 : (∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ) ^ (1 / q) ≤
          ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ (p⁻¹) := by
        calc (∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ) ^ (1 / q)
            ≤ (∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ ((k : ℝ)⁻¹)) ^ (1 / q) :=
              ENNReal.rpow_le_rpow h2 (by positivity)
          _ = ∏ i ∈ t, ((∫⁻ x, f i x ^ p ∂μ) ^ ((k : ℝ)⁻¹)) ^ (1 / q) :=
              ennreal_finset_prod_rpow t _ (by positivity)
          _ = ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ (p⁻¹) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← ENNReal.rpow_mul]
              congr 1; dsimp [p, q]; field_simp [hk_pos.ne']
      rw [Finset.prod_insert hat, show ((k + 1 : ℕ) : ℝ) = p by push_cast; rfl]
      calc ∫⁻ x, ∏ i ∈ insert a t, f i x ∂μ
          ≤ (∫⁻ x, f a x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ) ^ (1 / q) := h1
        _ ≤ (∫⁻ x, f a x ^ p ∂μ) ^ (p⁻¹) * ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ (p⁻¹) := by
            rw [one_div]; exact mul_le_mul_of_nonneg_left h3 zero_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp

private theorem loomis_whitney_base
    (g : Fin 2 → (Fin 1 → ℝ) → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin 2 → ℝ, ∏ i : Fin 2, g i (i.removeNth x)
      ≤ ∏ i : Fin 2, (∫⁻ y : Fin 1 → ℝ, g i y ^ ((1 : ℕ) : ℝ)) ^ (((1 : ℕ) : ℝ)⁻¹) := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
    have hlhs : ∫⁻ x : Fin 2 → ℝ, ∏ i : Fin 2, g i (i.removeNth x) =
        ∫⁻ p : ℝ × (Fin 1 → ℝ), g 0 p.2 * g 1 (fun _ ↦ p.1) := by
      have heq := hmp.symm.lintegral_comp_emb e.measurableEmbedding
        (fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, g i (i.removeNth x))
      rw [← heq]
      refine lintegral_congr fun ⟨x₀, y⟩ ↦ ?_
      rw [Fin.prod_univ_two]
      have h0 : (0 : Fin 2).removeNth (e (x₀, y)) = y := by
        ext j; simp [e, Fin.removeNth]
      have h1 : (1 : Fin 2).removeNth (e (x₀, y)) = fun _ ↦ x₀ := by
        ext j; fin_cases j; simp [e, Fin.removeNth]
      rw [h0, h1]
    have hprod_eq : ∫⁻ p : ℝ × (Fin 1 → ℝ), g 0 p.2 * g 1 (fun _ ↦ p.1) =
        (∫⁻ x₀ : ℝ, g 1 (fun _ ↦ x₀)) * (∫⁻ y : Fin 1 → ℝ, g 0 y) := by
      have hcomm : (fun p : ℝ × (Fin 1 → ℝ) ↦ g 0 p.2 * g 1 (fun _ ↦ p.1)) =
          fun p ↦ g 1 (fun _ ↦ p.1) * g 0 p.2 := funext fun _ ↦ mul_comm _ _
      rw [hcomm, show (volume : Measure (ℝ × (Fin 1 → ℝ))) = volume.prod volume from rfl]
      exact lintegral_prod_mul
        ((hg 1).comp (Measurable.of_eval fun _ ↦ measurable_id)).aemeasurable
        (hg 0).aemeasurable
    rw [hlhs, hprod_eq, Fin.prod_univ_two]
    have he1 : ∫⁻ y : Fin 1 → ℝ, g 1 y = ∫⁻ x₀ : ℝ, g 1 (fun _ ↦ x₀) := by
      have hm1 := volume_preserving_funUnique (Fin 1) ℝ
      have := hm1.symm.lintegral_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding (g 1)
      exact this.symm
    rw [← he1]
    simp only [Nat.cast_one, ENNReal.rpow_one, inv_one]
    exact le_of_eq (mul_comm _ _)

private lemma lintegral_piFinSuccAbove_zero {m : ℕ}
    (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Fin (m + 1) → ℝ, F x =
      ∫⁻ x' : Fin m → ℝ, ∫⁻ x₀ : ℝ, F (Fin.cons x₀ x') := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have heq := hmp.symm.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.measurableEmbedding F
  rw [← heq, show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl]
  have hcons : ∀ p : ℝ × (Fin m → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm p =
        Fin.cons p.1 p.2 := fun p ↦ by
    ext k; refine Fin.cases ?_ ?_ k <;> simp
  have h1 : (fun p : ℝ × (Fin m → ℝ) ↦
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm p)) =
      fun p ↦ F (Fin.cons p.1 p.2) := funext fun p ↦ by rw [hcons]
  rw [h1]
  have hm : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ F (Fin.cons p.1 p.2)) := by
    refine hF.comp (Measurable.of_eval fun k ↦ ?_)
    refine Fin.cases measurable_fst (fun l ↦ (measurable_pi_apply l).comp measurable_snd) k
  exact lintegral_prod_symm (fun p : ℝ × (Fin m → ℝ) ↦ F (Fin.cons p.1 p.2)) hm.aemeasurable

private lemma loomis_whitney_step (n : ℕ)
    (ih : ∀ (g : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin (n + 2) → ℝ, ∏ i : Fin (n + 2), g i (i.removeNth x)
        ≤ ∏ i : Fin (n + 2),
            (∫⁻ y : Fin (n + 1) → ℝ, g i y ^ ((n + 1 : ℕ) : ℝ)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
    (g : Fin (n + 3) → (Fin (n + 2) → ℝ) → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin (n + 3) → ℝ, ∏ i : Fin (n + 3), g i (i.removeNth x)
      ≤ ∏ i : Fin (n + 3),
          (∫⁻ y : Fin (n + 2) → ℝ, g i y ^ ((n + 2 : ℕ) : ℝ)) ^ (((n + 2 : ℕ) : ℝ)⁻¹) := by
    let m : ℕ := n + 2
    have hm_pos : (0 : ℝ) < m := by positivity
    have hcons_c : ∀ (j : Fin m) (x' : Fin m → ℝ),
        Measurable (fun x₀ : ℝ ↦ (Fin.cons x₀ (j.removeNth x') : Fin (n + 2) → ℝ)) := fun j x' ↦
      Measurable.of_eval fun k ↦ by
        refine Fin.cases ?_ ?_ k
        · exact measurable_id
        · intro l; exact measurable_const
    have hprod_m : Measurable (fun x : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), g i (i.removeNth x)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp
        (Measurable.of_eval fun l ↦ measurable_pi_apply (i.succAbove l))
    have hlhs : ∫⁻ x : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), g i (i.removeNth x) =
        ∫⁻ x' : Fin m → ℝ, g 0 x' *
          ∫⁻ x₀ : ℝ, ∏ j : Fin m, g j.succ (Fin.cons x₀ (j.removeNth x')) := by
      rw [lintegral_piFinSuccAbove_zero
        (fun x : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), g i (i.removeNth x)) hprod_m]
      refine lintegral_congr fun x' ↦ ?_
      have heq : (fun x₀ : ℝ ↦
            ∏ i : Fin (m + 1), g i (i.removeNth (Fin.cons (α := fun _ ↦ ℝ) x₀ x'))) =
          fun x₀ ↦ g 0 x' *
            ∏ j : Fin m, g j.succ (Fin.cons (α := fun _ ↦ ℝ) x₀ (j.removeNth x')) := by
        funext x₀
        rw [Fin.prod_univ_succ]
        have h0 : (0 : Fin (m + 1)).removeNth (Fin.cons (α := fun _ ↦ ℝ) x₀ x') = x' := by
          ext j; simp [Fin.removeNth]
        rw [h0]; congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : j.succ.removeNth (Fin.cons (α := fun _ ↦ ℝ) x₀ x') =
            Fin.cons (α := fun _ ↦ ℝ) x₀ (j.removeNth x') := by
          ext k; refine Fin.cases ?_ ?_ k
          · simp [Fin.removeNth, Fin.succAbove_ne_zero_zero]
          · intro l; simp [Fin.removeNth, Fin.succ_succAbove_succ]
        rw [hj]
      rw [heq]
      exact lintegral_const_mul (g 0 x') (Finset.measurable_prod Finset.univ fun j _ ↦
        (hg j.succ).comp (hcons_c j x'))
    let h : Fin m → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun j z ↦
      (∫⁻ x₀ : ℝ, g j.succ (Fin.cons x₀ z) ^ (m : ℝ)) ^ ((m : ℝ)⁻¹)
    have hh_m : ∀ j, Measurable (h j) := fun j ↦ by
      refine Measurable.pow_const ?_ _
      have hcons_sw : Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
          (Fin.cons p.2 p.1 : Fin (n + 2) → ℝ)) :=
        Measurable.of_eval fun k ↦ by
          refine Fin.cases ?_ ?_ k
          · exact measurable_snd
          · intro l; exact (measurable_pi_apply l).comp measurable_fst
      exact (((hg j.succ).comp hcons_sw).pow_const _).lintegral_prod_right
    have hinner : ∀ x' : Fin m → ℝ,
        ∫⁻ x₀ : ℝ, ∏ j : Fin m, g j.succ (Fin.cons x₀ (j.removeNth x')) ≤
          ∏ j : Fin m, h j (j.removeNth x') := fun x' ↦ by
      have hm_j : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          AEMeasurable (fun x₀ : ℝ ↦ g j.succ (Fin.cons x₀ (j.removeNth x'))) volume :=
        fun j _ ↦ ((hg j.succ).comp (hcons_c j x')).aemeasurable
      simpa [h, Fintype.card_fin] using
        lintegral_finset_prod_le Finset.univ_nonempty
          (fun (j : Fin m) x₀ ↦ g j.succ (Fin.cons x₀ (j.removeNth x'))) hm_j
    let p : ℝ := (m : ℝ)
    let q : ℝ := (m : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hq_pos : 0 < q := by positivity
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp [p, m]; exact_mod_cast (by omega : 1 < n + 2), ?_⟩
      dsimp [p, q, m]; push_cast
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]
      ring
    have hhold : ∫⁻ x' : Fin m → ℝ, g 0 x' * ∏ j : Fin m, h j (j.removeNth x') ≤
        (∫⁻ x' : Fin m → ℝ, g 0 x' ^ p) ^ (1 / p) *
        (∫⁻ x' : Fin m → ℝ, (∏ j : Fin m, h j (j.removeNth x')) ^ q) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Fin m → ℝ)) hpq
        (hg 0).aemeasurable
        (Finset.measurable_prod Finset.univ fun j _ ↦ (hh_m j).comp
          (Measurable.of_eval fun l ↦ measurable_pi_apply (j.succAbove l))).aemeasurable
    have hih := ih (fun j z ↦ h j z ^ q) (fun j ↦ (hh_m j).pow_const q)
    have hfact_j : ∀ j : Fin m,
        ∫⁻ z : Fin (n + 1) → ℝ, (h j z ^ q) ^ ((n + 1 : ℕ) : ℝ) =
          ∫⁻ y : Fin m → ℝ, g j.succ y ^ (m : ℝ) := fun j ↦ by
      have heq_p : q * ((n + 1 : ℕ) : ℝ) = (m : ℝ) := by
        dsimp [q]; field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
      have hsimp : ∀ z, (h j z ^ q) ^ ((n + 1 : ℕ) : ℝ) =
          ∫⁻ x₀ : ℝ, g j.succ (Fin.cons x₀ z) ^ (m : ℝ) := fun z ↦ by
        dsimp [h]
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, heq_p,
          inv_mul_cancel₀ hm_pos.ne', ENNReal.rpow_one]
      simp_rw [hsimp]
      exact (lintegral_piFinSuccAbove_zero (fun y : Fin (n + 2) → ℝ ↦ g j.succ y ^ (m : ℝ))
        ((hg j.succ).pow_const _)).symm
    have htail : (∫⁻ x' : Fin m → ℝ, (∏ j : Fin m, h j (j.removeNth x')) ^ q) ^ (1 / q) ≤
        ∏ j : Fin m, (∫⁻ y : Fin m → ℝ, g j.succ y ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) := by
      calc (∫⁻ x' : Fin m → ℝ, (∏ j : Fin m, h j (j.removeNth x')) ^ q) ^ (1 / q)
          = (∫⁻ x' : Fin m → ℝ, ∏ j : Fin m, h j (j.removeNth x') ^ q) ^ (1 / q) := by
              congr 1; refine lintegral_congr fun x' ↦
                ennreal_finset_prod_rpow Finset.univ _ hq_pos.le
        _ ≤ (∏ j : Fin m,
              (∫⁻ z : Fin (n + 1) → ℝ, (h j z ^ q) ^ ((n + 1 : ℕ) : ℝ)) ^
                (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (1 / q) :=
              ENNReal.rpow_le_rpow hih (by positivity)
        _ = ∏ j : Fin m,
              ((∫⁻ y : Fin m → ℝ, g j.succ y ^ (m : ℝ)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (1 / q) := by
              simp_rw [hfact_j]
              exact ennreal_finset_prod_rpow Finset.univ _ (by positivity)
        _ = ∏ j : Fin m, (∫⁻ y : Fin m → ℝ, g j.succ y ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [← ENNReal.rpow_mul]
              congr 1; dsimp [q]; field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    rw [Fin.prod_univ_succ]
    have hstep1 : ∫⁻ x' : Fin m → ℝ, g 0 x' *
          ∫⁻ x₀ : ℝ, ∏ j : Fin m, g j.succ (Fin.cons x₀ (j.removeNth x')) ≤
        ∫⁻ x' : Fin m → ℝ, g 0 x' * ∏ j : Fin m, h j (j.removeNth x') :=
      lintegral_mono fun x' ↦ mul_le_mul' le_rfl (hinner x')
    have hstep3 : (∫⁻ x' : Fin m → ℝ, g 0 x' ^ p) ^ (1 / p) *
          (∫⁻ x' : Fin m → ℝ, (∏ j : Fin m, h j (j.removeNth x')) ^ q) ^ (1 / q) ≤
        (∫⁻ y : Fin m → ℝ, g 0 y ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) *
          ∏ j : Fin m, (∫⁻ y : Fin m → ℝ, g j.succ y ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) := by
      have hp_eq : (1 : ℝ) / p = (m : ℝ)⁻¹ := one_div (m : ℝ)
      rw [hp_eq]
      exact mul_le_mul' le_rfl htail
    exact ((le_of_eq hlhs).trans hstep1).trans (hhold.trans hstep3)

/-- **Unconditional `d`-Dimensional Loomis–Whitney Inequality** (`d = n + 2 ≥ 2`):
for any nonnegative measurable functions `g : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞`:
`∫⁻ x, ∏ i, g i (i.removeNth x) ≤ ∏ i, (∫⁻ y, g i y ^ (n + 1)) ^ (n + 1)⁻¹`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.6.1, Theorem 1 (Loomis–Whitney / GNS)"
  (relation := adapted)]
theorem loomis_whitney_lintegral (n : ℕ)
    (g : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin (n + 2) → ℝ, ∏ i : Fin (n + 2), g i (i.removeNth x)
      ≤ ∏ i : Fin (n + 2),
          (∫⁻ y : Fin (n + 1) → ℝ, g i y ^ ((n + 1 : ℕ) : ℝ)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
  induction n with
  | zero => exact loomis_whitney_base g hg
  | succ n ih => exact loomis_whitney_step n ih g hg

/-- **1D compactly supported FTC bound with sharp constant `1 / 2`**. -/
lemma abs_le_half_lintegral_partialDeriv {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (i : Fin d) (x : Fin d → ℝ) :
    ‖u x‖ₑ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
      ∫⁻ t : ℝ, ‖partialDeriv u i (Function.update x i t)‖ₑ := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : Fin d → ℝ)
  set A : ℝ := max (|x i| + 1) (R + 1)
  have hA_lo : -A ≤ x i := by
    have : |x i| ≤ A := le_trans (by linarith) (le_max_left _ _)
    linarith [(abs_le.mp this).1]
  have hA_hi : x i ≤ A := by
    have : |x i| ≤ A := le_trans (by linarith) (le_max_left _ _)
    linarith [(abs_le.mp this).2]
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith [abs_nonneg (x i)]) (le_max_left _ _)
  have hu_lo : u (Function.update x i (-A)) = 0 := by
    by_contra hne
    have hmem := hR (subset_tsupport u hne)
    rw [mem_closedBall_zero_iff] at hmem
    have hi : |(-A : ℝ)| ≤ R := by
      have := norm_le_pi_norm (Function.update x i (-A)) i
      simp only [Function.update_self, Real.norm_eq_abs] at this
      exact this.trans hmem
    have hRA : R < A := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [abs_neg, abs_of_pos hA_pos] at hi
    linarith
  have hu_hi : u (Function.update x i A) = 0 := by
    by_contra hne
    have hmem := hR (subset_tsupport u hne)
    rw [mem_closedBall_zero_iff] at hmem
    have hi : |A| ≤ R := by
      have := norm_le_pi_norm (Function.update x i A) i
      simp only [Function.update_self, Real.norm_eq_abs] at this
      exact this.trans hmem
    have hRA : R < A := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [abs_of_pos hA_pos] at hi
    linarith
  let γ : ℝ → (Fin d → ℝ) := Function.update x i
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (Pi.single i (1 : ℝ)) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji; simpa [γ, Function.update_self, Pi.single_eq_same] using hasDerivAt_id' t
    · simpa [γ, Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const t (x j)
  have hc_d : ∀ t : ℝ, HasDerivAt (u ∘ γ) (partialDeriv u i (γ t)) t := fun t ↦
    ((hu.differentiable (by decide) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_d t)
  have hc_c : Continuous (fun t : ℝ ↦ partialDeriv u i (γ t)) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      ((hu.continuous_fderiv (by decide)).comp (by
        rw [continuous_pi_iff]; intro j
        by_cases hji : j = i
        · subst hji; simpa [γ] using continuous_id'
        · simpa [γ, Function.update_of_ne hji] using continuous_const))
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -A) (b := x i)
    (fun t _ ↦ hc_d t) (hc_c.intervalIntegrable _ _)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x i) (b := A)
    (fun t _ ↦ hc_d t) (hc_c.intervalIntegrable _ _)
  have hu_at : u (γ (x i)) = u x := by simp [γ]
  have hb1 : |u x| ≤ ∫ t in Ioc (-A) (x i), |partialDeriv u i (γ t)| := by
    calc |u x| = |u (γ (x i)) - u (γ (-A))| := by rw [hu_at, hu_lo, sub_zero]
      _ = |∫ t in (-A)..(x i), partialDeriv u i (γ t)| := by rw [hftc1]; rfl
      _ ≤ ∫ t in (-A)..(x i), |partialDeriv u i (γ t)| :=
          intervalIntegral.abs_integral_le_integral_abs hA_lo
      _ = ∫ t in Ioc (-A) (x i), |partialDeriv u i (γ t)| :=
          intervalIntegral.integral_of_le hA_lo
  have hb2 : |u x| ≤ ∫ t in Ioc (x i) A, |partialDeriv u i (γ t)| := by
    calc |u x| = |u (γ A) - u (γ (x i))| := by rw [hu_at, hu_hi, zero_sub, abs_neg]
      _ = |∫ t in (x i)..A, partialDeriv u i (γ t)| := by rw [hftc2]; rfl
      _ ≤ ∫ t in (x i)..A, |partialDeriv u i (γ t)| :=
          intervalIntegral.abs_integral_le_integral_abs hA_hi
      _ = ∫ t in Ioc (x i) A, |partialDeriv u i (γ t)| :=
          intervalIntegral.integral_of_le hA_hi
  have hreal : |u x| ≤ (1 / 2 : ℝ) * ∫ t in Ioc (-A) A, |partialDeriv u i (γ t)| := by
    have hadd : ∫ t in Ioc (-A) A, |partialDeriv u i (γ t)| =
        (∫ t in Ioc (-A) (x i), |partialDeriv u i (γ t)|) +
        (∫ t in Ioc (x i) A, |partialDeriv u i (γ t)|) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -A ≤ A),
        ← intervalIntegral.integral_of_le hA_lo,
        ← intervalIntegral.integral_of_le hA_hi]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc_c.abs.intervalIntegrable _ _) (hc_c.abs.intervalIntegrable _ _)).symm
    linarith
  have he : ENNReal.ofReal (∫ t in Ioc (-A) A, |partialDeriv u i (γ t)|) =
      ∫⁻ t in Ioc (-A) A, ‖partialDeriv u i (γ t)‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hc_c.abs.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun t ↦ (Real.enorm_eq_ofReal_abs _).symm
  calc ‖u x‖ₑ = ENNReal.ofReal |u x| := Real.enorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in Ioc (-A) A, |partialDeriv u i (γ t)|) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ t in Ioc (-A) A, ‖partialDeriv u i (γ t)‖ₑ := by
        rw [ENNReal.ofReal_mul (by norm_num), he]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ t : ℝ, ‖partialDeriv u i (γ t)‖ₑ :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le

/-- **Sharp `p = 1` Gagliardo–Nirenberg–Sobolev Inequality** (ALL `d = n + 2 ≥ 2`):
`(∫⁻ x, ‖u x‖ₑ ^ (d / (d - 1))) ^ ((d - 1) / d) ≤
  (1 / 2) * ∏ i : Fin d, (∫⁻ x, ‖partialDeriv u i x‖ₑ) ^ (1 / d)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.6.1, Theorem 1 (Gagliardo–Nirenberg–Sobolev)"
  (relation := adapted)]
theorem gns_p1_lintegral {n : ℕ} {u : (Fin (n + 2) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    let d := n + 2
    (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
        (((n + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∏ i : Fin d, (∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ) ^ ((d : ℝ)⁻¹) := by
  intro d
  have h1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  let g : Fin d → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun i y ↦
    (ENNReal.ofReal (1 / 2 : ℝ) *
      ∫⁻ t : ℝ, ‖partialDeriv u i (i.insertNth t y)‖ₑ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)
  have hpd_m : ∀ i : Fin d, Measurable (partialDeriv u i) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.measurable.comp
      (hu.continuous_fderiv (by decide)).measurable
  have hg_m : ∀ i : Fin d, Measurable (g i) := fun i ↦ by
    refine Measurable.pow_const (measurable_const.mul ?_) _
    have hm : Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
        ‖partialDeriv u i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin d ↦ ℝ) i).symm
          (p.2, p.1))‖ₑ) :=
      ((hpd_m i).comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin d ↦ ℝ) i).symm.measurable.comp
        (measurable_snd.prodMk measurable_fst))).enorm
    exact hm.lintegral_prod_right
  have hpt : ∀ x : Fin d → ℝ,
      ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ ∏ i : Fin d, g i (i.removeNth x) := fun x ↦ by
    have hprod_u : ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        ∏ _i : Fin d, ‖u x‖ₑ ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_comm, div_eq_mul_inv, mul_comm]
    rw [hprod_u]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have h1 := abs_le_half_lintegral_partialDeriv hu hcs i x
    have hupd : ∀ t : ℝ, Function.update x i t = i.insertNth t (i.removeNth x) := fun t ↦ by
      ext k
      by_cases hki : k = i
      · subst hki; simp [Function.update_self]
      · rw [Function.update_of_ne hki]
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
    have h1' : ‖u x‖ₑ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        ∫⁻ t : ℝ, ‖partialDeriv u i (i.insertNth t (i.removeNth x))‖ₑ := by
      simpa only [hupd] using h1
    exact h1'
  have hlw := loomis_whitney_lintegral n g hg_m
  have hfg : ∀ i : Fin d,
      ∫⁻ y : Fin (n + 1) → ℝ, g i y ^ ((n + 1 : ℕ) : ℝ) =
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ := fun i ↦ by
    have hs : ∀ y, g i y ^ ((n + 1 : ℕ) : ℝ) =
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ t : ℝ, ‖partialDeriv u i (i.insertNth t y)‖ₑ := fun y ↦ by
      dsimp [g]; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ h1_pos.ne', ENNReal.rpow_one]
    simp_rw [hs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin d ↦ ℝ) i
    let ei := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin d ↦ ℝ) i).symm
    have heq := hmp.symm.lintegral_comp_emb ei.measurableEmbedding
      (fun x : Fin d → ℝ ↦ ‖partialDeriv u i x‖ₑ)
    rw [← heq, show (volume : Measure (ℝ × (Fin (n + 1) → ℝ))) = volume.prod volume from rfl]
    exact (lintegral_prod_symm (fun a : ℝ × (Fin (n + 1) → ℝ) ↦ ‖partialDeriv u i (ei a)‖ₑ)
      ((hpd_m i).comp ei.measurable).enorm.aemeasurable).symm
  have hmain : ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      ∏ i : Fin d, (ENNReal.ofReal (1 / 2 : ℝ) *
        ∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
    calc _ ≤ ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, g i (i.removeNth x) := lintegral_mono hpt
      _ ≤ ∏ i : Fin d, (∫⁻ y, g i y ^ ((n + 1 : ℕ) : ℝ)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := hlw
      _ = _ := Finset.prod_congr rfl fun i _ ↦ by rw [hfg i]
  calc (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
          (((n + 1 : ℕ) : ℝ) / (d : ℝ))
      ≤ (∏ i : Fin d, (ENNReal.ofReal (1 / 2 : ℝ) *
          ∫⁻ x, ‖partialDeriv u i x‖ₑ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^
          (((n + 1 : ℕ) : ℝ) / (d : ℝ)) := ENNReal.rpow_le_rpow hmain (by positivity)
    _ = ∏ i : Fin d, (ENNReal.ofReal (1 / 2 : ℝ) *
          ∫⁻ x, ‖partialDeriv u i x‖ₑ) ^ ((d : ℝ)⁻¹) := by
        rw [ennreal_finset_prod_rpow Finset.univ _ (by positivity)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul]; congr 1; field_simp [h1_pos.ne']
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
          ∏ i : Fin d, (∫⁻ x, ‖partialDeriv u i x‖ₑ) ^ ((d : ℝ)⁻¹) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hd_pos.le), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ hd_pos.ne', ENNReal.rpow_one]

/-- **Sharp `p = 1` Gagliardo–Nirenberg–Sobolev AM–GM corollary** (`C = 1 / (2 * d)`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.9, Gagliardo–Nirenberg–Sobolev inequality"
  (relation := adapted)]
theorem gns_p1_sum_le {n : ℕ} {u : (Fin (n + 2) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    let d := n + 2
    (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
        (((n + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
      ENNReal.ofReal (1 / (2 * (d : ℝ))) *
        ∑ i : Fin d, ∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ := by
  intro d
  have hd_pos : (0 : ℝ) < d := by positivity
  have hgm := ennreal_geom_mean_le_arith_mean (d := d) (by omega)
    (fun i ↦ ∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ)
  have h1 := gns_p1_lintegral hu hcs
  have hc : ENNReal.ofReal (1 / 2 : ℝ) * (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (2 * (d : ℝ))) := by
    rw [show (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((d : ℝ)⁻¹) by
          rw [ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
            ∏ i : Fin d, (∫⁻ x, ‖partialDeriv u i x‖ₑ) ^ ((d : ℝ)⁻¹) := h1
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
          ((d : ℝ≥0∞)⁻¹ * ∑ i : Fin d, ∫⁻ x, ‖partialDeriv u i x‖ₑ) :=
        mul_le_mul_of_nonneg_left hgm zero_le
    _ = ENNReal.ofReal (1 / (2 * (d : ℝ))) * ∑ i : Fin d, ∫⁻ x, ‖partialDeriv u i x‖ₑ := by
        rw [← mul_assoc, hc]

/-- Exact `C¹` derivative of `r ↦ |r| ^ γ` for any `γ > 1`. -/
lemma hasDerivAt_abs_rpow {γ : ℝ} (hγ : 1 < γ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ γ) (γ * |r| ^ (γ - 1) * (if 0 ≤ r then 1 else -1)) r := by
  by_cases h0 : r = 0
  · subst h0
    have hval : γ * |(0 : ℝ)| ^ (γ - 1) * (if (0 : ℝ) ≤ 0 then 1 else -1) = 0 := by
      simp [Real.zero_rpow (by linarith : γ - 1 ≠ 0)]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ, ‖t⁻¹ • (|0 + t| ^ γ - |(0 : ℝ)| ^ γ)‖ ≤ |t| ^ (γ - 1) := fun t ↦ by
      by_cases ht : t = 0
      · simp [ht, Real.zero_rpow (by linarith : γ - 1 ≠ 0)]
      · simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : γ ≠ 0), sub_zero,
          smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) γ)]
        rw [show |t| ^ γ = |t| * |t| ^ (γ - 1) by
          conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
          rw [Real.rpow_add (abs_pos.mpr ht), Real.rpow_one]]
        rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have hc : Continuous (fun t : ℝ ↦ |t| ^ (γ - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (γ - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : γ - 1 ≠ 0)] using hc.continuousAt.tendsto (x := (0 : ℝ))
    exact ht0.mono_left nhdsWithin_le_nhds
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hev : (fun s : ℝ ↦ |s| ^ γ) =ᶠ[𝓝 r] fun s : ℝ ↦ (-s) ^ γ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [abs_of_neg hs]
      have hd := (hasDerivAt_neg r).rpow_const (p := γ)
        (Or.inl (by linarith : -r ≠ 0))
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [ite_eq_right (not_le.mpr hlt), abs_of_neg hlt]; ring
    · have hev : (fun s : ℝ ↦ |s| ^ γ) =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ γ := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [abs_of_pos hs]
      have hd := (hasDerivAt_id r).rpow_const (p := γ) (Or.inl hgt.ne')
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [ite_eq_left hgt.le, abs_of_pos hgt]; dsimp only [id]; ring

lemma contDiff_abs_rpow {γ : ℝ} (hγ : 1 < γ) : ContDiff ℝ 1 (fun r : ℝ ↦ |r| ^ γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_abs_rpow hγ r).differentiableAt, ?_⟩
  have hdeq : deriv (fun r : ℝ ↦ |r| ^ γ) =
      fun r : ℝ ↦ γ * |r| ^ (γ - 1) * (if 0 ≤ r then 1 else -1) :=
    funext fun r ↦ (hasDerivAt_abs_rpow hγ r).deriv
  rw [hdeq, continuous_iff_continuousAt]
  intro r
  by_cases h0 : r = 0
  · subst h0
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc : Continuous (fun t : ℝ ↦ γ * |t| ^ (γ - 1)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have ht : Tendsto (fun t : ℝ ↦ γ * |t| ^ (γ - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : γ - 1 ≠ 0)] using hc.continuousAt.tendsto (x := 0)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (Iio_mem_nhds hε))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hv := hδb ht
    rw [Real.dist_eq, show γ * |(0 : ℝ)| ^ (γ - 1) * (if (0 : ℝ) ≤ 0 then 1 else -1) = 0 by
      simp [Real.zero_rpow (by linarith : γ - 1 ≠ 0)], sub_zero, abs_mul,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg t) _))]
    have hsgn : |if (0 : ℝ) ≤ t then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [hsgn, mul_one]; exact hv
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hev : (fun t : ℝ ↦ γ * |t| ^ (γ - 1) * (if 0 ≤ t then 1 else -1)) =ᶠ[𝓝 r]
          fun t : ℝ ↦ -(γ * (-t) ^ (γ - 1)) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        rw [abs_of_neg ht, ite_eq_right (not_le.mpr ht)]; ring
      exact ((continuous_const.mul
        (continuous_neg.rpow_const fun _ ↦ Or.inr (by linarith))).neg.continuousAt
        ).congr hev.symm
    · have hev : (fun t : ℝ ↦ γ * |t| ^ (γ - 1) * (if 0 ≤ t then 1 else -1)) =ᶠ[𝓝 r]
          fun t : ℝ ↦ γ * t ^ (γ - 1) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        rw [abs_of_pos ht, ite_eq_left ht.le]; ring
      exact ((continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).continuousAt
        ).congr hev.symm

set_option maxHeartbeats 400000 in
-- Kernel reduction over Hölder + chain rule + ENNReal cancellation for general 1 < p < d.
/-- **Unconditional General `1 < p < d` Gagliardo–Nirenberg–Sobolev Inequality** (ALL `d ≥ 2`):
for any compactly supported `C¹` `u : (Fin d → ℝ) → ℝ` and `1 < p < d`, with
`p* = d * p / (d - p)` and `γ = p * (d - 1) / (d - p)`:
**`(∫⁻ x, ‖u x‖ₑ ^ p*) ^ p*⁻¹ ≤
  ENNReal.ofReal (γ / (2 * d)) * ∑ i : Fin d, (∫⁻ x, ‖partialDeriv u i x‖ₑ ^ p) ^ p⁻¹`!**
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.6.1, Theorem 1 (Gagliardo–Nirenberg–Sobolev)"
  (relation := adapted)]
theorem gns_lp_lintegral {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpd : p < ((n + 2 : ℕ) : ℝ))
    {u : (Fin (n + 2) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    let d := n + 2
    let pStar := sobolevConj d p
    let γ := gnsGamma d p
    (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar) ^ pStar⁻¹ ≤
      ENNReal.ofReal (γ / (2 * (d : ℝ))) *
        ∑ i : Fin d, (∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ ^ p) ^ p⁻¹ := by
  intro d pStar γ
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hsub_pos : 0 < (d : ℝ) - p := sub_pos.mpr hpd
  have hp_pos : 0 < p := by linarith
  have hγ_gt1 : 1 < γ := by
    dsimp [γ, gnsGamma]
    rw [one_lt_div hsub_pos]
    have hd_eq : (d : ℝ) - 1 = (n : ℝ) + 1 := by dsimp [d]; push_cast; ring
    have hd_eq2 : (d : ℝ) = (n : ℝ) + 2 := by dsimp [d]; push_cast; rfl
    rw [hd_eq, hd_eq2]; nlinarith
  have hγ_pos : 0 < γ := by linarith
  have hpS_pos : 0 < pStar := by dsimp [pStar, sobolevConj]; positivity
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp1, by dsimp [q]; field_simp [(sub_pos.mpr hp1).ne', hp_pos.ne']; ring⟩
  have hexp_lhs : γ * ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) = pStar := by
    dsimp [γ, gnsGamma, pStar, sobolevConj]
    have hdm1 : (d : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by dsimp [d]; push_cast; ring
    rw [hdm1]; field_simp [h1_pos.ne', hsub_pos.ne']
  have hexp_rhs : (γ - 1) * q = pStar := by
    dsimp [γ, gnsGamma, q, pStar, sobolevConj]
    have hgm1 : p * ((d : ℝ) - 1) / ((d : ℝ) - p) - 1 =
        (d : ℝ) * (p - 1) / ((d : ℝ) - p) := by
      field_simp [hsub_pos.ne']; ring
    rw [hgm1]; field_simp [(sub_pos.mpr hp1).ne', hsub_pos.ne']
  let v : (Fin d → ℝ) → ℝ := fun x ↦ |u x| ^ γ
  have hv_c1 : ContDiff ℝ 1 v := (contDiff_abs_rpow hγ_gt1).comp hu
  have hv_cs : HasCompactSupport v :=
    hcs.comp_left (g := fun s : ℝ ↦ |s| ^ γ) (by simp [Real.zero_rpow hγ_pos.ne'])
  have hpd_v : ∀ i x,
      ‖partialDeriv v i x‖ₑ ≤ ENNReal.ofReal γ * (‖partialDeriv u i x‖ₑ * ‖u x‖ₑ ^ (γ - 1)) := by
    intro i x
    have hdu := (hu.differentiable (by decide) x).hasFDerivAt
    have hd_comp : HasFDerivAt v
        ((γ * |u x| ^ (γ - 1) * (if 0 ≤ u x then 1 else -1)) • fderiv ℝ u x) x :=
      (hasDerivAt_abs_rpow hγ_gt1 (u x)).comp_hasFDerivAt x hdu
    have heq : partialDeriv v i x =
        (γ * |u x| ^ (γ - 1) * (if 0 ≤ u x then 1 else -1)) * partialDeriv u i x := by
      unfold partialDeriv; rw [hd_comp.fderiv]; simp only [smul_apply, smul_eq_mul]
    rw [heq, Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul]
    have hsgn : |if (0 : ℝ) ≤ u x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [hsgn, mul_one, abs_of_pos hγ_pos,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _),
      mul_assoc, ENNReal.ofReal_mul hγ_pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg (u x)) _),
      mul_comm (ENNReal.ofReal (|u x| ^ (γ - 1))) _,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u x)) (by linarith : 0 ≤ γ - 1),
      ← Real.enorm_eq_ofReal_abs (u x), ← Real.enorm_eq_ofReal_abs (partialDeriv u i x)]
  have hgns1 := gns_p1_sum_le hv_c1 hv_cs
  have hL_eq : (∫⁻ x : Fin d → ℝ, ‖v x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
        (((n + 1 : ℕ) : ℝ) / (d : ℝ)) =
      (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar) ^ (((n + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    congr 1; refine lintegral_congr fun x ↦ ?_
    dsimp [v]
    rw [Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) γ),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u x)) hγ_pos.le,
      ← ENNReal.rpow_mul, hexp_lhs, ← Real.enorm_eq_ofReal_abs]
  have hpd_m : ∀ i : Fin d, Measurable (partialDeriv u i) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.measurable.comp
      (hu.continuous_fderiv (by decide)).measurable
  set U : ℝ≥0∞ := (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar) ^ pStar⁻¹
  set G : ℝ≥0∞ := ∑ i : Fin d, (∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ ^ p) ^ p⁻¹
  have hR_le : ∀ i : Fin d,
      ∫⁻ x : Fin d → ℝ, ‖partialDeriv v i x‖ₑ ≤
        ENNReal.ofReal γ * (∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ ^ p) ^ p⁻¹ *
          U ^ (γ - 1) := fun i ↦ by
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Fin d → ℝ)) hpq
      (hpd_m i).enorm.aemeasurable
      (hu.continuous.enorm.measurable.pow_const (γ - 1)).aemeasurable
    have hU_eq : (∫⁻ x : Fin d → ℝ, (‖u x‖ₑ ^ (γ - 1)) ^ q) ^ (1 / q) = U ^ (γ - 1) := by
      have hp_eq : (1 / q) = (γ - 1) * pStar⁻¹ := by
        rw [one_div]; field_simp [hq_pos.ne', hpS_pos.ne']; linarith [hexp_rhs]
      have hl : ∫⁻ x : Fin d → ℝ, (‖u x‖ₑ ^ (γ - 1)) ^ q = ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar :=
        lintegral_congr fun x ↦ by rw [← ENNReal.rpow_mul, hexp_rhs]
      rw [hl, hp_eq, mul_comm, ENNReal.rpow_mul]
    calc ∫⁻ x : Fin d → ℝ, ‖partialDeriv v i x‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal γ * (‖partialDeriv u i x‖ₑ * ‖u x‖ₑ ^ (γ - 1)) :=
          lintegral_mono (hpd_v i)
      _ = ENNReal.ofReal γ * ∫⁻ x, ‖partialDeriv u i x‖ₑ * ‖u x‖ₑ ^ (γ - 1) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal γ * ((∫⁻ x, ‖partialDeriv u i x‖ₑ ^ p) ^ (1 / p) *
            (∫⁻ x, (‖u x‖ₑ ^ (γ - 1)) ^ q) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hhold zero_le
      _ = ENNReal.ofReal γ * (∫⁻ x, ‖partialDeriv u i x‖ₑ ^ p) ^ p⁻¹ * U ^ (γ - 1) := by
          rw [hU_eq, one_div, mul_assoc]
  have hmain_pow : U ^ (pStar * (((n + 1 : ℕ) : ℝ) / (d : ℝ))) ≤
      (ENNReal.ofReal (γ / (2 * (d : ℝ))) * G) * U ^ (γ - 1) := by
    have hsum : ∑ i : Fin d, ∫⁻ x : Fin d → ℝ, ‖partialDeriv v i x‖ₑ ≤
        ENNReal.ofReal γ * G * U ^ (γ - 1) := by
      calc ∑ i : Fin d, ∫⁻ x, ‖partialDeriv v i x‖ₑ
          ≤ ∑ i : Fin d, ENNReal.ofReal γ * (∫⁻ x, ‖partialDeriv u i x‖ₑ ^ p) ^ p⁻¹ *
              U ^ (γ - 1) := Finset.sum_le_sum fun i _ ↦ hR_le i
        _ = ENNReal.ofReal γ * G * U ^ (γ - 1) := by
            dsimp [G]; rw [Finset.mul_sum, Finset.sum_mul]
    have hcoef : ENNReal.ofReal (1 / (2 * (d : ℝ))) * ENNReal.ofReal γ =
        ENNReal.ofReal (γ / (2 * (d : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hU_pow : U ^ (pStar * (((n + 1 : ℕ) : ℝ) / (d : ℝ))) =
        (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar) ^ (((n + 1 : ℕ) : ℝ) / (d : ℝ)) := by
      dsimp [U]; rw [← ENNReal.rpow_mul, ← mul_assoc, inv_mul_cancel₀ hpS_pos.ne', one_mul]
    rw [hU_pow, ← hL_eq]
    calc _ ≤ ENNReal.ofReal (1 / (2 * (d : ℝ))) * ∑ i : Fin d, ∫⁻ x, ‖partialDeriv v i x‖ₑ :=
            hgns1
      _ ≤ ENNReal.ofReal (1 / (2 * (d : ℝ))) * (ENNReal.ofReal γ * G * U ^ (γ - 1)) :=
            mul_le_mul_of_nonneg_left hsum zero_le
      _ = (ENNReal.ofReal (γ / (2 * (d : ℝ))) * G) * U ^ (γ - 1) := by
            rw [← mul_assoc, ← mul_assoc, hcoef]
  have hsplit_exp : pStar * (((n + 1 : ℕ) : ℝ) / (d : ℝ)) = 1 + (γ - 1) := by
    have h1 := congrArg (· * (((n + 1 : ℕ) : ℝ) / (d : ℝ))) hexp_lhs.symm
    rw [mul_assoc, show ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / (d : ℝ)) = 1 by
      field_simp [hd_pos.ne', h1_pos.ne'], mul_one] at h1
    linarith
  have hU_fin : U ≠ ⊤ := by
    have hcont : Continuous (fun x : Fin d → ℝ ↦ |u x| ^ pStar) :=
      hu.continuous.abs.rpow_const fun _ ↦ Or.inr hpS_pos.le
    have hcs_p : HasCompactSupport (fun x : Fin d → ℝ ↦ |u x| ^ pStar) :=
      hcs.comp_left (g := fun s : ℝ ↦ |s| ^ pStar) (by simp [Real.zero_rpow hpS_pos.ne'])
    have hi : Integrable (fun x : Fin d → ℝ ↦ |u x| ^ pStar) volume :=
      hcont.integrable_of_hasCompactSupport hcs_p
    have hlt : ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar < ⊤ := by
      have heq : (fun x : Fin d → ℝ ↦ ‖u x‖ₑ ^ pStar) =
          fun x ↦ ‖|u x| ^ pStar‖ₑ := by
        funext x
        rw [Real.enorm_eq_ofReal_abs,
          Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg (u x)) _),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u x)) hpS_pos.le]
      rw [heq]; exact hi.2
    exact (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hpS_pos.le) hlt.ne).ne
  by_cases hU0 : U = 0
  · rw [hU0]; exact zero_le
  · have hUg_ne0 : U ^ (γ - 1) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hU0) hU_fin).ne'
    have hUg_net : U ^ (γ - 1) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by linarith : 0 ≤ γ - 1) hU_fin).ne
    rw [hsplit_exp, ENNReal.rpow_add 1 (γ - 1) hU0 hU_fin, ENNReal.rpow_one] at hmain_pow
    exact (ENNReal.mul_le_mul_iff_left hUg_ne0 hUg_net).mp hmain_pow

/-- Exact scale-invariance of the Sobolev conjugate `p* = d * p / (d - p)` under dilations. -/
lemma sobolevConj_scaling_exponent {d : ℕ} {p : ℝ} (hd : 0 < d) (hp : 0 < p) (hpd : p < d) :
    (d : ℝ) / sobolevConj d p = (d : ℝ) / p - 1 := by
  have hsub : 0 < (d : ℝ) - p := sub_pos.mpr hpd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  unfold sobolevConj
  field_simp [hd_pos.ne', hp.ne', hsub.ne']

/-! ### Part 5: Endpoint `d = 1` and Full Weak Sobolev `W^{1,p}(ℝ^d)` Extension -/

open scoped Convolution

/-- Weak partial derivative `∂_i u = g` in the sense of distributions on `ℝ^d`:
for every compactly supported `C¹` test function `φ`,
`∫ u(x) ∂_i φ(x) dx = -∫ g(x) φ(x) dx`. -/
def HasWeakPartial {d : ℕ} (u g : (Fin d → ℝ) → ℝ) (i : Fin d) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x : Fin d → ℝ, u x * partialDeriv φ i x = -∫ x : Fin d → ℝ, g x * φ x

/-- Membership in the Sobolev space `W^{1,p}(ℝ^d)` with weak gradient `g`. -/
def MemW1p {d : ℕ} (p : ℝ) (u : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) volume ∧
  (∀ i : Fin d, MemLp (g i) (ENNReal.ofReal p) volume) ∧
  (∀ i : Fin d, HasWeakPartial u (g i) i)

/-- Standard shrinking `ContDiffBump` sequence `rIn = (2(n+1))⁻¹`, `rOut = (n+1)⁻¹`. -/
private def mollBump (d : ℕ) (n : ℕ) : ContDiffBump (0 : Fin d → ℝ) :=
  { rIn := (2 * ((n : ℝ) + 1))⁻¹
    rOut := ((n : ℝ) + 1)⁻¹
    rIn_pos := by positivity
    rIn_lt_rOut := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith }

private lemma mollBump_rOut_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (mollBump d n).rOut) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by
    dsimp [mollBump]; exact one_div _

private lemma mollBump_ratio (d n : ℕ) :
    (mollBump d n).rOut ≤ 2 * (mollBump d n).rIn := by
  dsimp [mollBump]
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [h.ne']
  exact le_rfl

/-- Exact weak-derivative commutation with bump mollification:
`∂_i (η ⋆ u)(x) = (η ⋆ g_i)(x)` for every `x ∈ ℝ^d`. -/
private lemma partialDeriv_mollify_eq {d : ℕ} (φ : ContDiffBump (0 : Fin d → ℝ))
    {u g : (Fin d → ℝ) → ℝ} {i : Fin d}
    (hu_loc : LocallyIntegrable u volume)
    (hweak : HasWeakPartial u g i) (x : Fin d → ℝ) :
    partialDeriv (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) i x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  set η : (Fin d → ℝ) → ℝ := φ.normed volume
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hη_cs : HasCompactSupport η := φ.hasCompactSupport_normed
  have hη_c1 : ContDiff ℝ 1 η := φ.contDiff_normed
  have hfderiv := hη_cs.hasFDerivAt_convolution_left L hη_c1 hu_loc x
  have hint_fd : Integrable (fun y : Fin d → ℝ ↦
      L.precompL (Fin d → ℝ) (fderiv ℝ η y) (u (x - y))) volume := by
    have hcf : HasCompactSupport (fderiv ℝ η) := hη_cs.fderiv ℝ
    exact hcf.convolutionExists_left (L.precompL (Fin d → ℝ))
      (hη_c1.continuous_fderiv (by decide)) hu_loc x
  have hpd_lhs : partialDeriv (η ⋆[L, volume] u) i x =
      ∫ y : Fin d → ℝ, partialDeriv η i y * u (x - y) := by
    unfold partialDeriv
    rw [hfderiv.fderiv]
    change (∫ y : Fin d → ℝ, L.precompL (Fin d → ℝ) (fderiv ℝ η y) (u (x - y)))
      (Pi.single i 1) = _
    rw [ContinuousLinearMap.integral_apply hint_fd]
    simp [L, ContinuousLinearMap.precompL_apply, mul_comm]
  let ψ : (Fin d → ℝ) → ℝ := fun z ↦ η (x - z)
  have hψ_c1 : ContDiff ℝ 1 ψ := hη_c1.comp (contDiff_const.sub contDiff_id)
  have hψ_cs : HasCompactSupport ψ := hη_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hpd_ψ : ∀ z : Fin d → ℝ, partialDeriv ψ i z = -partialDeriv η i (x - z) := fun z ↦ by
    unfold partialDeriv
    have hs : HasFDerivAt (fun w : Fin d → ℝ ↦ x - w) (-ContinuousLinearMap.id ℝ _) z := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
    have hc := (hη_c1.differentiable (by decide) (x - z)).hasFDerivAt.comp z hs
    change (fderiv ℝ (η ∘ fun w ↦ x - w) z) (Pi.single i 1) = _
    rw [hc.fderiv]; simp
  calc partialDeriv (η ⋆[L, volume] u) i x
      = ∫ y : Fin d → ℝ, partialDeriv η i y * u (x - y) := hpd_lhs
    _ = ∫ z : Fin d → ℝ, partialDeriv η i (x - z) * u z :=
        (integral_sub_left_eq_self (fun y ↦ partialDeriv η i y * u (x - y)) volume x).symm |>
          fun h ↦ by simpa only [sub_sub_cancel] using h
    _ = -∫ z : Fin d → ℝ, u z * partialDeriv ψ i z := by
        rw [← integral_neg]; congr 1; funext z; rw [hpd_ψ z]; ring
    _ = ∫ z : Fin d → ℝ, g z * ψ z := by rw [hweak ψ hψ_c1 hψ_cs, neg_neg]
    _ = ∫ y : Fin d → ℝ, η y * g (x - y) := by
        rw [← integral_sub_left_eq_self (fun z ↦ g z * ψ z) volume x]
        congr 1; funext y; dsimp [ψ]; rw [sub_sub_cancel, mul_comm]
    _ = (η ⋆[L, volume] g) x := rfl

/-- Young/Jensen `L^p` contraction for normalized bump mollification (`1 ≤ p < ∞`):
`∫⁻ ‖(η ⋆ g) x‖ₑ ^ p ≤ ∫⁻ ‖g x‖ₑ ^ p`. -/
private lemma lintegral_enorm_mollify_rpow_le {d : ℕ} (φ : ContDiffBump (0 : Fin d → ℝ))
    {p : ℝ} (hp : 1 ≤ p) {g : (Fin d → ℝ) → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) :
    ∫⁻ x : Fin d → ℝ, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ ^ p ≤
      ∫⁻ x : Fin d → ℝ, ‖g x‖ₑ ^ p := by
  set η : (Fin d → ℝ) → ℝ := φ.normed volume
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let gm : (Fin d → ℝ) → ℝ := hg.aestronglyMeasurable.mk g
  have hgm_meas : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_ae : g =ᵐ[volume] gm := hg.aestronglyMeasurable.ae_eq_mk
  have hp_pos : 0 < p := by linarith
  have hη_nn : ∀ y, 0 ≤ η y := fun y ↦ φ.nonneg_normed y
  have hη_int : Integrable η volume := φ.integrable_normed
  have hη_one : ∫⁻ y : Fin d → ℝ, ‖η y‖ₑ = 1 := by
    have heq : (fun y : Fin d → ℝ ↦ ‖η y‖ₑ) = fun y ↦ ENNReal.ofReal (η y) :=
      funext fun y ↦ Real.enorm_eq_ofReal (hη_nn y)
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nn),
      φ.integral_normed, ENNReal.ofReal_one]
  have hη_m : Measurable (fun y : Fin d → ℝ ↦ ‖η y‖ₑ) :=
    φ.continuous_normed.measurable.enorm
  have hconv_eq : ∀ x : Fin d → ℝ, (η ⋆[L, volume] g) x = (η ⋆[L, volume] gm) x := fun x ↦ by
    refine integral_congr_ae ?_
    have hmp := (volume : Measure (Fin d → ℝ)).measurePreserving_sub_left x
    have hsub_ae : (fun y ↦ g (x - y)) =ᵐ[volume] fun y ↦ gm (x - y) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hgm_ae
    filter_upwards [hsub_ae] with y hy
    simp [L, hy]
  have hg_lint_eq : ∫⁻ x : Fin d → ℝ, ‖gm x‖ₑ ^ p = ∫⁻ x : Fin d → ℝ, ‖g x‖ₑ ^ p :=
    lintegral_congr_ae (hgm_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hprod_m : AEMeasurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ‖η z.2‖ₑ * ‖gm (z.1 - z.2)‖ₑ ^ p) (volume.prod volume) :=
    ((hη_m.comp measurable_snd).mul
      ((hgm_meas.comp (measurable_fst.sub measurable_snd)).enorm.pow_const p)).aemeasurable
  have hpt : ∀ x : Fin d → ℝ,
      ‖(η ⋆[L, volume] gm) x‖ₑ ^ p ≤ ∫⁻ y : Fin d → ℝ, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := by
    intro x
    have h1 : ‖(η ⋆[L, volume] gm) x‖ₑ ≤ ∫⁻ y : Fin d → ℝ, ‖η y‖ₑ * ‖gm (x - y)‖ₑ := by
      calc ‖∫ y, η y * gm (x - y)‖ₑ
          ≤ ∫⁻ y, ‖η y * gm (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ := lintegral_congr fun y ↦ enorm_mul _ _
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simpa only [ENNReal.rpow_one] using h1
    · set q : ℝ := p / (p - 1)
      have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp1)
      have hqp : q.HolderConjugate p := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div (sub_pos.mpr hp1)).mpr (by linarith), ?_⟩
        dsimp [q]; field_simp [(sub_pos.mpr hp1).ne', hp_pos.ne']; ring
      have hgm_x : AEMeasurable (fun y : Fin d → ℝ ↦ ‖gm (x - y)‖ₑ) volume :=
        (hgm_meas.comp (measurable_const.sub measurable_id)).enorm.aemeasurable
      have hsplit : ∀ y : Fin d → ℝ,
          ‖η y‖ₑ * ‖gm (x - y)‖ₑ =
            ‖η y‖ₑ ^ (1 / q) * (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ) := fun y ↦ by
        have hadd : 1 / q + 1 / p = 1 := by
          simpa only [one_div] using hqp.inv_add_inv_eq_one
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          hadd, ENNReal.rpow_one]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp
        (hη_m.aemeasurable.pow_const (1 / q)) ((hη_m.aemeasurable.pow_const (1 / p)).mul hgm_x)
      have hpow1 : ∫⁻ y, (‖η y‖ₑ ^ (1 / q)) ^ q = 1 := by
        have heq : (fun y ↦ (‖η y‖ₑ ^ (1 / q)) ^ q) = fun y ↦ ‖η y‖ₑ := funext fun y ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        rw [heq, hη_one]
      have hpow2 : ∫⁻ y, (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ) ^ p =
          ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := lintegral_congr fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have hhold' : ∫⁻ y, ‖η y‖ₑ ^ (1 / q) * (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ) ≤
          (∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p) ^ (1 / p) := by
        simpa only [Pi.mul_apply, hpow1, ENNReal.one_rpow, one_mul, hpow2] using hhold
      have hhold := hhold'
      calc ‖(η ⋆[L, volume] gm) x‖ₑ ^ p
          ≤ (∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp_pos.le
        _ = (∫⁻ y, ‖η y‖ₑ ^ (1 / q) * (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ)) ^ p := by
            simp_rw [hsplit]
        _ ≤ ((∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hhold hp_pos.le
        _ = ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  simp_rw [hconv_eq]
  rw [← hg_lint_eq]
  calc ∫⁻ x, ‖(η ⋆[L, volume] gm) x‖ₑ ^ p
      ≤ ∫⁻ x, ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := lintegral_lintegral_swap hprod_m
    _ = ∫⁻ y, ‖η y‖ₑ * ∫⁻ x, ‖gm (x - y)‖ₑ ^ p :=
        lintegral_congr fun y ↦ lintegral_const_mul'' _
          ((hgm_meas.comp (measurable_id.sub measurable_const)).enorm.pow_const p).aemeasurable
    _ = ∫⁻ y, ‖η y‖ₑ * ∫⁻ z, ‖gm z‖ₑ ^ p :=
        lintegral_congr fun y ↦ by
          congr 1; exact lintegral_sub_right_eq_self (fun z ↦ ‖gm z‖ₑ ^ p) y
    _ = (∫⁻ y, ‖η y‖ₑ) * ∫⁻ z, ‖gm z‖ₑ ^ p := lintegral_mul_const'' _ hη_m.aemeasurable
    _ = ∫⁻ z, ‖gm z‖ₑ ^ p := by rw [hη_one, one_mul]

/-- Smooth compactly supported cutoff `χ_R(x) = ψ(R⁻¹ • x)` with `χ_R = 1` on `closedBall 0 R`,
`0 ≤ χ_R ≤ 1`, and uniform gradient bound `|∂_i χ_R(x)| ≤ C_ψ / R`. -/
private lemma exists_smooth_cutoff (d : ℕ) :
    ∃ (ψ : ContDiffBump (0 : Fin d → ℝ)) (Cψ : ℝ),
      ψ.rIn = 1 ∧ ψ.rOut = 2 ∧ 0 ≤ Cψ ∧
      ∀ (x : Fin d → ℝ) (i : Fin d), |partialDeriv ψ i x| ≤ Cψ := by
  let ψ : ContDiffBump (0 : Fin d → ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  have hbd : ∀ i : Fin d, ∃ C : ℝ, ∀ x : Fin d → ℝ, |partialDeriv ψ i x| ≤ C := fun i ↦ by
    have hc : Continuous (fun x ↦ |partialDeriv ψ i x|) :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        ((ψ.contDiff (n := 1)).continuous_fderiv (by decide))).abs
    have hcs : HasCompactSupport (fun x ↦ |partialDeriv ψ i x|) :=
      (ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun f : (Fin d → ℝ) →L[ℝ] ℝ ↦
        |f (Pi.single i 1)|) (by simp)
    exact hc.bounded_above_of_compact_support hcs |> fun ⟨C, hC⟩ ↦
      ⟨C, fun x ↦ by simpa [Real.norm_eq_abs, abs_abs] using hC x⟩
  choose C hC using hbd
  refine ⟨ψ, ∑ i : Fin d, max (C i) 0, rfl, rfl,
    Finset.sum_nonneg fun i _ ↦ le_max_right _ _, fun x i ↦ ?_⟩
  exact (hC i x).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0) (Finset.mem_univ i)))

/-- **Dimension `d = 1` GNS endpoint (`C_c¹(ℝ)`)**:
`‖u x‖ₑ ≤ (1 / 2) * ∫⁻ y, ‖u' y‖ₑ` for every `x : Fin 1 → ℝ` (see [brezis2011], Theorem 8.8). -/
@[main_result, cite brezis2011 "Theorem 8.8 (1D Sobolev W^{1,1}(R) -> L^∞(R) embedding)"]
theorem gns_d1_p1_linfty_cc {u : (Fin 1 → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (x : Fin 1 → ℝ) :
    ‖u x‖ₑ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ y : Fin 1 → ℝ, ‖partialDeriv u 0 y‖ₑ := by
  have h1 := abs_le_half_lintegral_partialDeriv hu hcs 0 x
  have heq : ∫⁻ t : ℝ, ‖partialDeriv u 0 (Function.update x 0 t)‖ₑ =
      ∫⁻ y : Fin 1 → ℝ, ‖partialDeriv u 0 y‖ₑ := by
    have hcomp := (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
      (fun y : Fin 1 → ℝ ↦ ‖partialDeriv u 0 y‖ₑ)
    calc ∫⁻ t : ℝ, ‖partialDeriv u 0 (Function.update x 0 t)‖ₑ
        = ∫⁻ t : ℝ, ‖partialDeriv u 0 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)‖ₑ := by
          refine lintegral_congr fun t ↦ ?_
          congr 2; ext j; fin_cases j; simp
      _ = ∫⁻ y : Fin 1 → ℝ, ‖partialDeriv u 0 y‖ₑ := hcomp
  rwa [heq] at h1

/-- **Dimension `d = 1` full `W^{1,1}(ℝ) ↪ L^∞(ℝ)` Sobolev embedding** (NO `ContDiff`,
NO `HasCompactSupport`! See [brezis2011], Theorem 8.8):
`∀ᵐ x : Fin 1 → ℝ, ‖u x‖ₑ ≤ (1 / 2) * ∫⁻ y, ‖g 0 y‖ₑ`. -/
@[main_result, cite brezis2011 "Theorem 8.8 (1D Sobolev W^{1,1}(R) -> L^∞(R) embedding)"]
theorem gns_d1_p1_w11_linfty {u : (Fin 1 → ℝ) → ℝ} {g : Fin 1 → (Fin 1 → ℝ) → ℝ}
    (hu : MemW1p 1 u g) :
    ∀ᵐ x : Fin 1 → ℝ, ‖u x‖ₑ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ y : Fin 1 → ℝ, ‖g 0 y‖ₑ := by
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨ψ, Cψ, hrIn, _, hCψ_nn, hCψ_bd⟩ := exists_smooth_cutoff 1
  have hu_loc : LocallyIntegrable u volume :=
    (memLp_one_iff_integrable.mp (by simpa [ENNReal.ofReal_one] using hu.1)).locallyIntegrable
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := mollBump 1) (K := 2) (mollBump_rOut_tendsto 1)
    (Eventually.of_forall (mollBump_ratio 1)) hu_loc
  filter_upwards [hae] with x hx
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let χ : ℕ → (Fin 1 → ℝ) → ℝ := fun n y ↦ ψ ((R n)⁻¹ • y)
  let un : ℕ → (Fin 1 → ℝ) → ℝ := fun n ↦ (mollBump 1 n).normed volume ⋆[L, volume] u
  let wn : ℕ → (Fin 1 → ℝ) → ℝ := fun n y ↦ χ n y * un n y
  have hbound : ∀ n : ℕ, ‖wn n x‖ₑ ≤
      ENNReal.ofReal (1 / 2 : ℝ) *
        ((∫⁻ y : Fin 1 → ℝ, ‖g 0 y‖ₑ) +
          ENNReal.ofReal (Cψ / R n) * ∫⁻ y : Fin 1 → ℝ, ‖u y‖ₑ) := fun n ↦ by
    have hR_pos : 0 < R n := by dsimp [R]; positivity
    have hχ_c1 : ContDiff ℝ 1 (χ n) :=
      (ψ.contDiff (n := 1)).comp (contDiff_const_smul (R n)⁻¹)
    have hχ_cs : HasCompactSupport (χ n) := by
      let e : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ) :=
        Homeomorph.smulOfNeZero (R n)⁻¹ (inv_ne_zero hR_pos.ne')
      change HasCompactSupport (ψ ∘ e)
      exact ψ.hasCompactSupport.comp_homeomorph e
    have hun_c1 : ContDiff ℝ 1 (un n) :=
      (mollBump 1 n).hasCompactSupport_normed.contDiff_convolution_left L
        (mollBump 1 n).contDiff_normed hu_loc
    have hwn_c1 : ContDiff ℝ 1 (wn n) := hχ_c1.mul hun_c1
    have hwn_cs : HasCompactSupport (wn n) := hχ_cs.mul_right
    have h1 := gns_d1_p1_linfty_cc hwn_c1 hwn_cs x
    have hpd_wn : ∀ y : Fin 1 → ℝ,
        ‖partialDeriv (wn n) 0 y‖ₑ ≤
          ‖partialDeriv (un n) 0 y‖ₑ + ENNReal.ofReal (Cψ / R n) * ‖un n y‖ₑ := fun y ↦ by
      have hpr := (hχ_c1.differentiable (by decide) y).hasFDerivAt.mul
        (hun_c1.differentiable (by decide) y).hasFDerivAt
      have heq : partialDeriv (wn n) 0 y =
          χ n y * partialDeriv (un n) 0 y + un n y * partialDeriv (χ n) 0 y := by
        unfold partialDeriv
        change (fderiv ℝ (χ n * un n) y) (Pi.single 0 1) = _
        rw [hpr.fderiv]; simp
      have hχ_bd : ‖χ n y‖ₑ ≤ 1 := by
        rw [Real.enorm_eq_ofReal (ψ.nonneg)]
        exact ENNReal.ofReal_le_one.mpr ψ.le_one
      have hpd_χ : |partialDeriv (χ n) 0 y| ≤ Cψ / R n := by
        unfold partialDeriv
        have hs := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul (R n)⁻¹
        have hc := (ψ.contDiff (n := 1) |>.differentiable (by decide)
          ((R n)⁻¹ • y)).hasFDerivAt.comp y hs
        change |(fderiv ℝ (ψ ∘ fun w ↦ (R n)⁻¹ • w) y) (Pi.single 0 1)| ≤ _
        rw [hc.fderiv]; simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hR_pos)]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hCψ_bd _ 0) (inv_nonneg.mpr hR_pos.le)
      rw [heq]
      calc ‖χ n y * partialDeriv (un n) 0 y + un n y * partialDeriv (χ n) 0 y‖ₑ
          ≤ ‖χ n y‖ₑ * ‖partialDeriv (un n) 0 y‖ₑ + ‖un n y‖ₑ * ‖partialDeriv (χ n) 0 y‖ₑ := by
            refine (enorm_add_le _ _).trans ?_; rw [enorm_mul, enorm_mul]
        _ ≤ 1 * ‖partialDeriv (un n) 0 y‖ₑ + ‖un n y‖ₑ * ENNReal.ofReal (Cψ / R n) :=
            add_le_add (mul_le_mul_of_nonneg_right hχ_bd zero_le)
              (mul_le_mul_of_nonneg_left (by
                rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hpd_χ) zero_le)
        _ = ‖partialDeriv (un n) 0 y‖ₑ + ENNReal.ofReal (Cψ / R n) * ‖un n y‖ₑ := by
            rw [one_mul, mul_comm (‖un n y‖ₑ)]
    have hI_le : ∫⁻ y : Fin 1 → ℝ, ‖partialDeriv (wn n) 0 y‖ₑ ≤
        (∫⁻ y : Fin 1 → ℝ, ‖g 0 y‖ₑ) + ENNReal.ofReal (Cψ / R n) * ∫⁻ y : Fin 1 → ℝ, ‖u y‖ₑ := by
      have hm_pd : AEMeasurable (fun y ↦ ‖partialDeriv (un n) 0 y‖ₑ) volume :=
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).continuous.comp
          (hun_c1.continuous_fderiv (by decide))).measurable.enorm.aemeasurable
      calc ∫⁻ y, ‖partialDeriv (wn n) 0 y‖ₑ
          ≤ ∫⁻ y, (‖partialDeriv (un n) 0 y‖ₑ + ENNReal.ofReal (Cψ / R n) * ‖un n y‖ₑ) :=
            lintegral_mono hpd_wn
        _ = (∫⁻ y, ‖partialDeriv (un n) 0 y‖ₑ) +
              ENNReal.ofReal (Cψ / R n) * ∫⁻ y, ‖un n y‖ₑ := by
            rw [lintegral_add_left' hm_pd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ (∫⁻ y, ‖g 0 y‖ₑ) + ENNReal.ofReal (Cψ / R n) * ∫⁻ y, ‖u y‖ₑ := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le)
            · have heq : (fun y ↦ ‖partialDeriv (un n) 0 y‖ₑ) =
                  fun y ↦ ‖((mollBump 1 n).normed volume ⋆[L, volume] g 0) y‖ₑ :=
                funext fun y ↦ by rw [partialDeriv_mollify_eq _ hu_loc (hu.2.2 0) y]
              rw [heq]
              simpa only [ENNReal.rpow_one] using
                lintegral_enorm_mollify_rpow_le (mollBump 1 n) le_rfl (hu.2.1 0)
            · simpa only [ENNReal.rpow_one] using
                lintegral_enorm_mollify_rpow_le (mollBump 1 n) le_rfl hu.1
    exact h1.trans (mul_le_mul_of_nonneg_left hI_le zero_le)
  have hwn_lim : Tendsto (fun n ↦ ‖wn n x‖ₑ) atTop (𝓝 ‖u x‖ₑ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hev : (fun n ↦ wn n x) =ᶠ[atTop] fun n ↦ un n x := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hxR : ‖(R n)⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by dsimp [R]; positivity))]
        have hlt : ‖x‖ ≤ R n := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          dsimp [R]; linarith
        exact (inv_mul_le_iff₀ (by dsimp [R]; positivity)).mpr (by linarith)
      have h1 : χ n x = 1 := ψ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, hrIn]; exact hxR)
      simp [wn, h1]
    exact (hx.enorm).congr' (hev.mono fun n hn ↦ by dsimp only; exact congrArg enorm hn.symm)
  have hu_fin : ∫⁻ y : Fin 1 → ℝ, ‖u y‖ₑ ≠ ⊤ :=
    (memLp_one_iff_integrable.mp (by simpa [ENNReal.ofReal_one] using hu.1)).2.ne
  have hrhs_lim : Tendsto (fun n ↦ ENNReal.ofReal (1 / 2 : ℝ) *
      ((∫⁻ y : Fin 1 → ℝ, ‖g 0 y‖ₑ) +
        ENNReal.ofReal (Cψ / R n) * ∫⁻ y : Fin 1 → ℝ, ‖u y‖ₑ)) atTop
      (𝓝 (ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ y : Fin 1 → ℝ, ‖g 0 y‖ₑ)) := by
    have hc0 : Tendsto (fun n : ℕ ↦ Cψ / R n) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Cψ
      simpa [R, div_eq_mul_inv] using h
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (Cψ / R n)) atTop (𝓝 0) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using this
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal (Cψ / R n) * ∫⁻ y, ‖u y‖ₑ) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hu_fin)
    have h3 : Tendsto (fun n ↦ (∫⁻ y, ‖g 0 y‖ₑ) +
        ENNReal.ofReal (Cψ / R n) * ∫⁻ y, ‖u y‖ₑ) atTop (𝓝 (∫⁻ y, ‖g 0 y‖ₑ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ∫⁻ y, ‖g 0 y‖ₑ)).add h2
    exact ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' hwn_lim hrhs_lim hbound

/-- **Full `W^{1,p}(ℝ^d)` Gagliardo–Nirenberg–Sobolev Inequality (`1 < p < d`, ALL `d ≥ 2`)**
(NO `ContDiff`, NO `HasCompactSupport`! Proved by bump mollification, weak-derivative commutation,
Young/Jensen `L^p` bound, smooth cutoffs `χ_{n+1}`, Lebesgue differentiation, and Fatou's lemma):
**`(∫⁻ x, ‖u x‖ₑ ^ p*) ^ p*⁻¹ ≤
  ENNReal.ofReal (γ / (2 * d)) * ∑ i : Fin d, (∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹`!**
See [evans2010], Section 5.6.1, Theorem 1 and [brezis2011], Theorem 9.9. -/
@[main_result, cite evans2010 "Section 5.6.1, Theorem 1 (W^{1,p} Gagliardo–Nirenberg–Sobolev)"]
theorem gns_lp_w1p_lintegral {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpd : p < ((n + 2 : ℕ) : ℝ))
    {u : (Fin (n + 2) → ℝ) → ℝ} {g : Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ}
    (hu : MemW1p p u g) :
    let d := n + 2
    let pStar := sobolevConj d p
    let γ := gnsGamma d p
    (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar) ^ pStar⁻¹ ≤
      ENNReal.ofReal (γ / (2 * (d : ℝ))) *
        ∑ i : Fin d, (∫⁻ x : Fin d → ℝ, ‖g i x‖ₑ ^ p) ^ p⁻¹ := by
  intro d pStar γ
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hpS_pos : 0 < pStar := by
    dsimp [pStar, sobolevConj]; have : 0 < (d : ℝ) - p := sub_pos.mpr hpd; positivity
  obtain ⟨ψ, Cψ, hrIn, _, hCψ_nn, hCψ_bd⟩ := exists_smooth_cutoff d
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hu_loc : LocallyIntegrable u volume := hu.1.locallyIntegrable hp_ge1
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let χ : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦ ψ ((R k)⁻¹ • x)
  let un : ℕ → (Fin d → ℝ) → ℝ := fun k ↦ (mollBump d k).normed volume ⋆[L, volume] u
  let wn : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦ χ k x * un k x
  have hwn_m : ∀ k, AEMeasurable (fun x ↦ ‖wn k x‖ₑ ^ pStar) volume := fun k ↦ by
    have hχ_c : Continuous (χ k) := ψ.continuous.comp (continuous_const_smul (R k)⁻¹)
    have hun_c : Continuous (un k) :=
      ((mollBump d k).hasCompactSupport_normed.contDiff_convolution_left L
        (mollBump d k).contDiff_normed hu_loc (n := 1)).continuous
    exact (hχ_c.mul hun_c).measurable.enorm.pow_const pStar |>.aemeasurable
  have hae_lim : ∀ᵐ x : Fin d → ℝ,
      Tendsto (fun k ↦ ‖wn k x‖ₑ ^ pStar) atTop (𝓝 (‖u x‖ₑ ^ pStar)) := by
    have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := mollBump d) (K := 2) (mollBump_rOut_tendsto d)
      (Eventually.of_forall (mollBump_ratio d)) hu_loc
    filter_upwards [hae] with x hx
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hev : (fun k ↦ wn k x) =ᶠ[atTop] fun k ↦ un k x := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hxR : ‖(R k)⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by dsimp [R]; positivity))]
        have hlt : ‖x‖ ≤ R k := by
          have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          dsimp [R]; linarith
        exact (inv_mul_le_iff₀ (by dsimp [R]; positivity)).mpr (by linarith)
      have h1 : χ k x = 1 := ψ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, hrIn]; exact hxR)
      simp [wn, h1]
    have hlim_n : Tendsto (fun k ↦ ‖wn k x‖ₑ) atTop (𝓝 ‖u x‖ₑ) :=
      hx.enorm.congr' (hev.mono fun k hk ↦ by dsimp only; exact congrArg enorm hk.symm)
    exact (ENNReal.continuous_rpow_const (y := pStar)).continuousAt.tendsto.comp hlim_n
  have hfatou : ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ pStar ≤
      Filter.liminf (fun k ↦ ∫⁻ x : Fin d → ℝ, ‖wn k x‖ₑ ^ pStar) atTop := by
    have heq : ∫⁻ x, ‖u x‖ₑ ^ pStar =
        ∫⁻ x, Filter.liminf (fun k ↦ ‖wn k x‖ₑ ^ pStar) atTop :=
      lintegral_congr_ae (hae_lim.mono fun x hx ↦ hx.liminf_eq.symm)
    rw [heq]; exact lintegral_liminf_le' hwn_m
  have hstep : ∀ k : ℕ, (∫⁻ x : Fin d → ℝ, ‖wn k x‖ₑ ^ pStar) ^ pStar⁻¹ ≤
      ENNReal.ofReal (γ / (2 * (d : ℝ))) *
        ∑ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹ +
          ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖u x‖ₑ ^ p) ^ p⁻¹) := fun k ↦ by
    have hR_pos : 0 < R k := by dsimp [R]; positivity
    have hχ_c1 : ContDiff ℝ 1 (χ k) :=
      (ψ.contDiff (n := 1)).comp (contDiff_const_smul (R k)⁻¹)
    have hχ_cs : HasCompactSupport (χ k) := by
      let e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
        Homeomorph.smulOfNeZero (R k)⁻¹ (inv_ne_zero hR_pos.ne')
      change HasCompactSupport (ψ ∘ e)
      exact ψ.hasCompactSupport.comp_homeomorph e
    have hun_c1 : ContDiff ℝ 1 (un k) :=
      (mollBump d k).hasCompactSupport_normed.contDiff_convolution_left L
        (mollBump d k).contDiff_normed hu_loc
    have hwn_c1 : ContDiff ℝ 1 (wn k) := hχ_c1.mul hun_c1
    have hwn_cs : HasCompactSupport (wn k) := hχ_cs.mul_right
    have hgns := gns_lp_lintegral hp1 hpd hwn_c1 hwn_cs
    refine hgns.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le)
    have hpd_bd : ∀ x : Fin d → ℝ,
        ‖partialDeriv (wn k) i x‖ₑ ≤
          ‖partialDeriv (un k) i x‖ₑ + ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ := fun x ↦ by
      have hpr := (hχ_c1.differentiable (by decide) x).hasFDerivAt.mul
        (hun_c1.differentiable (by decide) x).hasFDerivAt
      have heq : partialDeriv (wn k) i x =
          χ k x * partialDeriv (un k) i x + un k x * partialDeriv (χ k) i x := by
        unfold partialDeriv
        change (fderiv ℝ (χ k * un k) x) (Pi.single i 1) = _
        rw [hpr.fderiv]; simp
      have hχ_bd : ‖χ k x‖ₑ ≤ 1 := by
        rw [Real.enorm_eq_ofReal ψ.nonneg]; exact ENNReal.ofReal_le_one.mpr ψ.le_one
      have hpd_χ : |partialDeriv (χ k) i x| ≤ Cψ / R k := by
        unfold partialDeriv
        have hs := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (R k)⁻¹
        have hc := (ψ.contDiff (n := 1) |>.differentiable (by decide)
          ((R k)⁻¹ • x)).hasFDerivAt.comp x hs
        change |(fderiv ℝ (ψ ∘ fun w ↦ (R k)⁻¹ • w) x) (Pi.single i 1)| ≤ _
        rw [hc.fderiv]; simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hR_pos)]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hCψ_bd _ i) (inv_nonneg.mpr hR_pos.le)
      rw [heq]
      calc ‖χ k x * partialDeriv (un k) i x + un k x * partialDeriv (χ k) i x‖ₑ
          ≤ ‖χ k x‖ₑ * ‖partialDeriv (un k) i x‖ₑ + ‖un k x‖ₑ * ‖partialDeriv (χ k) i x‖ₑ := by
            refine (enorm_add_le _ _).trans ?_; rw [enorm_mul, enorm_mul]
        _ ≤ 1 * ‖partialDeriv (un k) i x‖ₑ + ‖un k x‖ₑ * ENNReal.ofReal (Cψ / R k) :=
            add_le_add (mul_le_mul_of_nonneg_right hχ_bd zero_le)
              (mul_le_mul_of_nonneg_left (by
                rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hpd_χ) zero_le)
        _ = ‖partialDeriv (un k) i x‖ₑ + ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ := by
            rw [one_mul, mul_comm (‖un k x‖ₑ)]
    have hmink := ENNReal.lintegral_Lp_add_le (μ := volume) (p := p)
      (f := fun x ↦ ‖partialDeriv (un k) i x‖ₑ)
      (g := fun x ↦ ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        (hun_c1.continuous_fderiv (by decide))).measurable.enorm.aemeasurable
      (aemeasurable_const.mul hun_c1.continuous.measurable.enorm.aemeasurable) hp1.le
    have hsm : (∫⁻ x, (ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ) ^ p) ^ p⁻¹ =
        ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖un k x‖ₑ ^ p) ^ p⁻¹ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
          ENNReal.ofReal_ne_top).ne,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]
    have h1 : (∫⁻ x, ‖partialDeriv (wn k) i x‖ₑ ^ p) ^ p⁻¹ ≤
        (∫⁻ x, ‖partialDeriv (un k) i x‖ₑ ^ p) ^ p⁻¹ +
        ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖un k x‖ₑ ^ p) ^ p⁻¹ := by
      have hle1 : (∫⁻ x, ‖partialDeriv (wn k) i x‖ₑ ^ p) ^ p⁻¹ ≤
          (∫⁻ x, (‖partialDeriv (un k) i x‖ₑ + ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ) ^ p) ^
            p⁻¹ :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpd_bd x) hp_pos.le)
          (by positivity)
      simp only [one_div] at hmink
      exact hle1.trans (hmink.trans_eq (by rw [hsm]))
    refine h1.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le))
    · refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have heq : (fun x ↦ ‖partialDeriv (un k) i x‖ₑ ^ p) =
          fun x ↦ ‖((mollBump d k).normed volume ⋆[L, volume] g i) x‖ₑ ^ p :=
        funext fun x ↦ by rw [partialDeriv_mollify_eq _ hu_loc (hu.2.2 i) x]
      rw [heq]; exact lintegral_enorm_mollify_rpow_le (mollBump d k) hp1.le (hu.2.1 i)
    · exact ENNReal.rpow_le_rpow
        (lintegral_enorm_mollify_rpow_le (mollBump d k) hp1.le hu.1) (by positivity)
  have hu_p_fin : (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ p) ^ p⁻¹ ≠ ⊤ := by
    have hlt : eLpNorm u (ENNReal.ofReal p) volume < ⊤ := hu.1.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hu.1.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofReal hp_pos.le, one_div] at hlt
    exact hlt.ne
  have hrhs_lim : Tendsto (fun k ↦ ENNReal.ofReal (γ / (2 * (d : ℝ))) *
      ∑ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹ +
        ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖u x‖ₑ ^ p) ^ p⁻¹)) atTop
      (𝓝 (ENNReal.ofReal (γ / (2 * (d : ℝ))) *
        ∑ i : Fin d, (∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹)) := by
    have hc0 : Tendsto (fun k : ℕ ↦ Cψ / R k) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Cψ
      simpa [R, div_eq_mul_inv] using h
    have h1 : Tendsto (fun k ↦ ENNReal.ofReal (Cψ / R k)) atTop (𝓝 0) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using this
    have h2 : Tendsto (fun k ↦ ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖u x‖ₑ ^ p) ^ p⁻¹) atTop
        (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hu_p_fin)
    have hsum : Tendsto (fun k ↦ ∑ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹ +
        ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖u x‖ₑ ^ p) ^ p⁻¹)) atTop
        (𝓝 (∑ i : Fin d, (∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹)) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      simpa only [add_zero] using (tendsto_const_nhds (x := (∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹)).add h2
    exact ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.ofReal_ne_top)
  have hpow_step : ∀ k : ℕ, ∫⁻ x : Fin d → ℝ, ‖wn k x‖ₑ ^ pStar ≤
      (ENNReal.ofReal (γ / (2 * (d : ℝ))) *
        ∑ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹ +
          ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖u x‖ₑ ^ p) ^ p⁻¹)) ^ pStar := fun k ↦ by
    have := ENNReal.rpow_le_rpow (hstep k) hpS_pos.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hpS_pos.ne', ENNReal.rpow_one] at this
  have hrhs_pow : Tendsto (fun k ↦ (ENNReal.ofReal (γ / (2 * (d : ℝ))) *
      ∑ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹ +
        ENNReal.ofReal (Cψ / R k) * (∫⁻ x, ‖u x‖ₑ ^ p) ^ p⁻¹)) ^ pStar) atTop
      (𝓝 ((ENNReal.ofReal (γ / (2 * (d : ℝ))) *
        ∑ i : Fin d, (∫⁻ x, ‖g i x‖ₑ ^ p) ^ p⁻¹) ^ pStar)) :=
    (ENNReal.continuous_rpow_const (y := pStar)).continuousAt.tendsto.comp hrhs_lim
  have hres := hfatou.trans ((Filter.liminf_le_liminf (Eventually.of_forall hpow_step)).trans_eq
    hrhs_pow.liminf_eq)
  have := ENNReal.rpow_le_rpow hres (inv_nonneg.mpr hpS_pos.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hpS_pos.ne', ENNReal.rpow_one] at this

/-- **Full `W^{1,1}(ℝ^d)` Gagliardo–Nirenberg–Sobolev Inequality (ALL `d ≥ 2`, sharp const `1/2`)**
(NO `ContDiff`, NO `HasCompactSupport`! See [evans2010], Section 5.6.1, Theorem 1). -/
@[main_result, cite evans2010 "Section 5.6.1, Theorem 1 (W^{1,1} Gagliardo–Nirenberg–Sobolev)"]
theorem gns_p1_w11_lintegral {n : ℕ} {u : (Fin (n + 2) → ℝ) → ℝ}
    {g : Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ} (hu : MemW1p 1 u g) :
    let d := n + 2
    (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
        (((n + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∏ i : Fin d, (∫⁻ x : Fin d → ℝ, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹) := by
  intro d
  have h1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  set q : ℝ := (d : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hq_pos : 0 < q := div_pos hd_pos h1_pos
  obtain ⟨ψ, Cψ, hrIn, _, hCψ_nn, hCψ_bd⟩ := exists_smooth_cutoff d
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hu_loc : LocallyIntegrable u volume :=
    (memLp_one_iff_integrable.mp (by simpa [ENNReal.ofReal_one] using hu.1)).locallyIntegrable
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let χ : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦ ψ ((R k)⁻¹ • x)
  let un : ℕ → (Fin d → ℝ) → ℝ := fun k ↦ (mollBump d k).normed volume ⋆[L, volume] u
  let wn : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦ χ k x * un k x
  have hwn_m : ∀ k, AEMeasurable (fun x ↦ ‖wn k x‖ₑ ^ q) volume := fun k ↦ by
    have hχ_c : Continuous (χ k) := ψ.continuous.comp (continuous_const_smul (R k)⁻¹)
    have hun_c : Continuous (un k) :=
      ((mollBump d k).hasCompactSupport_normed.contDiff_convolution_left L
        (mollBump d k).contDiff_normed hu_loc (n := 1)).continuous
    exact (hχ_c.mul hun_c).measurable.enorm.pow_const q |>.aemeasurable
  have hae_lim : ∀ᵐ x : Fin d → ℝ,
      Tendsto (fun k ↦ ‖wn k x‖ₑ ^ q) atTop (𝓝 (‖u x‖ₑ ^ q)) := by
    have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := mollBump d) (K := 2) (mollBump_rOut_tendsto d)
      (Eventually.of_forall (mollBump_ratio d)) hu_loc
    filter_upwards [hae] with x hx
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hev : (fun k ↦ wn k x) =ᶠ[atTop] fun k ↦ un k x := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hxR : ‖(R k)⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by dsimp [R]; positivity))]
        have hlt : ‖x‖ ≤ R k := by
          have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          dsimp [R]; linarith
        exact (inv_mul_le_iff₀ (by dsimp [R]; positivity)).mpr (by linarith)
      have h1 : χ k x = 1 := ψ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, hrIn]; exact hxR)
      simp [wn, h1]
    exact (ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp
      (hx.enorm.congr' (hev.mono fun k hk ↦ by dsimp only; exact congrArg enorm hk.symm))
  have hfatou : ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ q ≤
      Filter.liminf (fun k ↦ ∫⁻ x : Fin d → ℝ, ‖wn k x‖ₑ ^ q) atTop := by
    rw [lintegral_congr_ae (hae_lim.mono fun x hx ↦ hx.liminf_eq.symm)]
    exact lintegral_liminf_le' hwn_m
  have hstep : ∀ k : ℕ, (∫⁻ x : Fin d → ℝ, ‖wn k x‖ₑ ^ q) ^ q⁻¹ ≤
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∏ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ) +
          ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ) ^ ((d : ℝ)⁻¹) := fun k ↦ by
    have hR_pos : 0 < R k := by dsimp [R]; positivity
    have hχ_c1 : ContDiff ℝ 1 (χ k) :=
      (ψ.contDiff (n := 1)).comp (contDiff_const_smul (R k)⁻¹)
    have hχ_cs : HasCompactSupport (χ k) := by
      let e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
        Homeomorph.smulOfNeZero (R k)⁻¹ (inv_ne_zero hR_pos.ne')
      change HasCompactSupport (ψ ∘ e)
      exact ψ.hasCompactSupport.comp_homeomorph e
    have hun_c1 : ContDiff ℝ 1 (un k) :=
      (mollBump d k).hasCompactSupport_normed.contDiff_convolution_left L
        (mollBump d k).contDiff_normed hu_loc
    have hgns := gns_p1_lintegral (hχ_c1.mul hun_c1) hχ_cs.mul_right
    have hq_inv : q⁻¹ = ((n + 1 : ℕ) : ℝ) / (d : ℝ) := by dsimp [q]; rw [inv_div]
    rw [hq_inv]
    refine hgns.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun i _ ↦ ?_) zero_le)
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hm_pd : AEMeasurable (fun x ↦ ‖partialDeriv (un k) i x‖ₑ) volume :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        (hun_c1.continuous_fderiv (by decide))).measurable.enorm.aemeasurable
    have hpd_bd : ∀ x : Fin d → ℝ,
        ‖partialDeriv (wn k) i x‖ₑ ≤
          ‖partialDeriv (un k) i x‖ₑ + ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ := fun x ↦ by
      have hpr := (hχ_c1.differentiable (by decide) x).hasFDerivAt.mul
        (hun_c1.differentiable (by decide) x).hasFDerivAt
      have heq : partialDeriv (wn k) i x =
          χ k x * partialDeriv (un k) i x + un k x * partialDeriv (χ k) i x := by
        unfold partialDeriv
        change (fderiv ℝ (χ k * un k) x) (Pi.single i 1) = _
        rw [hpr.fderiv]; simp
      have hχ_bd : ‖χ k x‖ₑ ≤ 1 := by
        rw [Real.enorm_eq_ofReal ψ.nonneg]; exact ENNReal.ofReal_le_one.mpr ψ.le_one
      have hpd_χ : |partialDeriv (χ k) i x| ≤ Cψ / R k := by
        unfold partialDeriv
        have hs := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (R k)⁻¹
        have hc := (ψ.contDiff (n := 1) |>.differentiable (by decide)
          ((R k)⁻¹ • x)).hasFDerivAt.comp x hs
        change |(fderiv ℝ (ψ ∘ fun w ↦ (R k)⁻¹ • w) x) (Pi.single i 1)| ≤ _
        rw [hc.fderiv]; simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hR_pos)]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hCψ_bd _ i) (inv_nonneg.mpr hR_pos.le)
      rw [heq]
      calc ‖χ k x * partialDeriv (un k) i x + un k x * partialDeriv (χ k) i x‖ₑ
          ≤ ‖χ k x‖ₑ * ‖partialDeriv (un k) i x‖ₑ + ‖un k x‖ₑ * ‖partialDeriv (χ k) i x‖ₑ := by
            refine (enorm_add_le _ _).trans ?_; rw [enorm_mul, enorm_mul]
        _ ≤ 1 * ‖partialDeriv (un k) i x‖ₑ + ‖un k x‖ₑ * ENNReal.ofReal (Cψ / R k) :=
            add_le_add (mul_le_mul_of_nonneg_right hχ_bd zero_le)
              (mul_le_mul_of_nonneg_left (by
                rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hpd_χ) zero_le)
        _ = ‖partialDeriv (un k) i x‖ₑ + ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ := by
            rw [one_mul, mul_comm (‖un k x‖ₑ)]
    calc ∫⁻ x, ‖partialDeriv (wn k) i x‖ₑ
        ≤ ∫⁻ x, (‖partialDeriv (un k) i x‖ₑ + ENNReal.ofReal (Cψ / R k) * ‖un k x‖ₑ) :=
          lintegral_mono hpd_bd
      _ = (∫⁻ x, ‖partialDeriv (un k) i x‖ₑ) +
            ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖un k x‖ₑ := by
          rw [lintegral_add_left' hm_pd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (∫⁻ x, ‖g i x‖ₑ) + ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le)
          · have heq : (fun x ↦ ‖partialDeriv (un k) i x‖ₑ) =
                fun x ↦ ‖((mollBump d k).normed volume ⋆[L, volume] g i) x‖ₑ :=
              funext fun x ↦ by rw [partialDeriv_mollify_eq _ hu_loc (hu.2.2 i) x]
            rw [heq]
            simpa only [ENNReal.rpow_one] using
              lintegral_enorm_mollify_rpow_le (mollBump d k) le_rfl (hu.2.1 i)
          · simpa only [ENNReal.rpow_one] using
              lintegral_enorm_mollify_rpow_le (mollBump d k) le_rfl hu.1
  have hu_fin : ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ≠ ⊤ :=
    (memLp_one_iff_integrable.mp (by simpa [ENNReal.ofReal_one] using hu.1)).2.ne
  have hg_fin : ∀ i : Fin d, ∫⁻ x : Fin d → ℝ, ‖g i x‖ₑ ≠ ⊤ := fun i ↦
    (memLp_one_iff_integrable.mp (by simpa [ENNReal.ofReal_one] using hu.2.1 i)).2.ne
  have hprod_lim : Tendsto (fun k ↦ ENNReal.ofReal (1 / 2 : ℝ) *
      ∏ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ) +
        ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ) ^ ((d : ℝ)⁻¹)) atTop
      (𝓝 (ENNReal.ofReal (1 / 2 : ℝ) *
        ∏ i : Fin d, (∫⁻ x, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹))) := by
    have hc0 : Tendsto (fun k : ℕ ↦ Cψ / R k) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Cψ
      simpa [R, div_eq_mul_inv] using h
    have h1 : Tendsto (fun k ↦ ENNReal.ofReal (Cψ / R k)) atTop (𝓝 0) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using this
    have h2 : Tendsto (fun k ↦ ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hu_fin)
    have hf : ∀ i : Fin d,
        Tendsto (fun k ↦ ((∫⁻ x, ‖g i x‖ₑ) +
            ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ) ^ ((d : ℝ)⁻¹)) atTop
          (𝓝 ((∫⁻ x, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹))) := fun i ↦
      (ENNReal.continuous_rpow_const (y := (d : ℝ)⁻¹)).continuousAt.tendsto.comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := ∫⁻ x, ‖g i x‖ₑ)).add h2)
    have hprod_fin : ∀ S : Finset (Fin d),
        Tendsto (fun k ↦ ∏ i ∈ S, ((∫⁻ x, ‖g i x‖ₑ) +
            ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ) ^ ((d : ℝ)⁻¹)) atTop
          (𝓝 (∏ i ∈ S, (∫⁻ x, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹))) ∧
        (∏ i ∈ S, (∫⁻ x, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹)) ≠ ⊤ := fun S ↦ by
      induction S using Finset.cons_induction with
      | empty => exact ⟨by simp, by simp⟩
      | cons i S hi ih =>
        have hi_fin : (∫⁻ x, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹) ≠ ⊤ :=
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) (hg_fin i)).ne
        refine ⟨?_, by rw [Finset.prod_cons]; exact ENNReal.mul_ne_top hi_fin ih.2⟩
        simp_rw [Finset.prod_cons]
        exact ENNReal.Tendsto.mul (hf i) (Or.inr ih.2) ih.1 (Or.inr hi_fin)
    exact ENNReal.Tendsto.const_mul (hprod_fin Finset.univ).1 (Or.inr ENNReal.ofReal_ne_top)
  have hpow_step : ∀ k : ℕ, ∫⁻ x : Fin d → ℝ, ‖wn k x‖ₑ ^ q ≤
      (ENNReal.ofReal (1 / 2 : ℝ) *
        ∏ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ) +
          ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ) ^ ((d : ℝ)⁻¹)) ^ q := fun k ↦ by
    have := ENNReal.rpow_le_rpow (hstep k) hq_pos.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one] at this
  have hprod_pow : Tendsto (fun k ↦ (ENNReal.ofReal (1 / 2 : ℝ) *
      ∏ i : Fin d, ((∫⁻ x, ‖g i x‖ₑ) +
        ENNReal.ofReal (Cψ / R k) * ∫⁻ x, ‖u x‖ₑ) ^ ((d : ℝ)⁻¹)) ^ q) atTop
      (𝓝 ((ENNReal.ofReal (1 / 2 : ℝ) *
        ∏ i : Fin d, (∫⁻ x, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹)) ^ q)) :=
    (ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp hprod_lim
  have hq_inv : q⁻¹ = ((n + 1 : ℕ) : ℝ) / (d : ℝ) := by dsimp [q]; rw [inv_div]
  rw [← hq_inv]
  have hres := hfatou.trans ((Filter.liminf_le_liminf (Eventually.of_forall hpow_step)).trans_eq
    hprod_pow.liminf_eq)
  have := ENNReal.rpow_le_rpow hres (inv_nonneg.mpr hq_pos.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one] at this

/-- **Full `W^{1,1}(ℝ^d)` Gagliardo–Nirenberg–Sobolev AM–GM corollary (sharp const `1 / (2 * d)`)**
(see [brezis2011], Theorem 9.9). -/
@[main_result, cite brezis2011 "Theorem 9.9 (W^{1,1} Gagliardo–Nirenberg–Sobolev)"]
theorem gns_p1_w11_sum_le {n : ℕ} {u : (Fin (n + 2) → ℝ) → ℝ}
    {g : Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ} (hu : MemW1p 1 u g) :
    let d := n + 2
    (∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ ((d : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
        (((n + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
      ENNReal.ofReal (1 / (2 * (d : ℝ))) * ∑ i : Fin d, ∫⁻ x : Fin d → ℝ, ‖g i x‖ₑ := by
  intro d
  have hd_pos : (0 : ℝ) < d := by positivity
  have hgm := ennreal_geom_mean_le_arith_mean (d := d) (by omega)
    (fun i ↦ ∫⁻ x : Fin d → ℝ, ‖g i x‖ₑ)
  have hc : ENNReal.ofReal (1 / 2 : ℝ) * (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (2 * (d : ℝ))) := by
    rw [show (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((d : ℝ)⁻¹) by
          rw [ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
            ∏ i : Fin d, (∫⁻ x, ‖g i x‖ₑ) ^ ((d : ℝ)⁻¹) := gns_p1_w11_lintegral hu
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
          ((d : ℝ≥0∞)⁻¹ * ∑ i : Fin d, ∫⁻ x, ‖g i x‖ₑ) :=
        mul_le_mul_of_nonneg_left hgm zero_le
    _ = ENNReal.ofReal (1 / (2 * (d : ℝ))) * ∑ i : Fin d, ∫⁻ x, ‖g i x‖ₑ := by
        rw [← mul_assoc, hc]

end OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
