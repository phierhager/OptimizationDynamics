/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete

/-!
# Global Unconditional Kružkov L¹-Contraction, Uniqueness, and Linear-Advection Solutions

This module provides unconditional local and global 1D Kružkov (1970) `L¹`-contraction and
uniqueness on top of `KruzkovTheoremComplete.lean` — with zero assumed `hkato`, `hflux_drop`,
`hG_cont`, `hint_*`, `hslice_*`, `hjoint*`, or vacuous conjuncts:

1. **Exact `coneTimeTest` flux elimination & spatial strip bracket**:
   - `coneCutoff_eq_one_inside`, `coneCutoff_eq_zero_outside`, `coneCutoff_nonneg`,
     `coneCutoff_le_one`, `coneTimeTest_pointwise_le`, `coneCutoff_spatial_integral_bounds`.
2. **Unconditional local and global `L¹` contraction & uniqueness**:
   - `kruzkov_l1_contraction_and_uniqueness_uncond`: for any `L`-Lipschitz flux `f`, any
     `u, v ∈ L^∞((0, T) × ℝ) ∩ C([0, T]; L¹_loc(ℝ))` satisfying `IsKruzkovEntropySolution f T`,
     and any `0 ≤ t₀ ≤ t₁ ≤ T`, `0 ≤ R`, `x₀ : ℝ`.
   - `kruzkov_global_l1_contraction_uncond`: global `L¹(ℝ)` contraction and uniqueness via
     monotone convergence as `R → ∞`.
3. **Genuine non-constant `IsKruzkovEntropySolution` family for linear advection `f(u) = c * u`**:
   - `kruzkovEntropyFlux_linear` and `linear_advection_isKruzkovEntropySolution`.

Background references: [evans2010], [kruzkov1970], and [bressan2000].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness

section ConeCutoffBoundsAndFluxDrop

/-- Exact lower bracket: `coneCutoff x₀ R L t₁ η t x = 1` inside the backward cone
`|x - x₀| ≤ R + L * (t₁ - t)`. -/
lemma coneCutoff_eq_one_inside {x₀ R L t₁ η t x : ℝ}
    (hx : |x - x₀| ≤ R + L * (t₁ - t)) :
    coneCutoff x₀ R L t₁ η t x = 1 :=
  coneCutoff_eq_one_inside' hx

/-- Exact upper bracket: `coneCutoff x₀ R L t₁ η t x = 0` outside the `η`-thickened backward cone
`R + L * (t₁ - t) + η ≤ |x - x₀|`. -/
lemma coneCutoff_eq_zero_outside {x₀ R L t₁ η t x : ℝ} (hη : 0 < η)
    (hx : R + L * (t₁ - t) + η ≤ |x - x₀|) :
    coneCutoff x₀ R L t₁ η t x = 0 :=
  coneCutoff_eq_zero_outside' hη hx

lemma coneCutoff_nonneg {η : ℝ} (hη : 0 < η) (x₀ R L t₁ t x : ℝ) :
    0 ≤ coneCutoff x₀ R L t₁ η t x :=
  coneCutoff_nonneg' hη x₀ R L t₁ t x

lemma coneCutoff_le_one {η : ℝ} (hη : 0 < η) (x₀ R L t₁ t x : ℝ) :
    coneCutoff x₀ R L t₁ η t x ≤ 1 :=
  coneCutoff_le_one' hη x₀ R L t₁ t x

/-- Exact pointwise flux-elimination inequality for `coneTimeTest` when `2 * η < t₁ - t₀`
([kruzkov1970]). Adapted; differs from [kruzkov1970] in formalization scope. -/
@[main_result, cite kruzkov1970 "Section 3, proof of Thm. 1 (cone)" (relation := adapted)]
theorem coneTimeTest_pointwise_le {f : ℝ → ℝ} {T L x₀ R t₀ t₁ η : ℝ}
    (ht0 : 0 ≤ t₀) (ht1 : t₁ ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L) (hη : 0 < η)
    (hsep : 2 * η < t₁ - t₀)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (t x u v : ℝ) :
    let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0 ht1 hR hL hη (by linarith)
    let α' := if t ∈ Icc t₀ (t₀ + η) then -smoothRampDeriv η (t - t₀)
              else if t ∈ Icc (t₁ - η) t₁ then smoothRampDeriv η (t - (t₁ - η))
              else 0
    kruzkovEntropy v u * ψ.dt t x + kruzkovEntropyFlux f v u * ψ.dx t x ≤
      α' * (|u - v| * coneCutoff x₀ R L t₁ η t x) :=
  coneTimeTest_pointwise_le' ht0 ht1 hR hL hη hsep hf t x u v

/-- Unconditional spatial integral bracket for `|u - v| * coneCutoff` with exact `4 * M * η`
side-strip bound. -/
lemma coneCutoff_spatial_integral_bounds {M x₀ R L t₀ t₁ η t : ℝ} {u v : ℝ → ℝ}
    (_hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R) (hη : 0 < η) (ht : t ∈ Icc t₀ t₁)
    (hbd : ∀ x : ℝ, |u x - v x| ≤ 2 * M)
    (_hint : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ |u x - v x|) volume a b)
    (hintβ : IntervalIntegrable (fun x ↦ |u x - v x| * coneCutoff x₀ R L t₁ η t x)
      volume (-(|x₀| + R + L * (t₁ - t₀) + η + 1)) (|x₀| + R + L * (t₁ - t₀) + η + 1)) :
    let w := R + L * (t₁ - t)
    let R_tot := |x₀| + R + L * (t₁ - t₀) + η + 1
    (∫ x in (x₀ - w)..(x₀ + w), |u x - v x| ≤
      ∫ x in (-R_tot)..R_tot, |u x - v x| * coneCutoff x₀ R L t₁ η t x) ∧
    (∫ x in (-R_tot)..R_tot, |u x - v x| * coneCutoff x₀ R L t₁ η t x ≤
      (∫ x in (x₀ - w)..(x₀ + w), |u x - v x|) + 4 * M * η) :=
  coneCutoff_spatial_integral_bounds' hL hR hη ht hbd hintβ

/-- **Unconditional 1D Kružkov Local `L¹`-Contraction & Domain-of-Dependence Uniqueness**
([kruzkov1970]): zero `hkato`, zero `hflux_drop`, zero `hG_cont`, zero `hint_*`, zero vacuous
conjunct. Valid for all `0 ≤ t₀ ≤ t₁ ≤ T`, `0 ≤ R`, `x₀ : ℝ`. -/
@[main_result, cite kruzkov1970 "Theorem 1 (1D autonomous)" (relation := specializes)]
theorem kruzkov_l1_contraction_and_uniqueness_uncond
    {f : ℝ → ℝ} {T M L x₀ R t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |u t x - u s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |v t x - v s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    (∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0 →
      u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁) :=
  kruzkov_l1_contraction_and_uniqueness_complete hu hv hu_meas hv_meas hu_slice hv_slice hM
    hu_bd hv_bd hu_cont hv_cont hL hR ht0 ht01 ht1 hf

/-- **Global Unconditional 1D Kružkov `L¹(ℝ)` Contraction & Uniqueness** ([kruzkov1970]):
if `u t₀ - v t₀ ∈ L¹(ℝ)`, then `u t₁ - v t₁ ∈ L¹(ℝ)` with `∫ |u t₁ - v t₁| ≤ ∫ |u t₀ - v t₀|`,
and `u t₀ =ᵐ v t₀` implies `u t₁ =ᵐ v t₁`. -/
@[main_result, cite kruzkov1970 "Theorem 1 (1D global L1)" (relation := specializes)]
theorem kruzkov_global_l1_contraction_uncond
    {f : ℝ → ℝ} {T M L t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |u t x - u s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |v t x - v s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hL : 0 ≤ L) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hinit_int : Integrable (fun x ↦ |u t₀ x - v t₀ x|) volume) :
    (Integrable (fun x ↦ |u t₁ x - v t₁ x|) volume ∧
      ∫ x : ℝ, |u t₁ x - v t₁ x| ≤ ∫ x : ℝ, |u t₀ x - v t₀ x|) ∧
    (u t₀ =ᵐ[volume] v t₀ → u t₁ =ᵐ[volume] v t₁) := by
  have ht1T : t₁ ∈ Icc (0 : ℝ) T := ⟨by linarith, ht1⟩
  have hloc : ∀ n : ℕ,
      ∫ x in (-(n : ℝ))..(n : ℝ), |u t₁ x - v t₁ x| ≤ ∫ x : ℝ, |u t₀ x - v t₀ x| := fun n ↦ by
    have h1 := (kruzkov_l1_contraction_and_uniqueness_complete (x₀ := 0) (R := (n : ℝ))
      hu hv hu_meas hv_meas hu_slice hv_slice hM hu_bd hv_bd hu_cont hv_cont
      hL (Nat.cast_nonneg n) ht0 ht01 ht1 hf).1
    have h2 : ∫ x in (0 - (n : ℝ) - L * (t₁ - t₀))..(0 + (n : ℝ) + L * (t₁ - t₀)),
          |u t₀ x - v t₀ x| ≤ ∫ x : ℝ, |u t₀ x - v t₀ x| := by
      have hle : 0 - (n : ℝ) - L * (t₁ - t₀) ≤ 0 + (n : ℝ) + L * (t₁ - t₀) := by
        have : 0 ≤ L * (t₁ - t₀) := mul_nonneg hL (by linarith)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [intervalIntegral.integral_of_le hle]
      exact setIntegral_le_integral hinit_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
    simpa [zero_sub, zero_add] using h1.trans h2
  have hlint : ∫⁻ x : ℝ, ‖u t₁ x - v t₁ x‖ₑ ≤ ENNReal.ofReal (∫ x : ℝ, |u t₀ x - v t₀ x|) := by
    have hmono : ∀ n : ℕ,
        ∫⁻ x in Ioc (-(n : ℝ)) (n : ℝ), ‖u t₁ x - v t₁ x‖ₑ ≤
          ENNReal.ofReal (∫ x : ℝ, |u t₀ x - v t₀ x|) := fun n ↦ by
      have hi : IntegrableOn (fun x ↦ |u t₁ x - v t₁ x|) (Ioc (-(n : ℝ)) (n : ℝ)) volume := by
        have := isFiniteMeasure_uIoc (-(n : ℝ)) (n : ℝ)
        rw [IntegrableOn]
        have hI : uIoc (-(n : ℝ)) (n : ℝ) = Ioc (-(n : ℝ)) (n : ℝ) :=
          uIoc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [← hI]
        refine Integrable.of_bound
          (((hu_slice t₁ ht1T).sub (hv_slice t₁ ht1T)).norm.restrict) (2 * M) ?_
        filter_upwards [ae_restrict_of_ae (hu_bd t₁ ht1T), ae_restrict_of_ae (hv_bd t₁ ht1T)]
          with x h1 h2
        rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
      have heq : ∫⁻ x in Ioc (-(n : ℝ)) (n : ℝ), ‖u t₁ x - v t₁ x‖ₑ =
          ENNReal.ofReal (∫ x in (-(n : ℝ))..(n : ℝ), |u t₁ x - v t₁ x|) := by
        rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
          ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        simp [Real.enorm_eq_ofReal_abs]
      rw [heq]
      exact ENNReal.ofReal_le_ofReal (hloc n)
    have hsup : ⋃ n : ℕ, Ioc (-(n : ℝ)) (n : ℝ) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hdir : Monotone (fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ)) := fun m n hmn x hx ↦
      ⟨by linarith [Nat.cast_le (α := ℝ).mpr hmn, hx.1],
       by linarith [Nat.cast_le (α := ℝ).mpr hmn, hx.2]⟩
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hsup,
        setLIntegral_iUnion_of_directed _ hdir.directed_le]
    exact iSup_le hmono
  have hint_t1 : Integrable (fun x ↦ |u t₁ x - v t₁ x|) volume := by
    refine ⟨((hu_slice t₁ ht1T).sub (hv_slice t₁ ht1T)).norm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    have heq : ∫⁻ x : ℝ, ENNReal.ofReal |u t₁ x - v t₁ x| = ∫⁻ x : ℝ, ‖u t₁ x - v t₁ x‖ₑ :=
      lintegral_congr fun x ↦ by simp [Real.enorm_eq_ofReal_abs]
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hglobal : ∫ x : ℝ, |u t₁ x - v t₁ x| ≤ ∫ x : ℝ, |u t₀ x - v t₀ x| := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_t1
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have h2 : ∫⁻ x : ℝ, ENNReal.ofReal |u t₁ x - v t₁ x| = ∫⁻ x : ℝ, ‖u t₁ x - v t₁ x‖ₑ :=
      lintegral_congr fun x ↦ by simp [Real.enorm_eq_ofReal_abs]
    rw [h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun _ ↦ abs_nonneg _)).mp (h1.trans_le hlint)
  refine ⟨⟨hint_t1, hglobal⟩, fun hinit_ae ↦ ?_⟩
  have hz : ∫ x : ℝ, |u t₀ x - v t₀ x| = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hinit_ae] with x hx; simp [hx]
  have hz1 : ∫ x : ℝ, |u t₁ x - v t₁ x| = 0 :=
    le_antisymm (hglobal.trans_eq hz) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_t1).mp hz1
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

end ConeCutoffBoundsAndFluxDrop

section LinearAdvectionEntropySolutions

/-- Exact Kružkov entropy flux identity for linear advection `f(u) = c * u`:
`kruzkovEntropyFlux (fun z ↦ c * z) k u = c * |u - k|` for all `c, k, u : ℝ`. -/
theorem kruzkovEntropyFlux_linear (c k u : ℝ) :
    kruzkovEntropyFlux (fun z ↦ c * z) k u = c * kruzkovEntropy k u := by
  unfold kruzkovEntropy
  by_cases h : k ≤ u
  · rw [kruzkovEntropyFlux_of_le _ h, abs_of_nonneg (by linarith)]; ring
  · push Not at h
    rw [kruzkovEntropyFlux_of_lt _ h, abs_of_neg (by linarith)]; ring

/-- Genuine non-constant `IsKruzkovEntropySolution` for linear advection `f(u) = c * u`:
for any wave speed `c : ℝ`, any horizon `T ≥ 0`, and any continuous profile `g : ℝ → ℝ`,
`u(t, x) := g(x - c * t)` satisfies `IsKruzkovEntropySolution (c * ·) T u` unconditionally. -/
@[main_result, folklore]
theorem linear_advection_isKruzkovEntropySolution (c : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IsKruzkovEntropySolution (fun z ↦ c * z) T (fun t x ↦ g (x - c * t)) := by
  intro k φ _hφ_nn
  have hrew : (∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (kruzkovEntropy k (g (x - c * t)) * φ.dt t x +
        kruzkovEntropyFlux (fun z ↦ c * z) k (g (x - c * t)) * φ.dx t x)) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) := by
    refine intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [kruzkovEntropyFlux_linear]; unfold kruzkovEntropy; ring
  rw [hrew]
  set B : ℝ := φ.R + |c| * T
  have hcont_orig : Continuous (fun p : ℝ × ℝ ↦
      |g (p.2 - c * p.1) - k| * (φ.dt p.1 p.2 + c * φ.dx p.1 p.2)) :=
    ((hg.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).sub
      continuous_const).abs.mul (φ.continuous_dt.add (continuous_const.mul φ.continuous_dx))
  have hcont_char : Continuous (fun p : ℝ × ℝ ↦
      |g p.2 - k| * (φ.dt p.1 (p.2 + c * p.1) + c * φ.dx p.1 (p.2 + c * p.1))) :=
    ((hg.comp continuous_snd).sub continuous_const).abs.mul
      ((φ.continuous_dt.comp (continuous_fst.prodMk
          (continuous_snd.add (continuous_const.mul continuous_fst)))).add
        (continuous_const.mul (φ.continuous_dx.comp (continuous_fst.prodMk
          (continuous_snd.add (continuous_const.mul continuous_fst))))))
  have hshift_eq : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) =
      ∫ t in (0 : ℝ)..T, ∫ z in (-B)..B,
        |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hct : |c * t| ≤ |c| * T := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c)
    have h2 : ∫ z in (-B)..B, |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) =
        ∫ x in (-B + c * t)..(B + c * t), |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) := by
      have := intervalIntegral.integral_comp_add_right
        (fun x ↦ |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x)) (c * t) (a := -B) (b := B)
      simpa [add_sub_cancel_right] using this
    have h3 : ∫ x in (-B + c * t)..(B + c * t),
          |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) =
        ∫ x in (-φ.R)..φ.R, |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) := by
      have hlo : -B + c * t ≤ -φ.R := by have := (abs_le.mp hct).2; dsimp [B]; linarith
      have hhi : φ.R ≤ B + c * t := by have := (abs_le.mp hct).1; dsimp [B]; linarith
      have hci : ∀ a b : ℝ, IntervalIntegrable
          (fun x ↦ |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x)) volume a b := fun a b ↦
        (hcont_orig.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      have hzL : ∫ x in (-B + c * t)..(-φ.R),
          |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hlo] at hx
        have ⟨hdt, hdx⟩ := testFunction1D_derivs_zero_of_outside φ t x (Or.inl hx.2)
        simp [hdt, hdx]
      have hzR : ∫ x in φ.R..(B + c * t),
          |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hhi] at hx
        have ⟨hdt, hdx⟩ := testFunction1D_derivs_zero_of_outside φ t x (Or.inr hx.1)
        simp [hdt, hdx]
      have i1 := hci (-B + c * t) (-φ.R)
      have i2 := hci (-φ.R) φ.R
      have i3 := hci φ.R (B + c * t)
      rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2, hzL, hzR]
      ring
    linarith
  rw [hshift_eq]
  have hB_le : -B ≤ B := by
    dsimp [B]; linarith [φ.hR_pos, mul_nonneg (abs_nonneg c) hT]
  have hswap : ∫ t in (0 : ℝ)..T, ∫ z in (-B)..B,
        |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) =
      ∫ z in (-B)..B, ∫ t in (0 : ℝ)..T,
        |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) := by
    simp_rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hB_le]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        |g p.2 - k| * (φ.dt p.1 (p.2 + c * p.1) + c * φ.dx p.1 (p.2 + c * p.1)))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-B) B))) := by
      have hi := hcont_char.continuousOn.integrableOn_compact
        (μ := (volume : Measure (ℝ × ℝ)))
        (isCompact_Icc.prod isCompact_Icc (s := Icc (0 : ℝ) T) (t := Icc (-B) B))
      rw [Measure.prod_restrict]
      exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hswap]
  have hzero_all : ∀ z : ℝ,
      ∫ t in (0 : ℝ)..T, |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) = 0 := by
    intro z
    rw [intervalIntegral.integral_const_mul]
    have hftc : ∫ t in (0 : ℝ)..T, (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) = 0 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun s ↦ φ.toFun s (z + c * s))
            (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) t := fun t _ ↦ by
        have hfd := (φ.contDiff.differentiable (by decide) (t, z + c * t)).hasFDerivAt
        have hpath : HasDerivAt (fun s : ℝ ↦ (s, z + c * s)) ((1 : ℝ), c) t :=
          (hasDerivAt_id t).prodMk
            (((hasDerivAt_const t z).add ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring))
        have hcomp := hfd.comp_hasDerivAt t hpath
        have hp1 : HasDerivAt (fun s : ℝ ↦ (s, z + c * t)) ((1 : ℝ), (0 : ℝ)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (z + c * t))
        have hp2 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) (z + c * t) :=
          (hasDerivAt_const (z + c * t) t).prodMk (hasDerivAt_id (z + c * t))
        have hdt_eq : fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) (t, z + c * t) (1, 0) =
            φ.dt t (z + c * t) := (hfd.comp_hasDerivAt t hp1).deriv.symm
        have hdx_eq : fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) (t, z + c * t) (0, 1) =
            φ.dx t (z + c * t) := (hfd.comp_hasDerivAt (z + c * t) hp2).deriv.symm
        have hlin : fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) (t, z + c * t) (1, c) =
            φ.dt t (z + c * t) + c * φ.dx t (z + c * t) := by
          have : ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [this, map_add, map_smul, smul_eq_mul, hdt_eq, hdx_eq]
        exact hcomp.congr_deriv hlin
      have hi : IntervalIntegrable (fun t ↦ φ.dt t (z + c * t) + c * φ.dx t (z + c * t))
          volume 0 T :=
        ((φ.continuous_dt.comp (continuous_id.prodMk
            (continuous_const.add (continuous_const.mul continuous_id)))).add
          (continuous_const.mul (φ.continuous_dx.comp (continuous_id.prodMk
            (continuous_const.add (continuous_const.mul continuous_id)))))).intervalIntegrable 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
        φ.supp_time T _ (Or.inr le_rfl), φ.supp_time 0 _ (Or.inl le_rfl), sub_self]
    rw [hftc, mul_zero]
  simp [hzero_all]

end LinearAdvectionEntropySolutions

end OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness
