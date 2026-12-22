/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Martingale.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Martingale type of Banach spaces

A Banach space `E` has *martingale type `p`* with constant `C` if every `E`-valued `L^p`
martingale `M` on every filtered probability space satisfies
`E ‖M n‖ ^ p ≤ C ^ p (E ‖M 0‖ ^ p + ∑ k < n, E ‖M (k + 1) - M k‖ ^ p)`.
For `1 < p ≤ 2` this is the probabilistic counterpart of `p`-uniform smoothness: the real line and
Hilbert spaces have type `2`, and a space whose norm satisfies the *smoothness inequality*
`‖x + y‖ ^ p ≤ ‖x‖ ^ p + j x y + C_s ‖y‖ ^ p` for a continuous duality-type map
`j : E → StrongDual ℝ E` with `‖j x‖ ≤ C_j ‖x‖ ^ (p - 1)` has martingale type `p` with constant
`C_s ^ (1 / p)`.

## Main definitions

* `ProbabilityTheory.HasSmoothnessData E p Cs Cj`: `E` carries a smoothness inequality.
* `ProbabilityTheory.HasMartingaleType E p C`: `E` has martingale type `p` with constant `C`.

## Main results

* `MeasureTheory.integral_clm_apply_eq_zero_of_condExp_eq_zero`: `∫ Φ g = 0` for an
  `m`-measurable random functional `Φ` and a conditionally centered `g`.
* `MeasureTheory.Martingale.clm_comp`: martingales are preserved by continuous linear maps.
* `MeasureTheory.integral_norm_rpow_add_le_of_smooth`,
  `MeasureTheory.Martingale.integral_norm_rpow_le_of_smooth`: the moment inequality under a
  smoothness inequality, for one conditionally centered step and for martingales.
* `Real.rpow_sub_one_mul_le_rpow_add_rpow`: the crude Young inequality
  `a ^ (p - 1) b ≤ a ^ p + b ^ p`.
* `MeasureTheory.Martingale.integral_norm_sq_eq`: the Pythagorean identity for martingales in
  inner product spaces.
* `ProbabilityTheory.HasSmoothnessData.hasMartingaleType`: smoothness implies martingale type.
* `ProbabilityTheory.hasMartingaleType_two_of_innerProductSpace`: Hilbert spaces have martingale
  type `2` with constant `1`.

## Implementation notes

`HasMartingaleType` quantifies over filtered probability spaces in a fixed universe, which is a
parameter of the definition.

## References

* [pisier1975]
-/

@[expose] public section

open Filter Finset
open scoped ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Real

/-- A crude Young inequality `a ^ (p - 1) b ≤ a ^ p + b ^ p` for `a, b ≥ 0` and `p > 1`. -/
theorem rpow_sub_one_mul_le_rpow_add_rpow {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hconj : Real.HolderConjugate (Real.conjExponent p) p :=
    (Real.HolderConjugate.conjExponent hp).symm
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg ha (p - 1)) hb hconj
  have hpow : (a ^ (p - 1)) ^ Real.conjExponent p = a ^ p := by
    rw [← Real.rpow_mul ha]
    congr 1
    rw [Real.conjExponent]
    field_simp
  rw [hpow] at hy
  have hcge : 1 ≤ Real.conjExponent p := by
    rw [Real.conjExponent, le_div_iff₀ (by linarith)]
    linarith
  have hd1 : a ^ p / Real.conjExponent p ≤ a ^ p := div_le_self (Real.rpow_nonneg ha p) hcge
  have hd2 : b ^ p / p ≤ b ^ p := div_le_self (Real.rpow_nonneg hb p) (by linarith)
  linarith

end Real

namespace MeasureTheory

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Conditional orthogonality.** If `Φ` is an `m`-measurable random continuous linear functional
and `g` is conditionally centered, `μ[g | m] = 0`, then `∫ Φ ω (g ω) = 0`. -/
theorem integral_clm_apply_eq_zero_of_condExp_eq_zero {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {Φ : Ω → StrongDual ℝ E} {g : Ω → E}
    (hΦ : StronglyMeasurable[m] Φ) (hΦg : Integrable (fun ω ↦ Φ ω (g ω)) μ)
    (hg : Integrable g μ) (hg0 : μ[g | m] =ᵐ[μ] 0) :
    ∫ ω, Φ ω (g ω) ∂μ = 0 := by
  set ev : StrongDual ℝ E →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  have hev : ∀ (φ : StrongDual ℝ E) (x : E), ev φ x = φ x := fun φ x ↦ rfl
  have hpull := condExp_bilin_of_stronglyMeasurable_left ev hΦ (by simpa only [hev] using hΦg) hg
  calc ∫ ω, Φ ω (g ω) ∂μ = ∫ ω, ev (Φ ω) (g ω) ∂μ := rfl
    _ = ∫ ω, μ[fun ω ↦ ev (Φ ω) (g ω) | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, ev (Φ ω) (μ[g | m] ω) ∂μ := integral_congr_ae hpull
    _ = 0 := by
        rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_, integral_zero]
        filter_upwards [hg0] with ω hω
        rw [hω, Pi.zero_apply, map_zero]

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → E}

/-- The image of a martingale under a continuous linear map is a martingale. -/
theorem Martingale.clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hM : Martingale M ℱ μ) (T : E →L[ℝ] F) : Martingale (fun n ω ↦ T (M n ω)) ℱ μ := by
  refine ⟨fun n ↦ T.continuous.comp_stronglyMeasurable (hM.stronglyAdapted n), fun i j hij ↦ ?_⟩
  filter_upwards [T.comp_condExp_comm (m := ℱ i) (hM.integrable j), hM.condExp_ae_eq hij]
    with ω h1 h2
  rw [← show (T ∘ M j) = fun ω ↦ T (M j ω) from rfl, ← h1, Function.comp_apply, h2]

/-- The increments of a martingale are conditionally centered. -/
theorem Martingale.condExp_sub_eq_zero (hM : Martingale M ℱ μ) (n : ℕ) :
    μ[M (n + 1) - M n | ℱ n] =ᵐ[μ] 0 := by
  filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
    hM.condExp_ae_eq (Nat.le_succ n), hM.condExp_ae_eq (le_refl n)] with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `‖f‖ ^ p` is integrable for `f ∈ L^p`, `1 ≤ p < ∞`. -/
theorem MemLp.integrable_norm_rpow_ofReal {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {f : Ω → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
  have := hf.integrable_norm_rpow (by simp; linarith) (by simp)
  rwa [ENNReal.toReal_ofReal (by linarith)] at this

/-- **One step of the moment inequality under a smoothness inequality.** If the norm of `E`
satisfies `‖x + y‖ ^ p ≤ ‖x‖ ^ p + j x y + C_s ‖y‖ ^ p` for a continuous `j : E → StrongDual ℝ E`
with `‖j x‖ ≤ C_j ‖x‖ ^ (p - 1)`, then for an `m`-measurable `S ∈ L^p` and a conditionally
centered `X ∈ L^p`, `μ[X | m] = 0`, `E ‖S + X‖ ^ p ≤ E ‖S‖ ^ p + C_s E ‖X‖ ^ p`. -/
theorem integral_norm_rpow_add_le_of_smooth [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) {p Cs Cj : ℝ} (hp : 1 < p) (hCj : 0 ≤ Cj) (j : E → StrongDual ℝ E)
    (hj : Continuous j) (hS1 : ∀ x y : E, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + j x y + Cs * ‖y‖ ^ p)
    (hS2 : ∀ x : E, ‖j x‖ ≤ Cj * ‖x‖ ^ (p - 1)) {S X : Ω → E} (hS : StronglyMeasurable[m] S)
    (hSp : MemLp S (ENNReal.ofReal p) μ) (hXp : MemLp X (ENNReal.ofReal p) μ)
    (hX : μ[X | m] =ᵐ[μ] 0) :
    ∫ ω, ‖S ω + X ω‖ ^ p ∂μ ≤ ∫ ω, ‖S ω‖ ^ p ∂μ + Cs * ∫ ω, ‖X ω‖ ^ p ∂μ := by
  have hXint : Integrable X μ := hXp.integrable (by simpa using hp.le)
  have hIS : Integrable (fun ω ↦ ‖S ω‖ ^ p) μ := hSp.integrable_norm_rpow_ofReal hp.le
  have hIX : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ := hXp.integrable_norm_rpow_ofReal hp.le
  have hΦ : StronglyMeasurable[m] (fun ω ↦ j (S ω)) := hj.comp_stronglyMeasurable hS
  have haesm : AEStronglyMeasurable[m0] (fun ω ↦ j (S ω) (X ω)) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ).flip).aestronglyMeasurable_comp₂
      (hΦ.mono hm).aestronglyMeasurable hXint.aestronglyMeasurable
  have hIcross : Integrable (fun ω ↦ j (S ω) (X ω)) μ := by
    refine ((hIS.add hIX).const_mul Cj).mono' haesm (ae_of_all _ fun ω ↦ ?_)
    calc ‖j (S ω) (X ω)‖ ≤ ‖j (S ω)‖ * ‖X ω‖ := (j (S ω)).le_opNorm (X ω)
      _ ≤ Cj * ‖S ω‖ ^ (p - 1) * ‖X ω‖ := by gcongr; exact hS2 (S ω)
      _ = Cj * (‖S ω‖ ^ (p - 1) * ‖X ω‖) := by ring
      _ ≤ Cj * (‖S ω‖ ^ p + ‖X ω‖ ^ p) := by
          gcongr; exact Real.rpow_sub_one_mul_le_rpow_add_rpow hp (norm_nonneg _) (norm_nonneg _)
  have hcross : ∫ ω, j (S ω) (X ω) ∂μ = 0 :=
    integral_clm_apply_eq_zero_of_condExp_eq_zero hm hΦ hIcross hXint hX
  have hmono : ∫ ω, ‖S ω + X ω‖ ^ p ∂μ ≤
      ∫ ω, (‖S ω‖ ^ p + j (S ω) (X ω) + Cs * ‖X ω‖ ^ p) ∂μ :=
    integral_mono ((hSp.add hXp).integrable_norm_rpow_ofReal hp.le)
      ((hIS.add hIcross).add (hIX.const_mul Cs)) fun ω ↦ hS1 (S ω) (X ω)
  rw [integral_add (f := fun ω ↦ ‖S ω‖ ^ p + j (S ω) (X ω)) (g := fun ω ↦ Cs * ‖X ω‖ ^ p)
    (hIS.add hIcross) (hIX.const_mul Cs), integral_add (f := fun ω ↦ ‖S ω‖ ^ p)
    (g := fun ω ↦ j (S ω) (X ω)) hIS hIcross, hcross, integral_const_mul] at hmono
  linarith

/-- **Martingale moment inequality under a smoothness inequality.** If the norm of `E` satisfies
`‖x + y‖ ^ p ≤ ‖x‖ ^ p + j x y + C_s ‖y‖ ^ p` for a continuous `j : E → StrongDual ℝ E` with
`‖j x‖ ≤ C_j ‖x‖ ^ (p - 1)`, then every `L^p` martingale satisfies
`E ‖M n‖ ^ p ≤ E ‖M 0‖ ^ p + C_s ∑ k < n, E ‖M (k + 1) - M k‖ ^ p`. -/
theorem Martingale.integral_norm_rpow_le_of_smooth [IsFiniteMeasure μ] {p Cs Cj : ℝ}
    (hp : 1 < p) (hCj : 0 ≤ Cj) (j : E → StrongDual ℝ E) (hj : Continuous j)
    (hS1 : ∀ x y : E, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + j x y + Cs * ‖y‖ ^ p)
    (hS2 : ∀ x : E, ‖j x‖ ≤ Cj * ‖x‖ ^ (p - 1)) (hM : Martingale M ℱ μ)
    (hMp : ∀ n, MemLp (M n) (ENNReal.ofReal p) μ) (n : ℕ) :
    ∫ ω, ‖M n ω‖ ^ p ∂μ ≤
      ∫ ω, ‖M 0 ω‖ ^ p ∂μ + Cs * ∑ k ∈ range n, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ p ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := integral_norm_rpow_add_le_of_smooth (ℱ.le n) hp hCj j hj hS1 hS2
      (hM.stronglyAdapted n) (hMp n) ((hMp (n + 1)).sub (hMp n)) (hM.condExp_sub_eq_zero n)
    simp only [Pi.sub_apply, add_sub_cancel] at hstep
    rw [Finset.sum_range_succ, mul_add]
    linarith

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {N : ℕ → Ω → H}

/-- **Pythagorean identity for martingales.** A square integrable martingale in a real inner
product space satisfies `E ‖N n‖² = E ‖N 0‖² + ∑ k < n, E ‖N (k + 1) - N k‖²`. -/
theorem Martingale.integral_norm_sq_eq [IsFiniteMeasure μ] (hN : Martingale N ℱ μ)
    (hN2 : ∀ n, MemLp (N n) 2 μ) (n : ℕ) :
    ∫ ω, ‖N n ω‖ ^ 2 ∂μ =
      ∫ ω, ‖N 0 ω‖ ^ 2 ∂μ + ∑ k ∈ range n, ∫ ω, ‖N (k + 1) ω - N k ω‖ ^ 2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    set S := N n
    set X : Ω → H := N (n + 1) - N n
    have hXmem : MemLp X 2 μ := (hN2 (n + 1)).sub (hN2 n)
    have hIS : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ := (hN2 n).integrable_norm_pow two_ne_zero
    have hIX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hXmem.integrable_norm_pow two_ne_zero
    have hΦ : StronglyMeasurable[ℱ n] (fun ω ↦ (2 : ℝ) • innerSL ℝ (S ω)) :=
      ((innerSL ℝ (E := H)).continuous.const_smul (2 : ℝ)).comp_stronglyMeasurable
        (hN.stronglyAdapted n)
    have hcrossInt : Integrable (fun ω ↦ ((2 : ℝ) • innerSL ℝ (S ω)) (X ω)) μ := by
      refine (hIS.add hIX).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact ((hN2 n).aestronglyMeasurable.inner hXmem.aestronglyMeasurable).const_mul 2
          |>.congr (ae_of_all _ fun ω ↦ by simp [innerSL_apply_apply, S])
      · calc ‖((2 : ℝ) • innerSL ℝ (S ω)) (X ω)‖ = 2 * |⟪S ω, X ω⟫| := by
              simp [innerSL_apply_apply]
          _ ≤ 2 * (‖S ω‖ * ‖X ω‖) := by gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ ‖S ω‖ ^ 2 + ‖X ω‖ ^ 2 := by nlinarith [sq_nonneg (‖S ω‖ - ‖X ω‖)]
    have hcross : ∫ ω, ((2 : ℝ) • innerSL ℝ (S ω)) (X ω) ∂μ = 0 :=
      integral_clm_apply_eq_zero_of_condExp_eq_zero (ℱ.le n) hΦ hcrossInt
        (hXmem.integrable one_le_two) (hN.condExp_sub_eq_zero n)
    have hpt : ∀ ω, ‖N (n + 1) ω‖ ^ 2 =
        ‖S ω‖ ^ 2 + ((2 : ℝ) • innerSL ℝ (S ω)) (X ω) + ‖X ω‖ ^ 2 := by
      intro ω
      have : N (n + 1) ω = S ω + X ω := by simp [S, X]
      rw [this, norm_add_sq_real]
      simp [innerSL_apply_apply]
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_add (f := fun ω ↦ ‖S ω‖ ^ 2 + ((2 : ℝ) • innerSL ℝ (S ω)) (X ω))
        (g := fun ω ↦ ‖X ω‖ ^ 2) (hIS.add hcrossInt) hIX,
      integral_add (f := fun ω ↦ ‖S ω‖ ^ 2) (g := fun ω ↦ ((2 : ℝ) • innerSL ℝ (S ω)) (X ω))
        hIS hcrossInt, hcross, ih, Finset.sum_range_succ]
    simp only [X, Pi.sub_apply]
    ring

end InnerProduct

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- `E` *carries a smoothness inequality of power type `p`* with constants `C_s, C_j`: there is a
continuous map `j : E → StrongDual ℝ E` such that `‖x + y‖ ^ p ≤ ‖x‖ ^ p + j x y + C_s ‖y‖ ^ p`
and `‖j x‖ ≤ C_j ‖x‖ ^ (p - 1)`. For `1 < p ≤ 2`, a Banach space is super-reflexive if and only
if it admits an equivalent norm with this property for some such `p` (Pisier's renorming
theorem, not formalized). -/
def HasSmoothnessData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p Cs Cj : ℝ) :
    Prop :=
  ∃ j : E → StrongDual ℝ E, Continuous j ∧
    (∀ x y, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + j x y + Cs * ‖y‖ ^ p) ∧ ∀ x, ‖j x‖ ≤ Cj * ‖x‖ ^ (p - 1)

universe u

/-- `E` *has martingale type `p` with constant `C`*: every `E`-valued martingale `M` with
`M n ∈ L^p` on a filtered probability space (with sample space in universe `u`) satisfies
`E ‖M n‖ ^ p ≤ C ^ p (E ‖M 0‖ ^ p + ∑ k < n, E ‖M (k + 1) - M k‖ ^ p)`. -/
def HasMartingaleType (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p C : ℝ) : Prop :=
  ∀ ⦃Ω : Type u⦄ [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → E), Martingale M ℱ μ →
    (∀ n, MemLp (M n) (ENNReal.ofReal p) μ) → ∀ n,
      ∫ ω, ‖M n ω‖ ^ p ∂μ ≤
        C ^ p * (∫ ω, ‖M 0 ω‖ ^ p ∂μ + ∑ k ∈ range n, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ p ∂μ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Martingale type with constant `C ≥ 0` implies martingale type with any larger constant. -/
theorem HasMartingaleType.mono {p C C' : ℝ} (h : HasMartingaleType.{u} E p C) (hp : 0 ≤ p)
    (hC : 0 ≤ C) (hCC' : C ≤ C') : HasMartingaleType.{u} E p C' := by
  intro Ω mΩ μ _ ℱ M hM hMp n
  have hS : 0 ≤ ∫ ω, ‖M 0 ω‖ ^ p ∂μ + ∑ k ∈ range n, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ p ∂μ :=
    add_nonneg (integral_nonneg fun ω ↦ by positivity)
      (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by positivity)
  exact (h μ ℱ M hM hMp n).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hC hCC' hp) hS)

/-- **Smoothness implies martingale type.** If `E` carries a smoothness inequality of power type
`p > 1` with constant `C_s ≥ 1`, then `E` has martingale type `p` with constant `C_s ^ (1 / p)`.

This is the smoothness half of the theorem of [pisier1975] relating martingale type and uniform
smoothness (the source could not be checked: paywalled). It differs from the source, whose main
theorem renorms super-reflexive spaces, by taking the smoothness inequality as a hypothesis and
by keeping the constant `C_s ^ (1 / p)` explicit. The hypothesis `1 ≤ C_s` costs nothing: on a
nontrivial space it follows from the smoothness inequality itself (take `x = 0`). -/
@[main_result, cite pisier1975 (relation := adapted)]
theorem HasSmoothnessData.hasMartingaleType {p Cs Cj : ℝ} (hp : 1 < p) (hCs : 1 ≤ Cs)
    (hCj : 0 ≤ Cj) (h : HasSmoothnessData E p Cs Cj) :
    HasMartingaleType.{u} E p (Cs ^ (1 / p)) := by
  obtain ⟨j, hj, hS1, hS2⟩ := h
  intro Ω mΩ μ _ ℱ M hM hMp n
  have hC : (Cs ^ (1 / p)) ^ p = Cs := by
    rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
  rw [hC]
  have h0 : 0 ≤ ∫ ω, ‖M 0 ω‖ ^ p ∂μ := integral_nonneg fun ω ↦ by positivity
  have := hM.integral_norm_rpow_le_of_smooth hp hCj j hj hS1 hS2 hMp n
  nlinarith

/-- Every real inner product space carries the smoothness inequality of power type `2` with
constants `1, 2`, namely the identity `‖x + y‖² = ‖x‖² + 2 ⟪x, y⟫ + ‖y‖²`. -/
theorem hasSmoothnessData_two_of_innerProductSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasSmoothnessData H 2 1 2 := by
  have hsq : ∀ z : H, ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ 2 := fun z ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨fun x ↦ (2 : ℝ) • innerSL ℝ x, (innerSL ℝ (E := H)).continuous.const_smul (2 : ℝ),
    fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [hsq, norm_add_sq_real, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    linarith
  · rw [norm_smul, innerSL_apply_norm, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.norm_ofNat]

/-- **Hilbert spaces have martingale type `2` with constant `1`.** -/
theorem hasMartingaleType_two_of_innerProductSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : HasMartingaleType.{u} H 2 1 := by
  simpa using (hasSmoothnessData_two_of_innerProductSpace H).hasMartingaleType.{u} one_lt_two
    le_rfl zero_le_two

end ProbabilityTheory
