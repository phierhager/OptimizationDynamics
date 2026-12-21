/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.Invariance
import OptimizationDynamics.Meta.Provenance

/-! # Non-Feller Foster–Lyapunov drift criteria on arbitrary measurable spaces

Without topology, compactness, Feller continuity, standard-Borel assumptions, or aperiodicity,
a measurable Foster–Lyapunov drift inequality together with minorization on a measurable
small (or `m`-step small/petite) set constructs an invariant probability measure with an
explicit finite Lyapunov moment via the Nummelin taboo potential series.

Given a Markov kernel `K : Kernel S S`, a measurable set `C : Set S`, `α ∈ (0, 1]`, and a
probability measure `ν` with `∀ x ∈ C, α • ν ≤ K x`, the taboo kernel
```
  T x = if x ∈ C then K x - α • ν else K x
```
satisfies `K x = T x + (α • C.indicator 1 x) • ν`. Under `∫⁻ V d(K x) ≤ λ V x + b 1_C(x)`
with `λ < 1` and `V ≥ 1`, the renewal measure `μ* = ∑_{n=0}^∞ T^n ∘ₘ ν` satisfies:

* exact telescoping `∑_{k<N} α (T^k ν)(C) + (T^N ν)(S) = 1`;
* finite moment `∫⁻ V dμ* ≤ (∫⁻ V dν + b / α) / (1 - λ) < ∞` and `1 ≤ μ*(S) < ∞`;
* exact invariance `K ∘ₘ μ* = μ*`;
* normalization `π = (μ*(S))⁻¹ • μ*` is an invariant probability with finite `V`-moment.

The module also covers:

* `m`-step small-set minorization `∀ x ∈ C, α • ν ≤ K^m x` by averaging `π_m` over one cycle;
* global drift `∫⁻ V d(K x) ≤ γ V x + K_d` with minorization on `{x | V x ≤ R}` for
  `R > K_d / (1 - γ)`;
* explicit moment bounds `∫⁻ V dπ ≤ b / (1 - λ)` and return-set lower bounds for any
  finite-moment invariant probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

lemma mul_eq_comp (K L : Kernel S S) : K * L = K ∘ₖ L := by
  exact (show K * L = K ∘ₖ L from by ext x s; rfl)

instance isMarkovKernel_pow (K : Kernel S S) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (K ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ m ih =>
    rw [pow_succ', mul_eq_comp]
    have : IsMarkovKernel (K ^ m) := ih
    exact IsMarkovKernel.comp K (K ^ m)

/-- Iterated Markov kernel power `K^m` coincides with `Measure.bind` iteration. -/
lemma pow_comp_measure (K : Kernel S S) (m : ℕ) (μ : Measure S) :
    (K ^ m) ∘ₘ μ = (fun ρ ↦ K ∘ₘ ρ)^[m] μ := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact Measure.id_comp
  | succ m ih =>
    rw [pow_succ', mul_eq_comp, ← Measure.comp_assoc, ih, iterate_succ_apply']

lemma pow_invariant_of_invariant {K : Kernel S S} {π : Measure S}
    (hπ : K.Invariant π) (m : ℕ) : (K ^ m).Invariant π := by
  change (K ^ m) ∘ₘ π = π
  rw [pow_comp_measure]
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', ih]; exact hπ

lemma pow_lintegral_drift {K : Kernel S S} [IsMarkovKernel K] {V : S → ℝ≥0} (hV : Measurable V)
    {γ K_d : ℝ≥0} (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d) (m : ℕ) (x : S) :
    ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ m) x ≤
      (γ ^ m : ℝ≥0) * (V x : ℝ≥0∞) + (∑ j ∈ range m, γ ^ j * K_d : ℝ≥0) := by
  induction m with
  | zero =>
    rw [pow_zero]
    have hdir : (1 : Kernel S S) x = Measure.dirac x := rfl
    rw [hdir, lintegral_dirac' x hV.coe_nnreal_ennreal]
    simp
  | succ m ih =>
    rw [pow_succ', show ((K * K ^ m : Kernel S S) x) = (K ∘ₘ (K ^ m) x) from
      Kernel.comp_apply K (K ^ m) x,
      Measure.lintegral_bind K.aemeasurable hV.coe_nnreal_ennreal.aemeasurable]
    calc ∫⁻ z, ∫⁻ y, (V y : ℝ≥0∞) ∂K z ∂(K ^ m) x
        ≤ ∫⁻ z, (γ : ℝ≥0∞) * (V z : ℝ≥0∞) + K_d ∂(K ^ m) x := lintegral_mono hD
      _ = (γ : ℝ≥0∞) * ∫⁻ z, (V z : ℝ≥0∞) ∂(K ^ m) x + K_d := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
            MeasureTheory.lintegral_const, measure_univ, mul_one]
      _ ≤ (γ : ℝ≥0∞) * ((γ ^ m : ℝ≥0) * (V x : ℝ≥0∞) + (∑ j ∈ range m, γ ^ j * K_d : ℝ≥0)) +
            K_d := by gcongr
      _ = (γ ^ (m + 1) : ℝ≥0) * (V x : ℝ≥0∞) + (∑ j ∈ range (m + 1), γ ^ j * K_d : ℝ≥0) := by
          push_cast
          rw [mul_add, ← mul_assoc, ← pow_succ', sum_range_succ', Finset.mul_sum]
          have hsum : (∑ i ∈ range m, (γ : ℝ≥0∞) * ((γ : ℝ≥0∞) ^ i * (K_d : ℝ≥0∞))) =
              ∑ i ∈ range m, (γ : ℝ≥0∞) ^ (i + 1) * (K_d : ℝ≥0∞) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← pow_succ']
          rw [hsum, pow_zero, one_mul]
          ac_rfl

/-- For any finite-moment invariant probability under `P V ≤ λ V + b 1_C` with `λ < 1`,
the invariant moment obeys `∫⁻ V dπ ≤ (b / (1 - λ)) * π(C)`. -/
theorem foster_lyapunov_invariant_moment_le {K : Kernel S S}
    {V : S → ℝ≥0} (hV : Measurable V) {C : Set S} (hC : MeasurableSet C)
    {lam b : ℝ≥0} (hlam : lam < 1)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      lam * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x)
    {π : Measure S} (hπ : K.Invariant π)
    (hfin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞) :
    ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ ((b / (1 - lam) : ℝ≥0) : ℝ≥0∞) * π C := by
  have h1 : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤
      (lam : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞) ∂π + (b : ℝ≥0∞) * π C := by
    calc ∫⁻ x, (V x : ℝ≥0∞) ∂π
        = ∫⁻ y, (V y : ℝ≥0∞) ∂(K ∘ₘ π) := by rw [hπ]
      _ = ∫⁻ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ∂π :=
          Measure.lintegral_bind K.aemeasurable hV.coe_nnreal_ennreal.aemeasurable
      _ ≤ ∫⁻ x, (lam : ℝ≥0∞) * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x ∂π :=
          lintegral_mono hD
      _ = (lam : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞) ∂π + (b : ℝ≥0∞) * π C := by
          rw [lintegral_add_right _ (measurable_const.indicator hC),
            lintegral_const_mul _ hV.coe_nnreal_ennreal, lintegral_indicator hC,
            MeasureTheory.setLIntegral_const]
  have hsub : (1 - (lam : ℝ≥0∞)) * ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (b : ℝ≥0∞) * π C := by
    rw [ENNReal.sub_mul (fun _ _ ↦ hfin), one_mul]
    exact tsub_le_iff_left.mpr h1
  have hpos : (1 - lam : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hlam).ne'
  have hcoe : (1 - (lam : ℝ≥0∞)) = ((1 - lam : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_sub, ENNReal.coe_one]
  rw [hcoe] at hsub
  have hinv_cancel : (((1 - lam : ℝ≥0) : ℝ≥0∞))⁻¹ * ((1 - lam : ℝ≥0) : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast hpos) ENNReal.coe_ne_top
  calc ∫⁻ x, (V x : ℝ≥0∞) ∂π
      = (((1 - lam : ℝ≥0) : ℝ≥0∞))⁻¹ * (((1 - lam : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞) ∂π) := by
        rw [← mul_assoc, hinv_cancel, one_mul]
    _ ≤ (((1 - lam : ℝ≥0) : ℝ≥0∞))⁻¹ * ((b : ℝ≥0∞) * π C) := by gcongr
    _ = ((b / (1 - lam) : ℝ≥0) : ℝ≥0∞) * π C := by
        rw [← mul_assoc, ENNReal.coe_div hpos, div_eq_mul_inv, mul_comm (b : ℝ≥0∞)]

/-- Any finite-moment invariant probability under `P V ≤ λ V + b 1_C` with `V ≥ 1` charges `C`
with mass at least `(1 - λ) / b`. -/
theorem foster_lyapunov_invariant_set_lower {K : Kernel S S}
    {V : S → ℝ≥0} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x) {C : Set S} (hC : MeasurableSet C)
    {lam b : ℝ≥0} (hlam : lam < 1) (hb : 0 < b)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      lam * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : K.Invariant π)
    (hfin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞) :
    (((1 - lam) / b : ℝ≥0) : ℝ≥0∞) ≤ π C := by
  have hm := foster_lyapunov_invariant_moment_le hV hC hlam hD hπ hfin
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ x, (V x : ℝ≥0∞) ∂π := by
    calc (1 : ℝ≥0∞) = ∫⁻ _x, (1 : ℝ≥0∞) ∂π := by simp
      _ ≤ ∫⁻ x, (V x : ℝ≥0∞) ∂π := lintegral_mono fun x ↦ by
          simpa using (ENNReal.coe_le_coe.mpr (hV1 x) : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (V x : ℝ≥0∞))
  have hle : (1 : ℝ≥0∞) ≤ ((b / (1 - lam) : ℝ≥0) : ℝ≥0∞) * π C := h1.trans hm
  have hpos : (1 - lam : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hlam).ne'
  have hinv : ((1 - lam) / b : ℝ≥0) * (b / (1 - lam) : ℝ≥0) = 1 := by
    field_simp [hpos, hb.ne']
  calc (((1 - lam) / b : ℝ≥0) : ℝ≥0∞)
      = (((1 - lam) / b : ℝ≥0) : ℝ≥0∞) * 1 := (mul_one _).symm
    _ ≤ (((1 - lam) / b : ℝ≥0) : ℝ≥0∞) * (((b / (1 - lam) : ℝ≥0) : ℝ≥0∞) * π C) := by gcongr
    _ = π C := by rw [← mul_assoc, ← ENNReal.coe_mul, hinv, ENNReal.coe_one, one_mul]

/-! ### Nummelin taboo kernel and renewal invariant measure -/

/-- The taboo sub-Markov kernel `T x = K x - α • ν` on `C` and `T x = K x` outside `C`,
constructed from a minorization `∀ x ∈ C, α • ν ≤ K x`. -/
noncomputable def minorizedTaboo (K : Kernel S S)
    {C : Set S} (hC : MeasurableSet C) {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ K x) : Kernel S S := by
  classical
  exact
    { toFun := fun x ↦ if x ∈ C then K x - (α : ℝ≥0∞) • ν else K x
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        have : IsFiniteMeasure ((α : ℝ≥0∞) • ν) :=
          ⟨by simp [Measure.smul_apply, measure_univ]⟩
        have hsub : Measurable (fun x ↦ (K x) A - (α : ℝ≥0∞) * ν A) :=
          (K.measurable_coe hA).sub measurable_const
        have hfun : (fun x ↦ (if x ∈ C then K x - (α : ℝ≥0∞) • ν else K x) A) =
            C.piecewise (fun x ↦ (K x) A - (α : ℝ≥0∞) * ν A) (fun x ↦ (K x) A) := by
          funext x
          by_cases hx : x ∈ C
          · simp only [Set.piecewise_eq_of_mem _ _ _ hx, ite_eq_left hx]
            have hEq := Measure.sub_apply hA (hmin x hx)
            simpa [Measure.smul_apply] using hEq
          · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, ite_eq_right hx]
        rw [hfun]
        exact hsub.piecewise hC (K.measurable_coe hA) }

lemma minorizedTaboo_apply_le (K : Kernel S S)
    {C : Set S} (hC : MeasurableSet C) {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ K x) (x : S) :
    minorizedTaboo K hC hmin x ≤ K x := by
  classical
  change (if x ∈ C then K x - (α : ℝ≥0∞) • ν else K x) ≤ K x
  split_ifs
  · exact Measure.sub_le
  · exact le_rfl

lemma minorizedTaboo_add_eq (K : Kernel S S)
    {C : Set S} (hC : MeasurableSet C) {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ K x) (x : S) :
    minorizedTaboo K hC hmin x + (C.indicator (fun _ ↦ (α : ℝ≥0∞)) x) • ν = K x := by
  classical
  have : IsFiniteMeasure ((α : ℝ≥0∞) • ν) :=
    ⟨by simp [Measure.smul_apply, measure_univ]⟩
  change (if x ∈ C then K x - (α : ℝ≥0∞) • ν else K x) +
      (C.indicator (fun _ ↦ (α : ℝ≥0∞)) x) • ν = K x
  by_cases hx : x ∈ C
  · simp only [ite_eq_left hx, Set.indicator_of_mem hx]
    exact Measure.sub_add_cancel_of_le (hmin x hx)
  · simp only [ite_eq_right hx, Set.indicator_of_notMem hx, zero_smul, add_zero]

lemma minorizedTaboo_comp_add_eq (K : Kernel S S)
    {C : Set S} (hC : MeasurableSet C) {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ K x) (ρ : Measure S) :
    (minorizedTaboo K hC hmin) ∘ₘ ρ + ((α : ℝ≥0∞) * ρ C) • ν = K ∘ₘ ρ := by
  ext A hA
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    show ((minorizedTaboo K hC hmin) ∘ₘ ρ) A = ∫⁻ x, minorizedTaboo K hC hmin x A ∂ρ from
      Measure.bind_apply hA (minorizedTaboo K hC hmin).aemeasurable,
    show (K ∘ₘ ρ) A = ∫⁻ x, K x A ∂ρ from Measure.bind_apply hA K.aemeasurable]
  have h1 : (α : ℝ≥0∞) * ρ C * ν A =
      ∫⁻ x, C.indicator (fun _ ↦ (α : ℝ≥0∞)) x * ν A ∂ρ := by
    rw [lintegral_mul_const _ (measurable_const.indicator hC), lintegral_indicator hC,
      MeasureTheory.setLIntegral_const]
  rw [h1, ← lintegral_add_left ((minorizedTaboo K hC hmin).measurable_coe hA)]
  refine lintegral_congr fun x ↦ ?_
  have hx := congrArg (fun m ↦ m A) (minorizedTaboo_add_eq K hC hmin x)
  simpa [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using hx

lemma minorizedTaboo_comp_univ_add (K : Kernel S S) [IsMarkovKernel K]
    {C : Set S} (hC : MeasurableSet C) {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ K x) (ρ : Measure S) :
    ((minorizedTaboo K hC hmin) ∘ₘ ρ) univ + (α : ℝ≥0∞) * ρ C = ρ univ := by
  have h := congrArg (fun m ↦ m univ) (minorizedTaboo_comp_add_eq K hC hmin ρ)
  simpa [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    show (K ∘ₘ ρ) univ = ∫⁻ x, K x univ ∂ρ from
      Measure.bind_apply MeasurableSet.univ K.aemeasurable] using h

/-- **Non-Feller Foster–Lyapunov invariant probability existence.** On an arbitrary measurable
space `S` (no topology, compactness, Feller continuity, standard-Borel assumption, or
aperiodicity), a geometric drift inequality `P V ≤ λ V + b 1_C` (`λ < 1`, `V ≥ 1`) together with
a minorization `K x ≥ α • ν` (`α > 0`, `ν` a probability measure) on a measurable set `C`
constructs an invariant probability measure `π` with an explicit finite `V`-moment bound
`∫⁻ V dπ ≤ (∫⁻ V dν + b / α) / (1 - λ)`. This differs from [meyntweedie2009], Theorem 15.0.1,
by constructing `π` directly from the Nummelin taboo potential series without `ψ`-irreducibility
or aperiodicity assumptions. -/
@[main_result, cite meyntweedie2009 "Theorem 15.0.1" (relation := adapted)]
theorem foster_lyapunov_nonfeller_invariant_probability {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {C : Set S} (hC : MeasurableSet C) {lam b α : ℝ≥0} (hlam : lam < 1) (hα : 0 < α)
    {ν : Measure S} [IsProbabilityMeasure ν] (hνV : ∫⁻ x, (V x : ℝ≥0∞) ∂ν ≠ ∞)
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ K x)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      lam * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤
        (∫⁻ x, (V x : ℝ≥0∞) ∂ν + (b / α : ℝ≥0)) / ((1 - lam : ℝ≥0) : ℝ≥0∞) := by
  let T := minorizedTaboo K hC hmin
  let ρ : ℕ → Measure S := fun n ↦ (fun m ↦ T ∘ₘ m)^[n] ν
  have hρ_succ (n : ℕ) : ρ (n + 1) = T ∘ₘ ρ n := iterate_succ_apply' _ n ν
  -- Exact telescoping of mass: ∑_{k<N} α * ρ_k(C) + ρ_N(univ) = 1.
  have hmass_tel (N : ℕ) : (∑ k ∈ range N, (α : ℝ≥0∞) * ρ k C) + ρ N univ = 1 := by
    induction N with
    | zero => simp [ρ, measure_univ]
    | succ N ih =>
      rw [sum_range_succ, add_assoc, add_comm ((α : ℝ≥0∞) * ρ N C), hρ_succ,
        minorizedTaboo_comp_univ_add K hC hmin (ρ N)]
      exact ih
  -- Partial sums of `α * ρ_k(C)` are bounded by `1`, so `∑' k, α * ρ_k(C) ≤ 1`.
  have hsum_C_le : (∑' k, ρ k C) ≤ ((1 / α : ℝ≥0) : ℝ≥0∞) := by
    have hα_sum : (∑' k, (α : ℝ≥0∞) * ρ k C) ≤ 1 := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      obtain ⟨N, hN⟩ := s.exists_nat_subset_range
      calc ∑ k ∈ s, (α : ℝ≥0∞) * ρ k C
          ≤ ∑ k ∈ range N, (α : ℝ≥0∞) * ρ k C := Finset.sum_le_sum_of_subset hN
        _ ≤ (∑ k ∈ range N, (α : ℝ≥0∞) * ρ k C) + ρ N univ := le_self_add
        _ = 1 := hmass_tel N
    rw [ENNReal.tsum_mul_left] at hα_sum
    calc ∑' k, ρ k C
        = (α : ℝ≥0∞)⁻¹ * ((α : ℝ≥0∞) * ∑' k, ρ k C) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hα.ne') ENNReal.coe_ne_top,
            one_mul]
      _ ≤ (α : ℝ≥0∞)⁻¹ * 1 := by gcongr
      _ = ((1 / α : ℝ≥0) : ℝ≥0∞) := by rw [mul_one, ENNReal.coe_div hα.ne', ENNReal.coe_one,
          one_div]
  -- One-step drift inequality integrated against `ρ n`.
  have hstep_V (n : ℕ) : ∫⁻ y, (V y : ℝ≥0∞) ∂ρ (n + 1) ≤
      (lam : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n + (b : ℝ≥0∞) * ρ n C := by
    rw [hρ_succ, Measure.lintegral_bind T.aemeasurable hV.coe_nnreal_ennreal.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, (V y : ℝ≥0∞) ∂T x ∂ρ n
        ≤ ∫⁻ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ∂ρ n :=
          lintegral_mono fun x ↦ lintegral_mono' (minorizedTaboo_apply_le K hC hmin x) le_rfl
      _ ≤ ∫⁻ x, (lam : ℝ≥0∞) * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x ∂ρ n :=
          lintegral_mono hD
      _ = (lam : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n + (b : ℝ≥0∞) * ρ n C := by
          rw [lintegral_add_right _ (measurable_const.indicator hC),
            lintegral_const_mul _ hV.coe_nnreal_ennreal, lintegral_indicator hC,
            MeasureTheory.setLIntegral_const]
  -- Finite-moment induction: every `ρ n` has finite `V`-moment.
  have hρ_fin (n : ℕ) : ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n ≠ ∞ := by
    induction n with
    | zero => exact hνV
    | succ n ih =>
      refine ne_top_of_le_ne_top ?_ (hstep_V n)
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ih, ?_⟩
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
      have hρ_le_1 : ρ n univ ≤ 1 := by
        have ht := hmass_tel n
        exact (le_add_self).trans ht.le
      exact ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ C)).trans hρ_le_1)
  -- Partial-sum bound on `∑_{n<N} ∫⁻ V dρ_n`.
  let B : ℝ≥0∞ := (∫⁻ x, (V x : ℝ≥0∞) ∂ν + (b / α : ℝ≥0)) / ((1 - lam : ℝ≥0) : ℝ≥0∞)
  have hpos_lam : (1 - lam : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hlam).ne'
  have hB_fin : B ≠ ∞ := by
    refine ENNReal.div_ne_top ?_ (by exact_mod_cast hpos_lam)
    exact ENNReal.add_ne_top.mpr ⟨hνV, ENNReal.coe_ne_top⟩
  have hsum_V_fin (N : ℕ) : ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n ≤ B := by
    have htel : ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n ≤
        ∫⁻ x, (V x : ℝ≥0∞) ∂ν +
          (lam : ℝ≥0∞) * (∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n) +
          (b : ℝ≥0∞) * (∑ n ∈ range N, ρ n C) := by
      calc ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n
          ≤ ∫⁻ x, (V x : ℝ≥0∞) ∂ν + ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ (n + 1) := by
            have heq := sum_range_succ' (fun n ↦ ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n) N
            have heq2 := sum_range_succ (fun n ↦ ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n) N
            calc ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n
                ≤ ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n + ∫⁻ x, (V x : ℝ≥0∞) ∂ρ N := le_self_add
              _ = ∑ n ∈ range (N + 1), ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n := heq2.symm
              _ = ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ (n + 1) + ∫⁻ x, (V x : ℝ≥0∞) ∂ρ 0 := heq
              _ = ∫⁻ x, (V x : ℝ≥0∞) ∂ν + ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ (n + 1) := by
                  rw [add_comm]; rfl
        _ ≤ ∫⁻ x, (V x : ℝ≥0∞) ∂ν +
              ∑ n ∈ range N, ((lam : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n + (b : ℝ≥0∞) * ρ n C) := by
            gcongr with n; exact hstep_V n
        _ = ∫⁻ x, (V x : ℝ≥0∞) ∂ν +
              (lam : ℝ≥0∞) * (∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n) +
              (b : ℝ≥0∞) * (∑ n ∈ range N, ρ n C) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_assoc]
    have hSC : (b : ℝ≥0∞) * ∑ n ∈ range N, ρ n C ≤ ((b / α : ℝ≥0) : ℝ≥0∞) := by
      calc (b : ℝ≥0∞) * ∑ n ∈ range N, ρ n C
          ≤ (b : ℝ≥0∞) * ∑' n, ρ n C := by gcongr; exact ENNReal.sum_le_tsum _
        _ ≤ (b : ℝ≥0∞) * ((1 / α : ℝ≥0) : ℝ≥0∞) := by gcongr
        _ = ((b / α : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.coe_mul, mul_one_div]
    have hfinS : ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun n _ ↦ hρ_fin n
    have hsub : ((1 - lam : ℝ≥0) : ℝ≥0∞) * ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n ≤
        ∫⁻ x, (V x : ℝ≥0∞) ∂ν + ((b / α : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.sub_mul (fun _ _ ↦ hfinS), one_mul]
      refine tsub_le_iff_left.mpr ?_
      calc ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n
          ≤ (lam : ℝ≥0∞) * ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n +
              (∫⁻ x, (V x : ℝ≥0∞) ∂ν + (b : ℝ≥0∞) * ∑ n ∈ range N, ρ n C) := by
            calc ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n
                ≤ ∫⁻ x, (V x : ℝ≥0∞) ∂ν +
                    (lam : ℝ≥0∞) * ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n +
                    (b : ℝ≥0∞) * ∑ n ∈ range N, ρ n C := htel
              _ = (lam : ℝ≥0∞) * ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n +
                    (∫⁻ x, (V x : ℝ≥0∞) ∂ν + (b : ℝ≥0∞) * ∑ n ∈ range N, ρ n C) := by ac_rfl
        _ ≤ (lam : ℝ≥0∞) * ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n +
              (∫⁻ x, (V x : ℝ≥0∞) ∂ν + ((b / α : ℝ≥0) : ℝ≥0∞)) := by gcongr
    calc ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n
        = (((1 - lam : ℝ≥0) : ℝ≥0∞))⁻¹ *
            (((1 - lam : ℝ≥0) : ℝ≥0∞) * ∑ n ∈ range N, ∫⁻ x, (V x : ℝ≥0∞) ∂ρ n) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hpos_lam) ENNReal.coe_ne_top,
            one_mul]
      _ ≤ (((1 - lam : ℝ≥0) : ℝ≥0∞))⁻¹ *
            (∫⁻ x, (V x : ℝ≥0∞) ∂ν + ((b / α : ℝ≥0) : ℝ≥0∞)) := by gcongr
      _ = B := by
          dsimp only [B]
          rw [ENNReal.div_eq_inv_mul]
  -- Define the renewal measure μ* = ∑' n, ρ n.
  let μ : Measure S := Measure.sum ρ
  have hμ_V : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≤ B := by
    rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    exact (Finset.sum_le_sum_of_subset hN).trans (hsum_V_fin N)
  have hμ_ge_one : (1 : ℝ≥0∞) ≤ μ univ := by
    calc (1 : ℝ≥0∞) = ρ 0 univ := by simp [ρ, measure_univ]
      _ ≤ μ univ := Measure.le_sum ρ 0 univ
  have hμ_le_V : μ univ ≤ ∫⁻ x, (V x : ℝ≥0∞) ∂μ := by
    calc μ univ = ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := by simp [MeasureTheory.lintegral_const]
      _ ≤ ∫⁻ x, (V x : ℝ≥0∞) ∂μ := lintegral_mono fun x ↦ by
          simpa using (ENNReal.coe_le_coe.mpr (hV1 x) : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (V x : ℝ≥0∞))
  have hμ_ne_zero : μ univ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ_ge_one).ne'
  have hμ_ne_top : μ univ ≠ ∞ := ne_top_of_le_ne_top hB_fin (hμ_le_V.trans hμ_V)
  -- Since ∑' n, ρ n univ = μ univ < ∞, we have ρ N univ → 0, hence ∑' n, α * ρ n C = 1.
  have hsum_αC_eq_one : (∑' k, (α : ℝ≥0∞) * ρ k C) = 1 := by
    have hρ_sum_fin : (∑' n, ρ n univ) ≠ ∞ := by
      simpa [μ, Measure.sum_apply _ MeasurableSet.univ] using hμ_ne_top
    have hρ_tendsto : Tendsto (fun N ↦ ρ N univ) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hρ_sum_fin
    have hpart_tendsto : Tendsto (fun N ↦ ∑ k ∈ range N, (α : ℝ≥0∞) * ρ k C)
        atTop (𝓝 (∑' k, (α : ℝ≥0∞) * ρ k C)) :=
      ENNReal.tendsto_nat_tsum _
    have h1 := hpart_tendsto.add hρ_tendsto
    simp_rw [hmass_tel, add_zero] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Exact invariance: K ∘ₘ μ = μ.
  have hμ_inv : K ∘ₘ μ = μ := by
    ext A hA
    rw [show (K ∘ₘ μ) A = ∫⁻ x, K x A ∂μ from Measure.bind_apply hA K.aemeasurable,
      lintegral_sum_measure, show μ A = ∑' n, ρ n A from Measure.sum_apply ρ hA]
    have hstep (n : ℕ) : ∫⁻ x, K x A ∂ρ n = ρ (n + 1) A + (α : ℝ≥0∞) * ρ n C * ν A := by
      have h := congrArg (fun m ↦ m A) (minorizedTaboo_comp_add_eq K hC hmin (ρ n))
      rw [hρ_succ]
      simpa [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        show (K ∘ₘ ρ n) A = ∫⁻ x, K x A ∂ρ n from Measure.bind_apply hA K.aemeasurable] using h.symm
    simp_rw [hstep, ENNReal.tsum_add, ENNReal.tsum_mul_right, hsum_αC_eq_one, one_mul]
    have hsplit : ∑' n, ρ n A = ρ 0 A + ∑' n, ρ (n + 1) A := by
      have h1 := ENNReal.tendsto_nat_tsum (fun n ↦ ρ n A)
      have h2 := ENNReal.tendsto_nat_tsum (fun n ↦ ρ (n + 1) A)
      have h3 : Tendsto (fun N ↦ ∑ n ∈ range (N + 1), ρ n A) atTop
          (𝓝 (ρ 0 A + ∑' n, ρ (n + 1) A)) := by
        simpa [sum_range_succ', add_comm] using h2.const_add (ρ 0 A)
      exact tendsto_nhds_unique (h1.comp (tendsto_add_atTop_nat 1)) h3
    rw [show ρ 0 = ν from rfl] at hsplit
    rw [hsplit, add_comm]
  -- Normalize μ to an invariant probability π = (μ univ)⁻¹ • μ.
  let π : Measure S := (μ univ)⁻¹ • μ
  have hπ_prob : IsProbabilityMeasure π := by
    constructor
    simp [π, Measure.smul_apply, ENNReal.inv_mul_cancel hμ_ne_zero hμ_ne_top]
  have hπ_inv : K.Invariant π := by
    change K ∘ₘ ((μ univ)⁻¹ • μ) = (μ univ)⁻¹ • μ
    rw [Measure.comp_smul, hμ_inv]
  have hπ_V : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ B := by
    rw [lintegral_smul_measure]
    have hinv_le : (μ univ)⁻¹ ≤ 1 := by
      simpa using ENNReal.inv_le_inv.mpr hμ_ge_one
    calc (μ univ)⁻¹ * ∫⁻ x, (V x : ℝ≥0∞) ∂μ
        ≤ 1 * B := mul_le_mul' hinv_le hμ_V
      _ = B := one_mul B
  exact ⟨π, hπ_prob, hπ_inv, hπ_V⟩

/-- **`m`-step small-set non-Feller Foster–Lyapunov existence.** Under `m`-step drift
`P^m V ≤ λ V + b 1_C` (`λ < 1`, `V ≥ 1`) and `m`-step minorization `∀ x ∈ C, α • ν ≤ K^m x`
(`α > 0`, `m ≥ 1`), averaging an invariant probability for `K^m` over one cycle constructs an
invariant probability for `K` with a finite `V`-moment (without Feller continuity, compactness,
or aperiodicity). This differs from [meyntweedie2009], Theorem 15.0.1, by working directly with an
explicit `m`-step minorization and cycle-averaged taboo-potential invariant law. -/
@[main_result, cite meyntweedie2009 "Theorem 15.0.1" (relation := adapted)]
theorem foster_lyapunov_nonfeller_mstep_invariant_probability {K : Kernel S S} [IsMarkovKernel K]
    {m : ℕ} (hm : 0 < m)
    {V : S → ℝ≥0} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {C : Set S} (hC : MeasurableSet C) {lam b α : ℝ≥0} (hlam : lam < 1) (hα : 0 < α)
    {ν : Measure S} [IsProbabilityMeasure ν] (hνV : ∫⁻ x, (V x : ℝ≥0∞) ∂ν ≠ ∞)
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ (K ^ m) x)
    (hD_one : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ (1 : ℝ≥0) * (V x : ℝ≥0∞) + b)
    (hD_m : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ m) x ≤
      lam * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := by
  obtain ⟨π₀, hπ₀_prob, hπ₀_inv, hπ₀_V⟩ :=
    foster_lyapunov_nonfeller_invariant_probability hV hV1 hC hlam hα hνV hmin hD_m
  let _ := hπ₀_prob
  have hπ₀_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂π₀ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top
      (ENNReal.add_ne_top.mpr ⟨hνV, ENNReal.coe_ne_top⟩)
      (by exact_mod_cast (tsub_pos_of_lt hlam).ne')) hπ₀_V
  let π : Measure S := ((m : ℝ≥0∞)⁻¹) • ∑ j ∈ range m, (K ^ j) ∘ₘ π₀
  have hπ_prob : IsProbabilityMeasure π := by
    constructor
    have hm_ne : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [π, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    have h1 (j : ℕ) : ((K ^ j) ∘ₘ π₀) univ = 1 := by
      rw [show ((K ^ j) ∘ₘ π₀) univ = ∫⁻ x, (K ^ j) x univ ∂π₀ from
        Measure.bind_apply MeasurableSet.univ (K ^ j).aemeasurable]
      simp [measure_univ]
    have hsum1 : (∑ j ∈ range m, ((K ^ j) ∘ₘ π₀) univ) = (m : ℝ≥0∞) := by
      simp_rw [h1]; simp [card_range, nsmul_eq_mul]
    rw [hsum1]
    exact ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m)
  have hπ_inv : K.Invariant π := by
    change K ∘ₘ (((m : ℝ≥0∞)⁻¹) • ∑ j ∈ range m, (K ^ j) ∘ₘ π₀) =
      ((m : ℝ≥0∞)⁻¹) • ∑ j ∈ range m, (K ^ j) ∘ₘ π₀
    rw [Measure.comp_smul]
    have hcomp_sum (s : Finset ℕ) (f : ℕ → Measure S) :
        K ∘ₘ (∑ j ∈ s, f j) = ∑ j ∈ s, K ∘ₘ f j := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Measure.comp_add, ih]
    rw [hcomp_sum]
    congr 1
    let g : ℕ → Measure S := fun j ↦ (K ^ j : Kernel S S) ∘ₘ π₀
    have hterm (j : ℕ) : K ∘ₘ g j = g (j + 1) := by
      dsimp only [g]
      rw [Measure.comp_assoc, ← mul_eq_comp, ← pow_succ']
    change ∑ j ∈ range m, K ∘ₘ g j = ∑ j ∈ range m, g j
    simp_rw [hterm]
    have hshift := sum_range_succ g m
    have hshift' := sum_range_succ' g m
    have hm_eq : g m = g 0 := by
      dsimp only [g]; rw [pow_zero]
      exact hπ₀_inv.trans Measure.id_comp.symm
    rw [hm_eq] at hshift
    have heq_cancel : ∑ j ∈ range m, g (j + 1) + g 0 = ∑ j ∈ range m, g j + g 0 := by
      rw [← hshift', hshift]
    exact Measure.ext fun A hA ↦ by
      have h1 := congrArg (fun μ : Measure S ↦ μ A) heq_cancel
      have hfin0 : g 0 A ≠ ∞ := by
        dsimp only [g]; rw [pow_zero]
        rw [show (1 : Kernel S S) ∘ₘ π₀ = π₀ from Measure.id_comp]
        exact measure_ne_top π₀ A
      simp only [Measure.add_apply] at h1
      exact (ENNReal.add_left_inj hfin0).mp h1
  have hπ_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := by
    rw [lintegral_smul_measure, lintegral_finsetSum_measure]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hm.ne')) ?_
    refine ENNReal.sum_ne_top.mpr fun j _ ↦ ?_
    have hj := pow_lintegral_drift hV hD_one j
    rw [Measure.lintegral_bind (Kernel.aemeasurable (K ^ j)) hV.coe_nnreal_ennreal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hj)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
      MeasureTheory.lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hπ₀_fin, ENNReal.coe_ne_top⟩
  exact ⟨π, hπ_prob, hπ_inv, hπ_fin⟩

/-- **Global drift + sublevel minorization (non-Feller).** Under `∫⁻ V d(K x) ≤ γ V x + K_d`
(`γ < 1`, `V ≥ 1`) and minorization `α • ν ≤ K x` on the sublevel set `{x | V x ≤ R}` with
`K_d < (1 - γ) * R`, there exists an invariant probability with finite `V`-moment. -/
@[folklore]
theorem foster_lyapunov_sublevel_invariant_probability {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {γ K_d R α : ℝ≥0} (hγ : γ < 1) (hα : 0 < α) (hR : K_d < (1 - γ) * R)
    {ν : Measure S} [IsProbabilityMeasure ν] (hνV : ∫⁻ x, (V x : ℝ≥0∞) ∂ν ≠ ∞)
    (hmin : ∀ x, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ ((K_d / (1 - γ) : ℝ≥0) : ℝ≥0∞) := by
  have hR_pos : 0 < R := by
    by_contra h
    push Not at h
    have hR0 : R = 0 := nonpos_iff_eq_zero.mp h
    simp [hR0] at hR
  let lam : ℝ≥0 := γ + K_d / R
  have hlam : lam < 1 := by
    have hdiv : K_d / R < 1 - γ := (div_lt_iff₀ hR_pos).mpr hR
    calc γ + K_d / R < γ + (1 - γ) := by gcongr
      _ = 1 := add_tsub_cancel_of_le hγ.le
  let C : Set S := {x | V x ≤ R}
  have hC : MeasurableSet C := measurableSet_le hV measurable_const
  have hDC (x : S) : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      lam * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (K_d : ℝ≥0∞)) x := by
    by_cases hx : x ∈ C
    · simp only [Set.indicator_of_mem hx]
      refine (hD x).trans ?_
      have hgl : γ ≤ lam := le_self_add
      gcongr
    · simp only [Set.indicator_of_notMem hx, add_zero]
      have hgt : R < V x := lt_of_not_ge hx
      have hKd : K_d ≤ (K_d / R) * V x := by
        calc K_d = (K_d / R) * R := (div_mul_cancel₀ K_d hR_pos.ne').symm
          _ ≤ (K_d / R) * V x := by gcongr
      calc ∫⁻ y, (V y : ℝ≥0∞) ∂K x
          ≤ (γ : ℝ≥0∞) * (V x : ℝ≥0∞) + K_d := hD x
        _ ≤ (γ : ℝ≥0∞) * (V x : ℝ≥0∞) + ((K_d / R : ℝ≥0) : ℝ≥0∞) * (V x : ℝ≥0∞) := by
            gcongr; exact_mod_cast hKd
        _ = (lam : ℝ≥0∞) * (V x : ℝ≥0∞) := by
            simp only [lam, ENNReal.coe_add, add_mul]
  obtain ⟨π, hπ_prob, hπ_inv, hπ_V⟩ :=
    foster_lyapunov_nonfeller_invariant_probability hV hV1 hC hlam hα hνV hmin hDC
  let _ := hπ_prob
  have hπ_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top
      (ENNReal.add_ne_top.mpr ⟨hνV, ENNReal.coe_ne_top⟩)
      (by exact_mod_cast (tsub_pos_of_lt hlam).ne')) hπ_V
  have hbest := foster_lyapunov_invariant_moment_le hV MeasurableSet.univ hγ
    (fun x ↦ by simpa using hD x) hπ_inv hπ_fin
  simpa [measure_univ] using ⟨π, hπ_prob, hπ_inv, by simpa [measure_univ] using hbest⟩

end ProbabilityTheory.Kernel
