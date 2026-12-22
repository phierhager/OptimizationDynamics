/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.Multidim.ItoIntegral
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Foundations.Probability.Ito.SDE.VolterraPicard
import OptimizationDynamics.Probability.Multidim.ItoFormulaLift

/-! # Multidimensional Nonautonomous Lipschitz SDEs (`4.21`)

This module establishes existence, pathwise uniqueness, continuous `L²` dependence on general
`ℱ₀`-measurable `L²` initial states, and global `[0, ∞)` continuation for multidimensional
nonautonomous stochastic differential equations

`dX_t = b(t, ω, X_t) dt + ∑_{j=1}^m σ_j(t, ω, X_t) dW^j_t,  X_0 = X₀`

on an arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` equipped with an `m`-dimensional
orthogonal filtered Brownian system `W`.

## Main definitions

* `NonautonomousMultiSDEData`: predictable time- and state-dependent drift `b(t, ω, x) ∈ ℝ^d` and
  diffusion columns `σ(t, ω, x, j) ∈ ℝ^d` with global spatial Lipschitz constants and local `L²`
  integrability at `0`.
* `NonautonomousMultiSDEData.ofDeterministic`: convenience constructor for continuous deterministic
  time-dependent Lipschitz coefficients `(t, x) ↦ (b(t, x), σ(t, x))`.
* `IsMultiSDESolution`, `IsGlobalMultiSDESolution`: finite-horizon and global strong solutions.

## Main results

* `existsUnique_multi_nonautonomous_sde`: existence and pathwise uniqueness up to
  indistinguishability on every finite horizon `[0, T]`, starting from any `X₀ ∈ L²(ℱ₀)`.
* `multiBandEnergy`, `multiPicardMap`: multidimensional `L²` band energy and Volterra-Picard map.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section NonautonomousSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Predictable nonautonomous Lipschitz SDE coefficient data
`dX_t = drift t ω X_t dt + ∑ j, diff t ω X_t j dW^j_t`. -/
structure NonautonomousMultiSDEData (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (d m : ℕ) where
  /-- Time- and state-dependent predictable drift field `(t, ω, x) ↦ b(t, ω, x) ∈ ℝ^d`. -/
  drift : ℝ≥0 → Ω → MultiState d → MultiState d
  /-- Time- and state-dependent predictable diffusion columns `(t, ω, x, j) ↦ σ_j(t, ω, x)`. -/
  diff : ℝ≥0 → Ω → MultiState d → Fin m → MultiState d
  /-- Uniform spatial Lipschitz constant for `drift`. -/
  driftLip : ℝ≥0
  /-- Uniform spatial Lipschitz constant for each column `diff · · · j`. -/
  diffLip : ℝ≥0
  /-- Uniform spatial Lipschitz bound for `drift`. -/
  drift_lipschitz : ∀ t ω, LipschitzWith driftLip (drift t ω)
  /-- Uniform spatial Lipschitz bound for each diffusion column. -/
  diff_lipschitz : ∀ t ω j, LipschitzWith diffLip (fun x ↦ diff t ω x j)
  /-- Predictability under composition with any strongly predictable process. -/
  drift_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X →
    StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ drift z.1 z.2 (X z.1 z.2))
  /-- Predictability of each diffusion column under composition with a predictable process. -/
  diff_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X → ∀ j : Fin m,
    StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ diff z.1 z.2 (X z.1 z.2) j)
  /-- Local `L²` integrability of `t ↦ drift t ω 0` on `[0, T]`. -/
  drift_zero_memLp : ∀ T : ℝ≥0,
    MemLp (fun z : ℝ≥0 × Ω ↦ drift z.1 z.2 0) 2 (trimMeasureT (μ := μ) T ℱ)
  /-- Local `L²` integrability of `t ↦ diff t ω 0 j` on `[0, T]`. -/
  diff_zero_memLp : ∀ T : ℝ≥0, ∀ j : Fin m,
    MemLp (fun z : ℝ≥0 × Ω ↦ diff z.1 z.2 0 j) 2 (trimMeasureT (μ := μ) T ℱ)

private lemma ae_trim_of_measurableSet {α : Type*} {m0 m : MeasurableSpace α}
    (hm : m0 ≤ m) {ν : Measure α} {S : Set α} (hS : MeasurableSet[m0] S)
    (h_ae : ∀ᵐ x ∂ν, x ∈ S) : ∀ᵐ x ∂(ν.trim hm), x ∈ S := by
  have hc : {a | a ∉ S} = Sᶜ := rfl
  rw [ae_iff, hc, trim_measurableSet_eq hm hS.compl]
  exact ae_iff.mp h_ae

private lemma ae_prod_Ioc_timeMeasureT (T : ℝ≥0) :
    ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ), z.1 ∈ Set.Ioc (0 : ℝ≥0) T := by
  rw [ae_iff]
  have hsub : {z : ℝ≥0 × Ω | z.1 ∉ Set.Ioc (0 : ℝ≥0) T} =
      (Set.Ioc (0 : ℝ≥0) T)ᶜ ×ˢ (Set.univ : Set Ω) := by
    ext ⟨s, ω⟩; simp
  rw [hsub, Measure.prod_prod, timeMeasureT, Measure.restrict_apply measurableSet_Ioc.compl,
    Set.compl_inter_self, measure_empty, zero_mul]

lemma continuous_fst_stronglyPredictable (ℱ : Filtration ℝ≥0 mΩ) :
    StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (fun _t ↦ stronglyMeasurable_const)
    (fun _ω _t ↦ NNReal.continuous_coe.continuousAt.continuousWithinAt)

/-- Construct `NonautonomousMultiSDEData` from deterministic continuous time-dependent spatial
Lipschitz fields `b : ℝ → MultiState d → MultiState d` and
`σ : ℝ → MultiState d → Fin m → MultiState d`. -/
def NonautonomousMultiSDEData.ofDeterministic
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (hb_cont : Continuous (fun p : ℝ × MultiState d ↦ b p.1 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : ℝ × MultiState d ↦ σ p.1 p.2 j))
    {Lb Lσ : ℝ≥0} (hb_lip : ∀ t, LipschitzWith Lb (b t))
    (hσ_lip : ∀ t j, LipschitzWith Lσ (fun x ↦ σ t x j)) :
    NonautonomousMultiSDEData ℱ μ d m where
  drift t _ x := b (t : ℝ) x
  diff t _ x j := σ (t : ℝ) x j
  driftLip := Lb
  diffLip := Lσ
  drift_lipschitz t _ := hb_lip (t : ℝ)
  diff_lipschitz t _ j := hσ_lip (t : ℝ) j
  drift_predictable hX :=
    hb_cont.comp_stronglyMeasurable ((continuous_fst_stronglyPredictable ℱ).prodMk hX)
  diff_predictable hX j :=
    (hσ_cont j).comp_stronglyMeasurable ((continuous_fst_stronglyPredictable ℱ).prodMk hX)
  drift_zero_memLp T := by
    have hcont : ContinuousOn (fun t : ℝ≥0 ↦ b (t : ℝ) 0) (Set.Icc 0 T) :=
      (hb_cont.comp (NNReal.continuous_coe.prodMk continuous_const)).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ b (z.1 : ℝ) 0) :=
      hb_cont.comp_stronglyMeasurable
        ((continuous_fst_stronglyPredictable ℱ).prodMk stronglyMeasurable_const)
    have hle : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ‖b (z.1 : ℝ) 0‖ ≤ C := by
      have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Set.Icc (0 : ℝ≥0) T} := by
        have h_eq : {z : ℝ≥0 × Ω | z.1 ∈ Set.Icc (0 : ℝ≥0) T} =
            (({⊥} : Set ℝ≥0) ×ˢ Set.univ) ∪ (Set.Ioc 0 T ×ˢ Set.univ) := by
          ext ⟨s, ω⟩
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union, Set.mem_prod,
            Set.mem_singleton_iff, NNReal.bot_eq_zero, Set.mem_univ, and_true, Set.mem_Ioc]
          constructor
          · intro hs
            rcases eq_or_lt_of_le hs.1 with h0 | h0
            · exact Or.inl h0.symm
            · exact Or.inr ⟨h0, hs.2⟩
          · rintro (rfl | ⟨h0, hs⟩)
            · exact ⟨zero_le (a := (0 : ℝ≥0)), zero_le (a := T)⟩
            · exact ⟨h0.le, hs⟩
        rw [h_eq]
        exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
          (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
      refine (ae_trim_of_measurableSet ℱ.predictable_le_prod hm ?_).mono fun z hz ↦ hC z.1 hz
      filter_upwards [ae_prod_Ioc_timeMeasureT (μ := μ) T] with z hz
      exact ⟨zero_le (a := z.1), hz.2⟩
    exact MemLp.of_bound hsm.aestronglyMeasurable C hle
  diff_zero_memLp T j := by
    have hcont : ContinuousOn (fun t : ℝ≥0 ↦ σ (t : ℝ) 0 j) (Set.Icc 0 T) :=
      ((hσ_cont j).comp (NNReal.continuous_coe.prodMk continuous_const)).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ σ (z.1 : ℝ) 0 j) :=
      (hσ_cont j).comp_stronglyMeasurable
        ((continuous_fst_stronglyPredictable ℱ).prodMk stronglyMeasurable_const)
    have hle : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ‖σ (z.1 : ℝ) 0 j‖ ≤ C := by
      have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Set.Icc (0 : ℝ≥0) T} := by
        have h_eq : {z : ℝ≥0 × Ω | z.1 ∈ Set.Icc (0 : ℝ≥0) T} =
            (({⊥} : Set ℝ≥0) ×ˢ Set.univ) ∪ (Set.Ioc 0 T ×ˢ Set.univ) := by
          ext ⟨s, ω⟩
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union, Set.mem_prod,
            Set.mem_singleton_iff, NNReal.bot_eq_zero, Set.mem_univ, and_true, Set.mem_Ioc]
          constructor
          · intro hs
            rcases eq_or_lt_of_le hs.1 with h0 | h0
            · exact Or.inl h0.symm
            · exact Or.inr ⟨h0, hs.2⟩
          · rintro (rfl | ⟨h0, hs⟩)
            · exact ⟨zero_le (a := (0 : ℝ≥0)), zero_le (a := T)⟩
            · exact ⟨h0.le, hs⟩
        rw [h_eq]
        exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
          (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
      refine (ae_trim_of_measurableSet ℱ.predictable_le_prod hm ?_).mono fun z hz ↦ hC z.1 hz
      filter_upwards [ae_prod_Ioc_timeMeasureT (μ := μ) T] with z hz
      exact ⟨zero_le (a := z.1), hz.2⟩
    exact MemLp.of_bound hsm.aestronglyMeasurable C hle

/-- Predictable `L²` space of `MultiState d`-valued processes on `(0, T] × Ω`. -/
abbrev PredictableMultiL2 (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (d : ℕ) :=
  Lp (MultiState d) 2 (trimMeasureT (μ := μ) T ℱ)

/-! ### Gronwall and band-energy primitives -/

/-- Integral Grönwall inequality on `[0, T]` for bounded measurable non-negative functions. -/
theorem multi_integral_gronwall_le {T A K M : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume)
    (hφ_bdd : ∀ t ∈ Set.Icc 0 T, φ t ≤ M)
    (hφ_ineq : ∀ t ∈ Set.Icc 0 T, φ t ≤ A + K * ∫ s in Set.Ioc 0 t, φ s) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ A * Real.exp (K * t) := by
  have hiter : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      φ t ≤ A * (∑ k ∈ Finset.range n, (K * t) ^ k / (Nat.factorial k : ℝ)) +
        M * (K * t) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact hφ_bdd t ht
    | succ n ih =>
      intro t ht
      have hIoc_sub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
      have hφ_t_int : IntegrableOn φ (Set.Ioc 0 t) volume := hφ_int.mono_set hIoc_sub
      let rhs : ℝ → ℝ := fun s ↦
        A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ)) +
          M * (K * s) ^ n / (Nat.factorial n : ℝ)
      have hrhs_int : IntegrableOn rhs (Set.Ioc 0 t) volume :=
        ((Continuous.integrableOn_Icc (by fun_prop : Continuous rhs)).mono_set
          Set.Ioc_subset_Icc_self)
      have hle_int : (∫ s in Set.Ioc 0 t, φ s) ≤ ∫ s in Set.Ioc 0 t, rhs s := by
        refine setIntegral_mono_on hφ_t_int hrhs_int measurableSet_Ioc ?_
        intro s hs
        exact ih s ⟨hs.1.le, hs.2.trans ht.2⟩
      have hpow_int : ∀ k : ℕ, (∫ s in Set.Ioc 0 t, s ^ k) = t ^ (k + 1) / (k + 1 : ℝ) := by
        intro k
        rw [← intervalIntegral.integral_of_le ht.1]
        simp [integral_pow]
      have hcalc : (∫ s in Set.Ioc 0 t, rhs s) =
          A * (∑ k ∈ Finset.range n, (K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) /
            (Nat.factorial k : ℝ)) +
            M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ) := by
        have hsum_eq :
            (fun s ↦ A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ))) =
            fun s ↦ ∑ k ∈ Finset.range n, A * (K ^ k / (Nat.factorial k : ℝ) * s ^ k) := by
          ext s
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow]; ring
        have h1_int : IntegrableOn
            (fun s ↦ A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ)))
            (Set.Ioc 0 t) volume :=
          (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
        have h2_int : IntegrableOn (fun s ↦ M * (K * s) ^ n / (Nat.factorial n : ℝ))
            (Set.Ioc 0 t) volume :=
          (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
        rw [integral_add h1_int h2_int]
        have hfirst : (∫ s in Set.Ioc 0 t,
            A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ))) =
            A * (∑ k ∈ Finset.range n,
              (K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) / (Nat.factorial k : ℝ)) := by
          rw [hsum_eq, integral_finsetSum _ fun k _ ↦
            (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, integral_const_mul, hpow_int k]; ring
        have hsecond : (∫ s in Set.Ioc 0 t, M * (K * s) ^ n / (Nat.factorial n : ℝ)) =
            M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ) := by
          have heq2 : (fun s ↦ M * (K * s) ^ n / (Nat.factorial n : ℝ)) =
              fun s ↦ (M * K ^ n / (Nat.factorial n : ℝ)) * s ^ n := by
            ext s; rw [mul_pow]; ring
          rw [heq2, integral_const_mul, hpow_int n]; ring
        rw [hfirst, hsecond]
      have hmain := (hφ_ineq t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_int hK))
      rw [hcalc] at hmain
      have hfin : A + K * (A * (∑ k ∈ Finset.range n,
          (K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) / (Nat.factorial k : ℝ)) +
          M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ)) =
          A * (∑ k ∈ Finset.range (n + 1), (K * t) ^ k / (Nat.factorial k : ℝ)) +
            M * (K * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.mul_sum,
          mul_add, mul_one]
        have htail : K * (M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ)) =
            M * (K * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast; field_simp; ring
        have hsum_step : ∑ k ∈ Finset.range n,
            K * (A * ((K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) / (Nat.factorial k : ℝ))) =
            ∑ k ∈ Finset.range n, A * ((K * t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast; field_simp; ring
        rw [hsum_step, htail]; ring
      exact hmain.trans_eq hfin
  intro t ht
  have hsum_exp : ∀ n, ∑ k ∈ Finset.range n, (K * t) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp (K * t) :=
    fun n ↦ Real.sum_le_exp_of_nonneg (mul_nonneg hK ht.1) n
  have hbound_n : ∀ n, φ t ≤ A * Real.exp (K * t) +
      M * (K * t) ^ n / (Nat.factorial n : ℝ) := fun n ↦
    (hiter n t ht).trans (add_le_add (mul_le_mul_of_nonneg_left (hsum_exp n) hA) le_rfl)
  have hrem_tendsto : Tendsto (fun n : ℕ ↦ M * (K * t) ^ n / (Nat.factorial n : ℝ))
      atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero
    simpa [mul_div_assoc, mul_zero] using h0.const_mul M
  have hlim_le : Tendsto (fun n : ℕ ↦ A * Real.exp (K * t) +
      M * (K * t) ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 (A * Real.exp (K * t))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem_tendsto
  exact ge_of_tendsto hlim_le (Eventually.of_forall hbound_n)

/-- `L²` band energy on `(0, s] × Ω` for predictable multidimensional `L²` processes. -/
def multiBandEnergy (T s : ℝ≥0) (Z : PredictableMultiL2 μ ℱ T d) : ℝ :=
  ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
    ‖Z z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)

omit [IsProbabilityMeasure μ] in
lemma multiBandEnergy_nonneg (T s : ℝ≥0) (Z : PredictableMultiL2 μ ℱ T d) :
    0 ≤ multiBandEnergy T s Z :=
  setIntegral_nonneg (measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ)
    fun _ _ ↦ sq_nonneg _

omit [IsProbabilityMeasure μ] in
private lemma norm_sq_eq_integral_norm_sq (T : ℝ≥0) (Z : PredictableMultiL2 μ ℱ T d) :
    ‖Z‖ ^ 2 = ∫ z, ‖Z z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
  let N : PredictableL2 μ ℱ T := (Lp.memLp Z).norm.toLp (fun z ↦ ‖Z z‖)
  have hN_norm : ‖Z‖ = ‖N‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable Z)]
    exact (eLpNorm_congr_ae (Lp.memLp Z).norm.coeFn_toLp).symm
  rw [hN_norm, MathFin.lp_two_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.memLp Z).norm.coeFn_toLp] with z hz
  change (N z) ^ 2 = ‖Z z‖ ^ 2
  rw [hz]

omit [IsProbabilityMeasure μ] in
lemma multiBandEnergy_le_norm_sq (T s : ℝ≥0) (Z : PredictableMultiL2 μ ℱ T d) :
    multiBandEnergy T s Z ≤ ‖Z‖ ^ 2 := by
  have hint : Integrable (fun z ↦ ‖Z z‖ ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
    (Lp.memLp Z).norm.integrable_sq
  calc multiBandEnergy T s Z
      ≤ ∫ z, ‖Z z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
    _ = ‖Z‖ ^ 2 := (norm_sq_eq_integral_norm_sq T Z).symm

lemma norm_sq_eq_multiBandEnergy (T : ℝ≥0) (Z : PredictableMultiL2 μ ℱ T d) :
    ‖Z‖ ^ 2 = multiBandEnergy T T Z := by
  have h_ae : (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ ‖Z z‖ ^ 2)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ‖Z z‖ ^ 2 := by
    have hm : MeasurableSet[ℱ.predictable] (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
    have hmem_trim : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
        z ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) :=
      ae_trim_of_measurableSet ℱ.predictable_le_prod hm
        ((ae_prod_Ioc_timeMeasureT (μ := μ) T).mono fun z hz ↦ ⟨hz, Set.mem_univ _⟩)
    exact hmem_trim.mono fun z hz ↦ Set.indicator_of_mem hz _
  rw [norm_sq_eq_integral_norm_sq T Z, multiBandEnergy,
    ← integral_indicator (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)]
  exact (integral_congr_ae h_ae).symm

lemma norm_sq_le_multiBandEnergy (T : ℝ≥0) (Z : PredictableMultiL2 μ ℱ T d) :
    ‖Z‖ ^ 2 ≤ multiBandEnergy T T Z :=
  (norm_sq_eq_multiBandEnergy T Z).le

omit [IsProbabilityMeasure μ] in
lemma multiBandEnergy_mono (T : ℝ≥0) {u v : ℝ≥0} (huv : u ≤ v)
    (Z : PredictableMultiL2 μ ℱ T d) :
    multiBandEnergy T u Z ≤ multiBandEnergy T v Z :=
  setIntegral_mono_set (Lp.memLp Z).norm.integrable_sq.integrableOn
    (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hz ↦ Set.prod_mono (Set.Ioc_subset_Ioc_right huv) le_rfl hz)

omit [IsProbabilityMeasure μ] in
lemma integrable_multiBandEnergy (T s : ℝ≥0) (Z : PredictableMultiL2 μ ℱ T d) :
    IntegrableOn (fun u ↦ multiBandEnergy T u Z) (Set.Ioc 0 s) timeMeasure := by
  have hm : Monotone (fun u ↦ multiBandEnergy T u Z) := fun _ _ h ↦ multiBandEnergy_mono T h Z
  have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ ‖Z‖ ^ 2) (Set.Ioc 0 s) timeMeasure := by
    rw [IntegrableOn, integrable_const_iff]
    exact Or.inr ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine hconst.mono' hm.measurable.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (multiBandEnergy_nonneg T u Z)]
  exact multiBandEnergy_le_norm_sq T u Z

lemma multiBandEnergy_eq_slices (T : ℝ≥0) {s : ℝ≥0} (hsT : s ≤ T)
    (Z : PredictableMultiL2 μ ℱ T d) {Y : ℝ≥0 → Ω → MultiState d}
    (hZY : ⇑Z =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry Y) :
    multiBandEnergy T s Z =
      ∫ u in Set.Ioc (0 : ℝ≥0) s, ∫ ω, ‖Y u ω‖ ^ 2 ∂μ ∂timeMeasure := by
  have hm_set : MeasurableSet[ℱ.predictable] (Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ
  have hZ_sm : StronglyMeasurable[ℱ.predictable] (fun z ↦ ‖Z z‖ ^ 2) :=
    (Lp.stronglyMeasurable Z).norm.pow 2
  have h_ind_sm : StronglyMeasurable[ℱ.predictable]
      ((Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ ‖Z z‖ ^ 2)) :=
    hZ_sm.indicator hm_set
  have h1 : multiBandEnergy T s Z =
      ∫ z, (Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ ‖Z z‖ ^ 2) z
        ∂((timeMeasureT T).prod μ) := by
    rw [multiBandEnergy, ← integral_indicator hm_set]
    exact (integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod h_ind_sm).symm
  have hZY_prod := ae_eq_of_ae_eq_trim hZY
  have h2 : ∫ z, (Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ ‖Z z‖ ^ 2) z
        ∂((timeMeasureT T).prod μ) =
      ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), ‖Y z.1 z.2‖ ^ 2
        ∂((timeMeasureT T).prod μ) := by
    rw [integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    filter_upwards [hZY_prod] with z hz _
    dsimp only [Function.uncurry] at hz
    simp only [hz]
  have hint_Y : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ ^ 2)
      ((timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s)).prod μ) := by
    have hZ_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Z z‖ ^ 2) ((timeMeasureT T).prod μ) :=
      (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp Z)).norm.integrable_sq
    have hY_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
      hZ_prod.congr
        (hZY_prod.mono fun z hz ↦ by dsimp only [Function.uncurry] at hz; simp only [hz])
    exact hY_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl)
  have hprod_res : ((timeMeasureT T).prod μ).restrict (Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)) =
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s)).prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, timeMeasureT,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hsT)]
  rw [h1, h2, hprod_res]
  exact integral_prod (fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ ^ 2) hint_Y

/-! ### Nonautonomous coefficient compositions and Picard map -/

omit [IsProbabilityMeasure μ] in
lemma NonautonomousMultiSDEData.compDrift_memLp
    (S : NonautonomousMultiSDEData ℱ μ d m) (T : ℝ≥0)
    (Z : PredictableMultiL2 μ ℱ T d) (a : Fin d) :
    MemLp (fun z : ℝ≥0 × Ω ↦ S.drift z.1 z.2 (Z z) a) 2 (trimMeasureT (μ := μ) T ℱ) := by
  have hZ_pred : IsStronglyPredictable ℱ (fun t ω ↦ Z (t, ω)) := Lp.stronglyMeasurable Z
  have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ S.drift z.1 z.2 (Z z) a) :=
    (EuclideanSpace.proj a).continuous.comp_stronglyMeasurable (S.drift_predictable hZ_pred)
  have h_dom : MemLp (fun z : ℝ≥0 × Ω ↦ ‖S.drift z.1 z.2 0‖ + (S.driftLip : ℝ) * ‖Z z‖) 2
      (trimMeasureT (μ := μ) T ℱ) :=
    (S.drift_zero_memLp T).norm.add ((Lp.memLp Z).norm.const_mul (S.driftLip : ℝ))
  refine h_dom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |S.drift z.1 z.2 (Z z) a| ≤ ‖S.drift z.1 z.2 (Z z)‖ :=
    PiLp.norm_apply_le (S.drift z.1 z.2 (Z z)) a
  have h2 : ‖S.drift z.1 z.2 (Z z)‖ ≤ ‖S.drift z.1 z.2 0‖ + (S.driftLip : ℝ) * ‖Z z‖ := by
    have hlip := (S.drift_lipschitz z.1 z.2).dist_le_mul (Z z) 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
    calc ‖S.drift z.1 z.2 (Z z)‖
        = ‖S.drift z.1 z.2 0 + (S.drift z.1 z.2 (Z z) - S.drift z.1 z.2 0)‖ := by abel_nf
      _ ≤ ‖S.drift z.1 z.2 0‖ + ‖S.drift z.1 z.2 (Z z) - S.drift z.1 z.2 0‖ := norm_add_le _ _
      _ ≤ ‖S.drift z.1 z.2 0‖ + (S.driftLip : ℝ) * ‖Z z‖ := add_le_add le_rfl hlip
  exact h1.trans h2

/-- Predictable `L²` drift coefficient process `a ↦ (S.drift(·, Z))_a`. -/
def NonautonomousMultiSDEData.compDrift
    (S : NonautonomousMultiSDEData ℱ μ d m) (T : ℝ≥0)
    (Z : PredictableMultiL2 μ ℱ T d) (a : Fin d) : PredictableL2 μ ℱ T :=
  (S.compDrift_memLp T Z a).toLp (fun z ↦ S.drift z.1 z.2 (Z z) a)

omit [IsProbabilityMeasure μ] in
lemma NonautonomousMultiSDEData.compDiff_memLp
    (S : NonautonomousMultiSDEData ℱ μ d m) (T : ℝ≥0)
    (Z : PredictableMultiL2 μ ℱ T d) (a : Fin d) (j : Fin m) :
    MemLp (fun z : ℝ≥0 × Ω ↦ S.diff z.1 z.2 (Z z) j a) 2 (trimMeasureT (μ := μ) T ℱ) := by
  have hZ_pred : IsStronglyPredictable ℱ (fun t ω ↦ Z (t, ω)) := Lp.stronglyMeasurable Z
  have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ S.diff z.1 z.2 (Z z) j a) :=
    (EuclideanSpace.proj a).continuous.comp_stronglyMeasurable (S.diff_predictable hZ_pred j)
  have h_dom : MemLp (fun z : ℝ≥0 × Ω ↦ ‖S.diff z.1 z.2 0 j‖ + (S.diffLip : ℝ) * ‖Z z‖) 2
      (trimMeasureT (μ := μ) T ℱ) :=
    (S.diff_zero_memLp T j).norm.add ((Lp.memLp Z).norm.const_mul (S.diffLip : ℝ))
  refine h_dom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |S.diff z.1 z.2 (Z z) j a| ≤ ‖S.diff z.1 z.2 (Z z) j‖ :=
    PiLp.norm_apply_le (S.diff z.1 z.2 (Z z) j) a
  have h2 : ‖S.diff z.1 z.2 (Z z) j‖ ≤ ‖S.diff z.1 z.2 0 j‖ + (S.diffLip : ℝ) * ‖Z z‖ := by
    have hlip := (S.diff_lipschitz z.1 z.2 j).dist_le_mul (Z z) 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
    calc ‖S.diff z.1 z.2 (Z z) j‖
        = ‖S.diff z.1 z.2 0 j + (S.diff z.1 z.2 (Z z) j - S.diff z.1 z.2 0 j)‖ := by abel_nf
      _ ≤ ‖S.diff z.1 z.2 0 j‖ + ‖S.diff z.1 z.2 (Z z) j - S.diff z.1 z.2 0 j‖ :=
          norm_add_le _ _
      _ ≤ ‖S.diff z.1 z.2 0 j‖ + (S.diffLip : ℝ) * ‖Z z‖ := add_le_add le_rfl hlip
  exact h1.trans h2

/-- Predictable `L²` diffusion coefficient matrix `(a, j) ↦ (S.diff(·, Z)_j)_a`. -/
def NonautonomousMultiSDEData.compDiff
    (S : NonautonomousMultiSDEData ℱ μ d m) (T : ℝ≥0)
    (Z : PredictableMultiL2 μ ℱ T d) (a : Fin d) (j : Fin m) : PredictableL2 μ ℱ T :=
  (S.compDiff_memLp T Z a j).toLp (fun z ↦ S.diff z.1 z.2 (Z z) j a)

lemma multiDriftProcess_sub_ae (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (b₁ b₂ : Fin d → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiDriftProcess T ℱ b₁ t ω - multiDriftProcess T ℱ b₂ t ω =
        multiDriftProcess T ℱ (b₁ - b₂) t ω := by
  have hcoord : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ t ≤ T,
      scalarDriftMod T ℱ (b₁ a) t ω - scalarDriftMod T ℱ (b₂ a) t ω =
        scalarDriftMod T ℱ (b₁ a - b₂ a) t ω :=
    ae_all_iff.mpr fun a ↦ scalarDriftMod_sub_ae T ℱ (b₁ a) (b₂ a)
  filter_upwards [hcoord] with ω hω t htT
  ext a
  simp only [multiDriftProcess, PiLp.sub_apply, PiLp.toLp_apply]
  exact hω a t htT

lemma multiItoIntegralAt_sub_ae (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiItoIntegralAt hW T H₁ t ω - multiItoIntegralAt hW T H₂ t ω =
        multiItoIntegralAt hW T (H₁ - H₂) t ω := by
  have hcoord : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ j : Fin m, ∀ t ≤ T,
      itoContinuousMod T (hW.measurable j) (H₁ a j) t ω -
        itoContinuousMod T (hW.measurable j) (H₂ a j) t ω =
        itoContinuousMod T (hW.measurable j) (H₁ a j - H₂ a j) t ω := by
    refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ ?_
    refine MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
      (X := fun t ω ↦ itoContinuousMod T (hW.measurable j) (H₁ a j) t ω -
        itoContinuousMod T (hW.measurable j) (H₂ a j) t ω)
      (Y := fun t ω ↦ itoContinuousMod T (hW.measurable j) (H₁ a j - H₂ a j) t ω)
      ?_ (itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) _) ?_
    · filter_upwards [itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₁ a j),
        itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₂ a j)] with ω h1 h2
      exact h1.sub h2
    · intro t htT
      filter_upwards [itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₁ a j) htT,
        itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₂ a j) htT,
        itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₁ a j - H₂ a j) htT,
        Lp.coeFn_sub (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H₁ a j))
          (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H₂ a j))] with ω h1 h2 h12 hs
      rw [h1, h2, h12, map_sub]
      exact hs.symm
  filter_upwards [hcoord] with ω hω t htT
  ext a
  simp only [multiItoIntegralAt_apply, PiLp.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hω a j t htT

lemma multiItoProcess_memLp_prod (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    MemLp (Function.uncurry (multiItoProcess hW T X₀ b H)) 2 (trimMeasureT (μ := μ) T ℱ) := by
  let X := multiItoProcess hW T X₀ b H
  have hX_pred : IsStronglyPredictable ℱ X := multiItoProcess_isStronglyPredictable hW T hX₀ b H
  have hsm_sq : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ ^ 2) :=
    hX_pred.norm.pow 2
  let M : ℝ := 3 * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + (T : ℝ) * (∑ a : Fin d, ‖b a‖ ^ 2) +
    ∑ a : Fin d, ∑ j : Fin m, ‖H a j‖ ^ 2)
  have h_slice : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ M := by
    intro t htT
    have h_pw : ∀ ω, ‖X t ω‖ ^ 2 ≤ 3 * (‖X₀ ω‖ ^ 2 +
        ‖multiDriftProcess T ℱ b t ω‖ ^ 2 + ‖multiItoIntegralAt hW T H t ω‖ ^ 2) := fun ω ↦ by
      have htri : ‖X t ω‖ ≤ ‖X₀ ω‖ + ‖multiDriftProcess T ℱ b t ω‖ +
          ‖multiItoIntegralAt hW T H t ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖X₀ ω‖ + ‖multiDriftProcess T ℱ b t ω‖ +
          ‖multiItoIntegralAt hW T H t ω‖) ^ 2 ≤ 3 * (‖X₀ ω‖ ^ 2 +
          ‖multiDriftProcess T ℱ b t ω‖ ^ 2 + ‖multiItoIntegralAt hW T H t ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖X₀ ω‖ - ‖multiDriftProcess T ℱ b t ω‖),
          sq_nonneg (‖X₀ ω‖ - ‖multiItoIntegralAt hW T H t ω‖),
          sq_nonneg (‖multiDriftProcess T ℱ b t ω‖ - ‖multiItoIntegralAt hW T H t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact htri)).trans hsq
    have hi0 := hX₀_mem.norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ b t ω‖ ^ 2) μ := by
      have hm := multiDriftProcess_memLp_sub T ℱ b (zero_le (a := t)) htT
      simpa [multiDriftProcess_zero] using hm.norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T H htT).norm.integrable_sq
    have hiX := (multiItoProcess_memLp hW T hX₀_mem b H htT).norm.integrable_sq
    have hd_le : ∫ ω, ‖multiDriftProcess T ℱ b t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * ∑ a : Fin d, ‖b a‖ ^ 2 := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ b (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      refine h0.trans (mul_le_mul (by exact_mod_cast htT) (Finset.sum_le_sum fun a _ ↦ ?_)
        (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg (measurableSet_predictable_Ioc_prod 0 t
          MeasurableSet.univ) fun _ _ ↦ sq_nonneg _) (by positivity))
      calc ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (b a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∫ z, (b a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
            setIntegral_le_integral (Lp.memLp (b a)).integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ = ‖b a‖ ^ 2 := (MathFin.lp_two_norm_sq (b a)).symm
    have hi_le : ∫ ω, ‖multiItoIntegralAt hW T H t ω‖ ^ 2 ∂μ ≤
        ∑ a : Fin d, ∑ j : Fin m, ‖H a j‖ ^ 2 := by
      rw [multiItoIntegralAt_isometry hW T H htT]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      calc ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (H a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∫ z, (H a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
            setIntegral_le_integral (Lp.memLp (H a j)).integrable_sq
              (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ = ‖H a j‖ ^ 2 := (MathFin.lp_two_norm_sq (H a j)).symm
    have hadd_eq : ∫ ω, (3 * (‖X₀ ω‖ ^ 2 + ‖multiDriftProcess T ℱ b t ω‖ ^ 2 +
          ‖multiItoIntegralAt hW T H t ω‖ ^ 2)) ∂μ =
        3 * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + (∫ ω, ‖multiDriftProcess T ℱ b t ω‖ ^ 2 ∂μ) +
          ∫ ω, ‖multiItoIntegralAt hW T H t ω‖ ^ 2 ∂μ) := by
      have he1 := integral_add (hi0.add hid) hii
      have he2 := integral_add hi0 hid
      dsimp only [Pi.add_apply] at he1 he2
      rw [integral_const_mul, he1, he2]
    calc ∫ ω, ‖X t ω‖ ^ 2 ∂μ
        ≤ ∫ ω, 3 * (‖X₀ ω‖ ^ 2 + ‖multiDriftProcess T ℱ b t ω‖ ^ 2 +
            ‖multiItoIntegralAt hW T H t ω‖ ^ 2) ∂μ :=
          integral_mono hiX (((hi0.add hid).add hii).const_mul 3 |>.congr
            (ae_of_all _ fun _ ↦ rfl)) h_pw
      _ = 3 * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + (∫ ω, ‖multiDriftProcess T ℱ b t ω‖ ^ 2 ∂μ) +
            ∫ ω, ‖multiItoIntegralAt hW T H t ω‖ ^ 2 ∂μ) := hadd_eq
      _ ≤ M := mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hd_le) hi_le) (by norm_num)
  have h_lint : ∫⁻ z, ‖Function.uncurry X z‖ₑ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) < ⊤ := by
    have hm_en : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ ENNReal.ofReal (‖X z.1 z.2‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp hsm_sq.measurable
    have h_en_eq : (fun z : ℝ≥0 × Ω ↦ ‖Function.uncurry X z‖ₑ ^ 2) =
        fun z ↦ ENNReal.ofReal (‖X z.1 z.2‖ ^ 2) := by
      ext z
      change (‖X z.1 z.2‖ₑ) ^ 2 = _
      rw [← enorm_norm, Real.enorm_of_nonneg (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
    dsimp only [trimMeasureT]
    rw [h_en_eq, lintegral_trim ℱ.predictable_le_prod hm_en]
    rw [lintegral_prod _ (hm_en.mono ℱ.predictable_le_prod le_rfl).aemeasurable]
    have h_in : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal M := by
      intro t ht
      have hi := (multiItoProcess_memLp hW T hX₀_mem b H ht.2).norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h_slice t ht.2)
    calc ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 2) ∂μ ∂(timeMeasureT T)
        = ∫⁻ t in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 2) ∂μ ∂timeMeasure := rfl
      _ ≤ ∫⁻ _t in Set.Ioc 0 T, ENNReal.ofReal M ∂timeMeasure :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ h_in)
      _ = ENNReal.ofReal M * timeMeasure (Set.Ioc 0 T) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top)
  have hX_aesm :
      AEStronglyMeasurable[ℱ.predictable] (Function.uncurry X) (trimMeasureT (μ := μ) T ℱ) :=
    hX_pred.aestronglyMeasurable
  rw [memLp_iff]
  change eLpNorm (Function.uncurry X) 2 (trimMeasureT (μ := μ) T ℱ) < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hX_aesm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h_lint.ne

/-- Continuous Picard process associated with a predictable `L²` candidate `Z`. -/
def multiPicardProcess (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) (X₀ : Ω → MultiState d)
    (Z : PredictableMultiL2 μ ℱ T d) : ℝ≥0 → Ω → MultiState d :=
  multiItoProcess hW T X₀ (S.compDrift T Z) (S.compDiff T Z)

/-- Picard operator on `PredictableMultiL2 μ ℱ T d`. -/
def multiPicardMap (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (Z : PredictableMultiL2 μ ℱ T d) : PredictableMultiL2 μ ℱ T d :=
  (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem (S.compDrift T Z) (S.compDiff T Z)).toLp
    (Function.uncurry (multiPicardProcess hW T S X₀ Z))

lemma bandEnergy_picardMap_sub_le (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (Z₁ Z₂ : PredictableMultiL2 μ ℱ T d) {s : ℝ≥0} (hsT : s ≤ T) :
    multiBandEnergy T s
        (multiPicardMap hW T S hX₀ hX₀_mem Z₁ - multiPicardMap hW T S hX₀ hX₀_mem Z₂) ≤
      2 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) *
        ∫ u in Set.Ioc (0 : ℝ≥0) s, multiBandEnergy T u (Z₁ - Z₂) ∂timeMeasure := by
  let P₁ := multiPicardProcess hW T S X₀ Z₁
  let P₂ := multiPicardProcess hW T S X₀ Z₂
  let Δb := S.compDrift T Z₁ - S.compDrift T Z₂
  let ΔH := S.compDiff T Z₁ - S.compDiff T Z₂
  have hΦ_ae : ⇑(multiPicardMap hW T S hX₀ hX₀_mem Z₁ - multiPicardMap hW T S hX₀ hX₀_mem Z₂)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry fun t ω ↦ P₁ t ω - P₂ t ω := by
    filter_upwards [Lp.coeFn_sub (multiPicardMap hW T S hX₀ hX₀_mem Z₁)
        (multiPicardMap hW T S hX₀ hX₀_mem Z₂),
      (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem (S.compDrift T Z₁)
        (S.compDiff T Z₁)).coeFn_toLp,
      (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem (S.compDrift T Z₂)
        (S.compDiff T Z₂)).coeFn_toLp] with z hs h1 h2
    change (multiPicardMap hW T S hX₀ hX₀_mem Z₁) z = _ at h1
    change (multiPicardMap hW T S hX₀ hX₀_mem Z₂) z = _ at h2
    exact hs.trans (by rw [Pi.sub_apply, h1, h2]; rfl)
  rw [multiBandEnergy_eq_slices T hsT _ hΦ_ae]
  have h_pt_slice : ∀ u ≤ T, ∫ ω, ‖P₁ u ω - P₂ u ω‖ ^ 2 ∂μ ≤
      2 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) *
        multiBandEnergy T u (Z₁ - Z₂) := by
    intro u huT
    have h_ae_diff : (fun ω ↦ P₁ u ω - P₂ u ω) =ᵐ[μ] fun ω ↦
        multiDriftProcess T ℱ Δb u ω + multiItoIntegralAt hW T ΔH u ω := by
      filter_upwards [multiDriftProcess_sub_ae T ℱ (S.compDrift T Z₁) (S.compDrift T Z₂),
        multiItoIntegralAt_sub_ae hW T (S.compDiff T Z₁) (S.compDiff T Z₂)] with ω hd hi
      simp only [P₁, P₂, multiPicardProcess, multiItoProcess]
      have h1 : (X₀ ω + multiDriftProcess T ℱ (S.compDrift T Z₁) u ω +
            multiItoIntegralAt hW T (S.compDiff T Z₁) u ω) -
          (X₀ ω + multiDriftProcess T ℱ (S.compDrift T Z₂) u ω +
            multiItoIntegralAt hW T (S.compDiff T Z₂) u ω) =
          (multiDriftProcess T ℱ (S.compDrift T Z₁) u ω -
            multiDriftProcess T ℱ (S.compDrift T Z₂) u ω) +
          (multiItoIntegralAt hW T (S.compDiff T Z₁) u ω -
            multiItoIntegralAt hW T (S.compDiff T Z₂) u ω) := by abel
      rw [h1, hd u huT, hi u huT]
    have hi_p : Integrable (fun ω ↦ ‖P₁ u ω - P₂ u ω‖ ^ 2) μ :=
      ((multiItoProcess_memLp hW T hX₀_mem _ _ huT).sub
        (multiItoProcess_memLp hW T hX₀_mem _ _ huT)).norm.integrable_sq
    have hi_d : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := u)) huT).norm.integrable_sq
    have hi_i : Integrable (fun ω ↦ ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2) μ :=
      (multiItoIntegralAt_memLp hW T ΔH huT).norm.integrable_sq
    have h_two_sq : ∫ ω, ‖P₁ u ω - P₂ u ω‖ ^ 2 ∂μ ≤
        2 * ∫ ω, ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 ∂μ +
          2 * ∫ ω, ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 ∂μ := by
      have h_rhs_eq : 2 * (∫ ω, ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 ∂μ) +
          2 * (∫ ω, ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 ∂μ) =
          ∫ ω, (2 * ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 +
            2 * ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2) ∂μ := by
        rw [integral_add (hi_d.const_mul 2) (hi_i.const_mul 2), integral_const_mul,
          integral_const_mul]
      rw [h_rhs_eq]
      refine integral_mono_ae hi_p ((hi_d.const_mul 2).add (hi_i.const_mul 2)) ?_
      filter_upwards [h_ae_diff] with ω hω
      rw [hω]
      have h1 := norm_add_le (multiDriftProcess T ℱ Δb u ω) (multiItoIntegralAt hW T ΔH u ω)
      have h2 : (‖multiDriftProcess T ℱ Δb u ω‖ + ‖multiItoIntegralAt hW T ΔH u ω‖) ^ 2 ≤
          2 * ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 + 2 * ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖multiDriftProcess T ℱ Δb u ω‖ - ‖multiItoIntegralAt hW T ΔH u ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact h1)).trans h2
    have hZ_sub := Lp.coeFn_sub Z₁ Z₂
    have hb_band : ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
        (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (S.driftLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      have hi_ba : ∀ a : Fin d, IntegrableOn (fun z ↦ (Δb a z) ^ 2)
          (Set.Ioc 0 u ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun a ↦
        (Lp.memLp (Δb a)).integrable_sq.integrableOn
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_ba a, multiBandEnergy, ← integral_const_mul]
      refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_ba a)
        ((Lp.memLp (Z₁ - Z₂)).norm.integrable_sq.const_mul _).integrableOn
        (ae_restrict_of_ae ?_)
      have hb_ae : ∀ a : Fin d, ⇑(Δb a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun z ↦ S.drift z.1 z.2 (Z₁ z) a - S.drift z.1 z.2 (Z₂ z) a := by
        intro a
        filter_upwards [Lp.coeFn_sub (S.compDrift T Z₁ a) (S.compDrift T Z₂ a),
          (S.compDrift_memLp T Z₁ a).coeFn_toLp, (S.compDrift_memLp T Z₂ a).coeFn_toLp] with
            z hs h1 h2
        change (S.compDrift T Z₁ a) z = _ at h1
        change (S.compDrift T Z₂ a) z = _ at h2
        exact hs.trans (by rw [Pi.sub_apply, h1, h2])
      filter_upwards [ae_all_iff.mpr hb_ae, hZ_sub] with z hbz hz
      have hsum : ∑ a : Fin d, (Δb a z) ^ 2 =
          ‖S.drift z.1 z.2 (Z₁ z) - S.drift z.1 z.2 (Z₂ z)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hbz a, PiLp.sub_apply]
      rw [hsum, hz, Pi.sub_apply]
      have hlip := (S.drift_lipschitz z.1 z.2).dist_le_mul (Z₁ z) (Z₂ z)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      calc ‖S.drift z.1 z.2 (Z₁ z) - S.drift z.1 z.2 (Z₂ z)‖ ^ 2
          ≤ ((S.driftLip : ℝ) * ‖Z₁ z - Z₂ z‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact hlip)
        _ = (S.driftLip : ℝ) ^ 2 * ‖Z₁ z - Z₂ z‖ ^ 2 := by ring
    have hH_band : ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
        (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      have hi_Ha : ∀ j a, IntegrableOn (fun z ↦ (ΔH a j z) ^ 2)
          (Set.Ioc 0 u ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun j a ↦
        (Lp.memLp (ΔH a j)).integrable_sq.integrableOn
      rw [Finset.sum_comm]
      have h_each_j : ∀ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
          (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
        intro j
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_Ha j a, multiBandEnergy,
          ← integral_const_mul]
        refine setIntegral_mono_ae_restrict
          (integrable_finsetSum Finset.univ fun a _ ↦ hi_Ha j a)
          ((Lp.memLp (Z₁ - Z₂)).norm.integrable_sq.const_mul _).integrableOn
          (ae_restrict_of_ae ?_)
        have hH_ae : ∀ a : Fin d, ⇑(ΔH a j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
            fun z ↦ S.diff z.1 z.2 (Z₁ z) j a - S.diff z.1 z.2 (Z₂ z) j a := by
          intro a
          filter_upwards [Lp.coeFn_sub (S.compDiff T Z₁ a j) (S.compDiff T Z₂ a j),
            (S.compDiff_memLp T Z₁ a j).coeFn_toLp,
            (S.compDiff_memLp T Z₂ a j).coeFn_toLp] with z hs h1 h2
          change (S.compDiff T Z₁ a j) z = _ at h1
          change (S.compDiff T Z₂ a j) z = _ at h2
          exact hs.trans (by rw [Pi.sub_apply, h1, h2])
        filter_upwards [ae_all_iff.mpr hH_ae, hZ_sub] with z hHz hz
        have hsum : ∑ a : Fin d, (ΔH a j z) ^ 2 =
            ‖S.diff z.1 z.2 (Z₁ z) j - S.diff z.1 z.2 (Z₂ z) j‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hHz a, PiLp.sub_apply]
        rw [hsum, hz, Pi.sub_apply]
        have hlip := (S.diff_lipschitz z.1 z.2 j).dist_le_mul (Z₁ z) (Z₂ z)
        rw [dist_eq_norm, dist_eq_norm] at hlip
        calc ‖S.diff z.1 z.2 (Z₁ z) j - S.diff z.1 z.2 (Z₂ z) j‖ ^ 2
            ≤ ((S.diffLip : ℝ) * ‖Z₁ z - Z₂ z‖) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
                exact hlip)
          _ = (S.diffLip : ℝ) ^ 2 * ‖Z₁ z - Z₂ z‖ ^ 2 := by ring
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
            (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) :=
            Finset.sum_le_sum fun j _ ↦ h_each_j j
        _ = (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hd_bnd : ∫ ω, ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ Δb (zero_le (a := u)) huT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      refine h0.trans ?_
      have h_sum_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
          (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 u MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      calc (u : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
            (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ (T : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
              (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast huT) h_sum_nn
        _ ≤ (T : ℝ) * ((S.driftLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂)) :=
            mul_le_mul_of_nonneg_left hb_band (by positivity)
        _ = (T : ℝ) * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by ring
    have hi_bnd : ∫ ω, ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      rw [multiItoIntegralAt_isometry hW T ΔH huT]
      exact hH_band
    calc ∫ ω, ‖P₁ u ω - P₂ u ω‖ ^ 2 ∂μ
        ≤ 2 * ∫ ω, ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 ∂μ +
            2 * ∫ ω, ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 ∂μ := h_two_sq
      _ ≤ 2 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂)) +
            2 * ((m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂)) :=
          add_le_add (mul_le_mul_of_nonneg_left hd_bnd (by norm_num))
            (mul_le_mul_of_nonneg_left hi_bnd (by norm_num))
      _ = 2 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) *
            multiBandEnergy T u (Z₁ - Z₂) := by ring
  have hint_P : IntegrableOn (fun u ↦ ∫ ω, ‖P₁ u ω - P₂ u ω‖ ^ 2 ∂μ) (Set.Ioc 0 s) timeMeasure := by
    have h_diff_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖P₁ z.1 z.2 - P₂ z.1 z.2‖ ^ 2)
        ((timeMeasure.restrict (Set.Ioc 0 s)).prod μ) := by
      have h_sq : (fun z : ℝ≥0 × Ω ↦
          ‖(multiPicardMap hW T S hX₀ hX₀_mem Z₁ -
            multiPicardMap hW T S hX₀ hX₀_mem Z₂) z‖ ^ 2)
          =ᵐ[(timeMeasureT T).prod μ] fun z ↦ ‖P₁ z.1 z.2 - P₂ z.1 z.2‖ ^ 2 :=
        (ae_eq_of_ae_eq_trim hΦ_ae).mono fun z hz ↦ by
          dsimp only [Function.uncurry] at hz; simp only [hz]
      exact ((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp
        (multiPicardMap hW T S hX₀ hX₀_mem Z₁ -
          multiPicardMap hW T S hX₀ hX₀_mem Z₂))).norm.integrable_sq.congr h_sq).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl)
    exact h_diff_prod.integral_prod_left
  have hint_rhs : IntegrableOn
      (fun u ↦ 2 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) *
        multiBandEnergy T u (Z₁ - Z₂)) (Set.Ioc 0 s) timeMeasure :=
    (integrable_multiBandEnergy T s (Z₁ - Z₂)).const_mul _
  rw [← integral_const_mul]
  exact setIntegral_mono_on hint_P hint_rhs measurableSet_Ioc
    fun u hu ↦ h_pt_slice u (hu.2.trans hsT)

theorem multiPicardMap_existsUnique_fixedPoint (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (T : ℝ≥0) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃! Z, multiPicardMap hW T S hX₀ hX₀_mem Z = Z :=
  MathFin.Volterra.existsUnique_fixedPoint_of_volterra
    (multiPicardMap hW T S hX₀ hX₀_mem) (multiBandEnergy T ·) T
    (2 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2)) (by positivity)
    (fun s Z _ ↦ multiBandEnergy_le_norm_sq T s Z)
    (fun Z ↦ norm_sq_le_multiBandEnergy T Z)
    (fun Z s ↦ integrable_multiBandEnergy T s Z)
    (fun Z₁ Z₂ _s hsT ↦ bandEnergy_picardMap_sub_le hW T S hX₀ hX₀_mem Z₁ Z₂ hsT)

/-! ### Finite-horizon strong solutions and pathwise uniqueness -/

/-- A strong solution on `[0, T]` of `dX_t = b(t, X_t) dt + ∑_j σ_j(t, X_t) dW^j_t` starting at
`X₀`. -/
structure IsMultiSDESolution (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) (X₀ : Ω → MultiState d)
    (X : ℝ≥0 → Ω → MultiState d)
    (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T) : Prop where
  /-- `X` is strongly predictable in `ℱ`. -/
  predictable : IsStronglyPredictable ℱ X
  /-- `X` is square integrable on `(0, T] × Ω` for the predictable measure. -/
  memLp : MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T ℱ)
  /-- `bZ` represents `S.drift(·, X)`. -/
  drift_ae : ∀ a : Fin d, ⇑(bZ a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
    fun z ↦ S.drift z.1 z.2 (X z.1 z.2) a
  /-- `HZ` represents `S.diff(·, X)`. -/
  diff_ae : ∀ (a : Fin d) (j : Fin m), ⇑(HZ a j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
    fun z ↦ S.diff z.1 z.2 (X z.1 z.2) j a
  /-- Simultaneous multidimensional Itô integral equation for all `t ≤ T`. -/
  equation : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = multiItoProcess hW T X₀ bZ HZ t ω

/-- Integral-equation coordinate form deduced from `IsMultiSDESolution`. -/
lemma IsMultiSDESolution.integral_equation
    {hW : IsOrthogonalFilteredBrownian W ℱ μ} {T : ℝ≥0}
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ a : Fin d,
      X t ω a = X₀ ω a +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, S.drift s ω (X s ω) a ∂timeMeasure) +
        ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (HZ a j) t ω := by
  have hdrift : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ t ≤ T,
      scalarDriftMod T ℱ (bZ a) t ω =
        ∫ s in Set.Ioc (0 : ℝ≥0) t, S.drift s ω (X s ω) a ∂timeMeasure := by
    refine ae_all_iff.mpr fun a ↦ ?_
    have hGprod : ⇑(bZ a) =ᵐ[(timeMeasureT T).prod μ]
        Function.uncurry fun s ω ↦ S.drift s ω (X s ω) a :=
      ae_eq_of_ae_eq_trim (hX.drift_ae a)
    have hGswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGprod
    filter_upwards [Measure.ae_ae_of_ae_prod hGswap,
      scalarDriftMod_eq_setIntegral_all T ℱ (bZ a)] with ω hcoeff hd t htT
    rw [hd t htT]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hsub_t : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 t)),
        bZ a (s, ω) = S.drift s ω (X s ω) a :=
      ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) hcoeff
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsub_t] with s hs_mem hs
    exact hs_mem hs
  filter_upwards [hX.equation, hdrift] with ω heq hd t htT a
  rw [heq t htT]
  simp only [multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply, PiLp.add_apply,
    hd a t htT]

/-- Every finite-horizon strong solution gives a fixed point of `multiPicardMap`. -/
lemma IsMultiSDESolution.picardMap_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) :
    multiPicardMap hW T S hX₀ hX₀_mem (hX.memLp.toLp (Function.uncurry X)) =
      hX.memLp.toLp (Function.uncurry X) := by
  let Z := hX.memLp.toLp (Function.uncurry X)
  have hZ : ⇑Z =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry X := hX.memLp.coeFn_toLp
  have hb_eq : S.compDrift T Z = bZ := by
    ext1 a
    refine Lp.ext ?_
    filter_upwards [(S.compDrift_memLp T Z a).coeFn_toLp, hZ, hX.drift_ae a] with z hc hz hb
    change (S.compDrift T Z a) z = _ at hc
    rw [hc, hz]
    exact hb.symm
  have hH_eq : S.compDiff T Z = HZ := by
    ext1 a; ext1 j
    refine Lp.ext ?_
    filter_upwards [(S.compDiff_memLp T Z a j).coeFn_toLp, hZ, hX.diff_ae a j] with z hc hz hh
    change (S.compDiff T Z a j) z = _ at hc
    rw [hc, hz]
    exact hh.symm
  have hP_sm : StronglyMeasurable[ℱ.predictable]
      (Function.uncurry (multiPicardProcess hW T S X₀ Z)) :=
    multiItoProcess_isStronglyPredictable hW T hX₀ _ _
  have hX_sm : StronglyMeasurable[ℱ.predictable] (Function.uncurry X) := hX.predictable
  have hP_eq : Function.uncurry X =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry (multiPicardProcess hW T S X₀ Z) := by
    have heq_set : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | Function.uncurry X z =
        Function.uncurry (multiPicardProcess hW T S X₀ Z) z} :=
      measurableSet_eq_fun hX_sm.measurable hP_sm.measurable
    refine ae_trim_of_measurableSet ℱ.predictable_le_prod heq_set ?_
    have heq_pt : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = multiPicardProcess hW T S X₀ Z t ω := by
      filter_upwards [hX.equation] with ω hω t htT
      simpa [multiPicardProcess, hb_eq, hH_eq] using hω t htT
    have heq_amb : MeasurableSet {z : ℝ≥0 × Ω | Function.uncurry X z =
        Function.uncurry (multiPicardProcess hW T S X₀ Z) z} :=
      ℱ.predictable_le_prod _ heq_set
    have h_swap_ae : ∀ᵐ p ∂(μ.prod (timeMeasureT T)),
        X p.2 p.1 = multiPicardProcess hW T S X₀ Z p.2 p.1 :=
      (Measure.ae_prod_iff_ae_ae (heq_amb.preimage measurable_swap)).mpr
        (heq_pt.mono fun ω hω ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hω t ht.2)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_swap_ae
  refine Lp.ext ?_
  filter_upwards [(multiItoProcess_memLp_prod hW T hX₀ hX₀_mem _ _).coeFn_toLp, hP_eq, hZ]
    with z hp hx hz
  exact hp.trans (hx.symm.trans hz.symm)

/-- Pathwise uniqueness up to indistinguishability on `[0, T]` for `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.indistinguishable
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X Y : ℝ≥0 → Ω → MultiState d}
    {bX bY : Fin d → PredictableL2 μ ℱ T} {HX HY : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bX HX)
    (hY : IsMultiSDESolution hW T S X₀ Y bY HY) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  obtain ⟨Z₀, -, huniq⟩ := multiPicardMap_existsUnique_fixedPoint hW T S hX₀ hX₀_mem
  have hZX : hX.memLp.toLp (Function.uncurry X) = Z₀ :=
    huniq _ (hX.picardMap_eq hW T S hX₀ hX₀_mem)
  have hZY : hY.memLp.toLp (Function.uncurry Y) = Z₀ :=
    huniq _ (hY.picardMap_eq hW T S hX₀ hX₀_mem)
  have hXY_trim : Function.uncurry X =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry Y := by
    filter_upwards [hX.memLp.coeFn_toLp, hY.memLp.coeFn_toLp] with z h1 h2
    rw [← h1, hZX, ← hZY, h2]
  have hb_eq : bX = bY := by
    ext1 a; refine Lp.ext ?_
    filter_upwards [hX.drift_ae a, hY.drift_ae a, hXY_trim] with z h1 h2 h3
    change X z.1 z.2 = Y z.1 z.2 at h3
    rw [h1, h2, h3]
  have hH_eq : HX = HY := by
    ext1 a; ext1 j; refine Lp.ext ?_
    filter_upwards [hX.diff_ae a j, hY.diff_ae a j, hXY_trim] with z h1 h2 h3
    change X z.1 z.2 = Y z.1 z.2 at h3
    rw [h1, h2, h3]
  subst hb_eq hH_eq
  filter_upwards [hX.equation, hY.equation] with ω hx hy t htT
  rw [hx t htT, hy t htT]

/-- **Existence and pathwise uniqueness of multidimensional nonautonomous Lipschitz SDEs (`4.21`):**
For any horizon `T ≥ 0`, any orthogonal filtered Brownian system `(W, ℱ, μ)`, any
`NonautonomousMultiSDEData S`, and any `ℱ₀`-measurable `L²` initial state `X₀`, there exists a
continuous, strongly predictable strong solution `(X, bZ, HZ)` on `[0, T]`, and any two strong
solutions are indistinguishable on `[0, T]`.

Adapted from [mathfin2026calculus]: differs from 1D scalar autonomous Picard iteration by
treating `d`-dimensional `m`-noise nonautonomous predictable coefficients with `L²` initial data. -/
@[main_result, cite mathfin2026calculus "SDEGlobal: Volterra-Picard arbitrary-horizon SDE"
  (relation := adapted)]
theorem existsUnique_multi_nonautonomous_sde
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ (X : ℝ≥0 → Ω → MultiState d)
      (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T),
      IsMultiSDESolution hW T S X₀ X bZ HZ ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T)) ∧
      ∀ (Y : ℝ≥0 → Ω → MultiState d)
        (bY : Fin d → PredictableL2 μ ℱ T) (HY : Fin d → Fin m → PredictableL2 μ ℱ T),
        IsMultiSDESolution hW T S X₀ Y bY HY →
        ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω := by
  obtain ⟨Z, hZfix, -⟩ := multiPicardMap_existsUnique_fixedPoint hW T S hX₀ hX₀_mem
  let bZ := S.compDrift T Z
  let HZ := S.compDiff T Z
  let X := multiPicardProcess hW T S X₀ Z
  have hZX : ⇑Z =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry X := by
    have hcoe := (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem bZ HZ).coeFn_toLp
    filter_upwards [hcoe] with z hz
    change (multiPicardMap hW T S hX₀ hX₀_mem Z) z = _ at hz
    rw [hZfix] at hz
    exact hz
  have hbZ : ∀ a, ⇑(bZ a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ S.drift z.1 z.2 (X z.1 z.2) a := fun a ↦ by
    filter_upwards [(S.compDrift_memLp T Z a).coeFn_toLp, hZX] with z hz hzx
    exact hz.trans (congrArg (fun x ↦ S.drift z.1 z.2 x a) hzx)
  have hHZ : ∀ a j, ⇑(HZ a j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ S.diff z.1 z.2 (X z.1 z.2) j a := fun a j ↦ by
    filter_upwards [(S.compDiff_memLp T Z a j).coeFn_toLp, hZX] with z hz hzx
    exact hz.trans (congrArg (fun x ↦ S.diff z.1 z.2 x j a) hzx)
  have hsol : IsMultiSDESolution hW T S X₀ X bZ HZ :=
    ⟨multiItoProcess_isStronglyPredictable hW T hX₀ bZ HZ,
      multiItoProcess_memLp_prod hW T hX₀ hX₀_mem bZ HZ, hbZ, hHZ,
      ae_of_all _ fun _ _ _ ↦ rfl⟩
  exact ⟨X, bZ, HZ, hsol, multiItoProcess_continuousOn hW T X₀ bZ HZ,
    fun _ _ _ hY ↦ hY.indistinguishable hW T S hX₀ hX₀_mem hsol⟩

end NonautonomousSDE

end OptimizationDynamics.Probability.Multidim


