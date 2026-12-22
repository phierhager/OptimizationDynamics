/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Kernel.MaximalCoupling
public import OptimizationDynamics.Foundations.Probability.Kernel.RandomMap
public import OptimizationDynamics.Probability.GeneralInvariant
public import OptimizationDynamics.Probability.MarkovMarginal
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Probability.Independence.InfinitePi
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak

/-! # Nonproper and Noncontractive Harris Wasserstein Mixing (`4.11`)

This module extends Markov-chain Wasserstein mixing in two orthogonal directions:

1. **Nonproper complete metric spaces (`randomMap_nonproper_invariant_wasserstein_mixing`)**:
   for a contractive measurable random map `F(x, ξ)` with Lipschitz constant `q < 1` and finite
   anchor moment on an arbitrary complete separable metric Borel space (no `ProperSpace` or local
   compactness needed, covering infinite-dimensional Hilbert/Banach spaces), Letac / Diaconis–
   Freedman backward iteration on `Measure.infinitePi` constructs the unique invariant probability
   law `π` with finite first moment and proves geometric `W₁` mixing and weak convergence.

2. **Noncontractive Hairer–Mattingly weak Harris Wasserstein mixing (`harris_wasserstein_mixing`)**:
   on any nonempty countably generated measurable space with measurable diagonal, drift and
   small-set minorization imply geometric contraction of the weighted transport distance
   `hmWassersteinEDist V β` via `maximalPairCouplingKernel` (no contractivity, topology, or Feller
   continuity assumed), yielding bounded-metric `W₁` mixing and `markovMarginal` mixing.

## Main definitions and results

* `randomMap_nonproper_invariant_wasserstein_mixing`: invariant-law existence, uniqueness, and
  geometric `W₁` + weak mixing on nonproper complete separable metric Borel spaces.
* `hmEDist`, `hmWassersteinEDist`: Hairer–Mattingly weighted extended metric and transport cost.
* `harris_wasserstein_comp_le`, `harris_wasserstein_mixing`: weighted Harris Wasserstein-1
  contraction and geometric convergence to the unique invariant probability measure.
* `harris_bounded_metric_wasserstein_mixing`: noncontractive ordinary `W₁` geometric mixing on
  bounded metric spaces.
* `harris_trajectory_wasserstein_mixing`: mixing transferred to actual `markovMarginal` path laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

section NonproperRandomMap

/-- Backward iteration `Z_n(ω) = F(F(...F(x, ω(n-1))..., ω(1)), ω(0))` for an i.i.d. noise sequence
`ω : ℕ → N` and update map `F : S × N → S`. -/
private def backwardRandomIter {S N : Type*} (F : S × N → S) (x : S) : ℕ → (ℕ → N) → S
  | 0, _ => x
  | n + 1, ω => F (backwardRandomIter F x n (fun k ↦ ω (k + 1)), ω 0)

private lemma measurable_backwardRandomIter {S N : Type*} [MeasurableSpace S] [MeasurableSpace N]
    {F : S × N → S} (hF : Measurable F) (x : S) :
    ∀ n : ℕ, Measurable (backwardRandomIter F x n)
  | 0 => measurable_const
  | n + 1 => by
    have hsh : Measurable (fun ω : ℕ → N ↦ fun k : ℕ ↦ ω (k + 1)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
    exact hF.comp (((measurable_backwardRandomIter hF x n).comp hsh).prodMk
      (measurable_pi_apply 0))

private lemma edist_backwardRandomIter_succ_le {S N : Type*} [PseudoMetricSpace S]
    {F : S × N → S} {q : ℝ≥0} (hLip : ∀ ξ, LipschitzWith q (fun x ↦ F (x, ξ))) (x : S) :
    ∀ (n : ℕ) (ω : ℕ → N),
      edist (backwardRandomIter F x (n + 1) ω) (backwardRandomIter F x n ω) ≤
        (q : ℝ≥0∞) ^ n * edist (F (x, ω n)) x
  | 0, ω => by simp [backwardRandomIter]
  | n + 1, ω => by
    have h1 : edist (F (backwardRandomIter F x (n + 1) (fun k ↦ ω (k + 1)), ω 0))
        (F (backwardRandomIter F x n (fun k ↦ ω (k + 1)), ω 0)) ≤
        (q : ℝ≥0∞) * edist (backwardRandomIter F x (n + 1) (fun k ↦ ω (k + 1)))
          (backwardRandomIter F x n (fun k ↦ ω (k + 1))) :=
      (hLip (ω 0)).edist_le_mul _ _
    have ih := edist_backwardRandomIter_succ_le hLip x n (fun k ↦ ω (k + 1))
    calc edist (backwardRandomIter F x (n + 2) ω) (backwardRandomIter F x (n + 1) ω)
        ≤ (q : ℝ≥0∞) * ((q : ℝ≥0∞) ^ n * edist (F (x, ω (n + 1))) x) :=
            h1.trans (mul_le_mul_right ih (q : ℝ≥0∞))
      _ = (q : ℝ≥0∞) ^ (n + 1) * edist (F (x, ω (n + 1))) x := by
            rw [pow_succ', mul_assoc]

/-- The tail shift `ω ↦ (fun k ↦ ω (k + 1))` preserves `Measure.infinitePi (fun _ ↦ ρ)`. -/
private lemma measurePreserving_shift_infinitePi {N : Type*} [MeasurableSpace N]
    (ρ : Measure N) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun ω : ℕ → N ↦ fun k : ℕ ↦ ω (k + 1))
      (Measure.infinitePi fun _ : ℕ ↦ ρ) (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
  have hsh_m : Measurable (fun ω : ℕ → N ↦ fun k : ℕ ↦ ω (k + 1)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  refine ⟨hsh_m, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ ρ) fun s t ht ↦ ?_
  rw [Measure.map_apply hsh_m (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let s' : Finset ℕ := s.image (fun k ↦ k + 1)
  let t' : ℕ → Set N := fun j ↦ if ∃ k ∈ s, k + 1 = j then t (j - 1) else Set.univ
  have hpre : (fun ω : ℕ → N ↦ fun k : ℕ ↦ ω (k + 1)) ⁻¹' (Set.pi (s : Set ℕ) t) =
      Set.pi (s' : Set ℕ) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image, t']
    constructor
    · intro h j hj
      obtain ⟨k, hk, rfl⟩ := hj
      have hex : ∃ k' ∈ s, k' + 1 = k + 1 := ⟨k, hk, rfl⟩
      simp only [hex, ite_true, Nat.add_sub_cancel]
      exact h k hk
    · intro h k hk
      have := h (k + 1) ⟨k, hk, rfl⟩
      have hex : ∃ k' ∈ s, k' + 1 = k + 1 := ⟨k, hk, rfl⟩
      simp only [hex, ite_true, Nat.add_sub_cancel] at this
      exact this
  have h_eq := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ ρ) (s := s') (t := t') (fun j hj ↦ by
    simp only [s', Finset.mem_image] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    have hex : ∃ k' ∈ s, k' + 1 = k + 1 := ⟨k, hk, rfl⟩
    simp only [t', hex, ite_true, Nat.add_sub_cancel]
    exact ht k)
  rw [hpre, h_eq]
  rw [Finset.prod_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hex : ∃ k' ∈ s, k' + 1 = k + 1 := ⟨k, hk, rfl⟩
  simp only [t', hex, ite_true]
  exact congrArg (fun j ↦ ρ (t j)) (Nat.add_sub_cancel k 1)

/-- **Nonproper complete metric space Wasserstein-1 mixing (`4.11`):**
For a measurable random update `F : S × N → S` on an arbitrary complete separable metric Borel
space `S` (NO `ProperSpace` or local compactness required, covering infinite-dimensional Hilbert
and Banach spaces), a statewise Lipschitz constant `q < 1`, an anchor `o : S`, and finite anchor
moment `∫⁻ ξ, edist (F (o, ξ)) o ∂ν < ∞`, backward iteration on `Measure.infinitePi` constructs an
invariant probability measure `π` of `Kernel.randomMap ν F` with finite first moment, unique among
all finite-first-moment invariant probability measures. Every finite-first-moment initial law `μ`
satisfies the geometric Wasserstein-1 bound and converges weakly to `π`.

Adapted from [diaconis1999]: differs from the source theorem by constructing the stationary law
via backward iteration on Mathlib's `Measure.infinitePi` without requiring properness or tightness,
and connecting directly to `Kernel.randomMap`, `wassersteinOneEDist`, and `ProbabilityMeasure`
weak convergence. -/
@[main_result, cite diaconis1999 "Iterated random functions and geometric mixing"
  (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "geometric")]
theorem randomMap_nonproper_invariant_wasserstein_mixing
    {S N : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace N]
    (ν : ProbabilityMeasure N) {F : S × N → S} (hF : Measurable F)
    {q : ℝ≥0} (hq : q < 1) (hLip : ∀ ξ, LipschitzWith q (fun x ↦ F (x, ξ)))
    (o : S) (hb_fin : ∫⁻ ξ, edist (F (o, ξ)) o ∂(ν : Measure N) ≠ ⊤) :
    let K := Kernel.randomMap ν F
    have : IsMarkovKernel K := Kernel.isMarkovKernel_randomMap ν hF
    ∃ π : ProbabilityMeasure S,
      (K ∘ₘ (π : Measure S) = (π : Measure S)) ∧
      (∫⁻ x, edist x o ∂(π : Measure S) ≤
        (∫⁻ ξ, edist (F (o, ξ)) o ∂(ν : Measure N)) / (1 - (q : ℝ≥0∞))) ∧
      (∀ π' : ProbabilityMeasure S,
        K ∘ₘ (π' : Measure S) = (π' : Measure S) →
        ∫⁻ x, edist x o ∂(π' : Measure S) ≠ ⊤ → π' = π) ∧
      (∀ μ : ProbabilityMeasure S,
        ∫⁻ x, edist x o ∂(μ : Measure S) ≠ ⊤ →
        (∀ n : ℕ,
          wassersteinOneEDist ((Kernel.probabilityPush K)^[n] μ : Measure S) (π : Measure S) ≤
            (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ : Measure S) (π : Measure S)) ∧
        Tendsto (fun n ↦ (Kernel.probabilityPush K)^[n] μ) atTop (𝓝 π)) := by
  intro K
  have : IsMarkovKernel K := Kernel.isMarkovKernel_randomMap ν hF
  let ρ : Measure N := (ν : Measure N)
  let P : Measure (ℕ → N) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let Z : ℕ → (ℕ → N) → S := fun n ω ↦ backwardRandomIter F o n ω
  let sh : (ℕ → N) → (ℕ → N) := fun ω k ↦ ω (k + 1)
  have hsh_mp : MeasurePreserving sh P P := measurePreserving_shift_infinitePi ρ
  have hZ_m : ∀ n, Measurable (Z n) := fun n ↦ measurable_backwardRandomIter hF o n
  let b : ℝ≥0∞ := ∫⁻ ξ, edist (F (o, ξ)) o ∂ρ
  have hcoord_mp : ∀ n : ℕ, MeasurePreserving (fun ω : ℕ → N ↦ ω n) P ρ :=
    fun n ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) n
  have hstep_int : ∀ n : ℕ, ∫⁻ ω, edist (Z (n + 1) ω) (Z n ω) ∂P ≤ (q : ℝ≥0∞) ^ n * b := fun n ↦ by
    have hm : Measurable (fun ξ : N ↦ edist (F (o, ξ)) o) := by fun_prop
    calc ∫⁻ ω, edist (Z (n + 1) ω) (Z n ω) ∂P
        ≤ ∫⁻ ω, (q : ℝ≥0∞) ^ n * edist (F (o, ω n)) o ∂P :=
            lintegral_mono (edist_backwardRandomIter_succ_le hLip o n)
      _ = (q : ℝ≥0∞) ^ n * ∫⁻ ω, edist (F (o, ω n)) o ∂P :=
            lintegral_const_mul _ (hm.comp (measurable_pi_apply n))
      _ = (q : ℝ≥0∞) ^ n * b := by
            congr 1
            rw [← lintegral_map' hm.aemeasurable (measurable_pi_apply n).aemeasurable,
              (hcoord_mp n).map_eq]
  have hq_lt1 : (q : ℝ≥0∞) < 1 := by exact_mod_cast hq
  have hsum_fin : ∫⁻ ω, (∑' n : ℕ, edist (Z (n + 1) ω) (Z n ω)) ∂P < ⊤ := by
    have hm_s : ∀ n, Measurable (fun ω ↦ edist (Z (n + 1) ω) (Z n ω)) := fun n ↦ by
      exact measurable_edist.comp ((hZ_m (n + 1)).prodMk (hZ_m n))
    rw [lintegral_tsum (fun n ↦ (hm_s n).aemeasurable)]
    calc ∑' n : ℕ, ∫⁻ ω, edist (Z (n + 1) ω) (Z n ω) ∂P
        ≤ ∑' n : ℕ, (q : ℝ≥0∞) ^ n * b := ENNReal.tsum_le_tsum hstep_int
      _ = (∑' n : ℕ, (q : ℝ≥0∞) ^ n) * b := ENNReal.tsum_mul_right
      _ = (1 - (q : ℝ≥0∞))⁻¹ * b := by rw [ENNReal.tsum_geometric]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ (lt_top_iff_ne_top.mpr hb_fin)
          exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq_lt1)
  have hsum_ae : ∀ᵐ ω ∂P, ∑' n : ℕ, edist (Z (n + 1) ω) (Z n ω) < ⊤ :=
    ae_lt_top (Measurable.tsum fun n ↦
      measurable_edist.comp ((hZ_m (n + 1)).prodMk (hZ_m n))) hsum_fin.ne
  -- Define a.e. limit `Z_inf` via Cauchy set (exact measurability!).
  let E_conv : Set (ℕ → N) := {ω | CauchySeq (fun n ↦ Z n ω)}
  have hE_conv_m : MeasurableSet E_conv := by
    have heq : E_conv = ⋂ k : ℕ, ⋃ M : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
        {ω | M ≤ i → M ≤ j → dist (Z i ω) (Z j ω) < 1 / ((k : ℝ) + 1)} := by
      ext ω; simp only [E_conv, Set.mem_ofPred_eq, Metric.cauchySeq_iff, Set.mem_iInter,
        Set.mem_iUnion]
      refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
      · obtain ⟨M, hM⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨M, fun i j hi hj ↦ hM i hi j hj⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        obtain ⟨M, hM⟩ := h k
        refine ⟨M, fun i hi j hj ↦ (hM i j hi hj).trans ?_⟩
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have := (div_lt_iff₀ hε).mp hk; linarith
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : M ≤ i ∧ M ≤ j
    · have : {ω | M ≤ i → M ≤ j → dist (Z i ω) (Z j ω) < 1 / ((k : ℝ) + 1)} =
          (fun ω ↦ dist (Z i ω) (Z j ω)) ⁻¹' Set.Iio (1 / ((k : ℝ) + 1)) := by
        ext ω; simp [hij.1, hij.2]
      rw [this]
      exact (continuous_dist.measurable.comp ((hZ_m i).prodMk (hZ_m j))) measurableSet_Iio
    · have : {ω | M ≤ i → M ≤ j → dist (Z i ω) (Z j ω) < 1 / ((k : ℝ) + 1)} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro hi hj; exact absurd ⟨hi, hj⟩ hij
      rw [this]; exact MeasurableSet.univ
  classical
  have : Nonempty S := ⟨o⟩
  let Zinf : (ℕ → N) → S := fun ω ↦ if ω ∈ E_conv then limUnder atTop (fun n ↦ Z n ω) else o
  have hZinf_m : Measurable Zinf :=
    measurable_of_tendsto_metrizable
      (f := fun n ω ↦ if ω ∈ E_conv then Z n ω else o)
      (fun n ↦ Measurable.ite hE_conv_m (hZ_m n) measurable_const)
      (tendsto_pi_nhds.mpr fun ω ↦ by
        by_cases hc : ω ∈ E_conv
        · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
          simp only [Zinf, hc, ↓reduceIte, hy.limUnder_eq]
          exact hy
        · simp only [Zinf, hc, ↓reduceIte]; exact tendsto_const_nhds)
  have hZinf_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Zinf ω)) := by
    filter_upwards [hsum_ae] with ω hω
    have hcs : CauchySeq (fun n ↦ Z n ω) := by
      refine cauchySeq_of_summable_dist ?_
      have hsumm : Summable (fun n ↦ dist (Z (n + 1) ω) (Z n ω)) := by
        refine summable_of_sum_le (fun _ ↦ dist_nonneg)
          (c := (∑' n, edist (Z (n + 1) ω) (Z n ω)).toReal) fun s ↦ ?_
        have hle : ∑ n ∈ s, edist (Z (n + 1) ω) (Z n ω) ≤ ∑' n, edist (Z (n + 1) ω) (Z n ω) :=
          ENNReal.sum_le_tsum s
        have htr := ENNReal.toReal_mono hω.ne hle
        rw [ENNReal.toReal_sum (fun n _ ↦ edist_ne_top _ _)] at htr
        simpa [dist_edist] using htr
      simpa only [dist_comm] using hsumm
    have hc : ω ∈ E_conv := hcs
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    simp only [Zinf, ite_eq_left_iff.mpr (fun h ↦ absurd hc h), hy.limUnder_eq]
    exact hy
  -- Fixed-point equation `Zinf ω = F (Zinf (sh ω), ω 0)` a.e.
  have hfp : ∀ᵐ ω ∂P, Zinf ω = F (Zinf (sh ω), ω 0) := by
    have hsh_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n (sh ω)) atTop (𝓝 (Zinf (sh ω))) :=
      hsh_mp.quasiMeasurePreserving.ae hZinf_tend
    filter_upwards [hZinf_tend, hsh_tend] with ω h1 h2
    have h1' : Tendsto (fun n ↦ Z (n + 1) ω) atTop (𝓝 (Zinf ω)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have h2' : Tendsto (fun n ↦ F (Z n (sh ω), ω 0)) atTop (𝓝 (F (Zinf (sh ω), ω 0))) :=
      ((hLip (ω 0)).continuous.tendsto _).comp h2
    exact tendsto_nhds_unique h1' h2'
  -- Independence of `Zinf ∘ sh` and `ω ↦ ω 0` gives exact invariance `K ∘ₘ π = π`.
  let π : ProbabilityMeasure S := (P.map Zinf).toProbabilityMeasure
  have h_inv : K ∘ₘ (π : Measure S) = (π : Measure S) := by
    have h_ind : P.map (fun ω ↦ (Zinf (sh ω), ω 0)) = (P.map Zinf).prod ρ := by
      have hm_pair : Measurable (fun ω : ℕ → N ↦ (Zinf (sh ω), ω 0)) :=
        (hZinf_m.comp hsh_mp.measurable).prodMk (measurable_pi_apply 0)
      have : IsProbabilityMeasure (P.map (fun ω ↦ (Zinf (sh ω), ω 0))) :=
        ⟨by rw [Measure.map_apply hm_pair MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
      rw [Measure.map_apply hm_pair (hU.prod hV), Measure.map_apply hZinf_m hU]
      have h_sh_eq : P (Zinf ⁻¹' U) = P ((Zinf ∘ sh) ⁻¹' U) := by
        conv_lhs => rw [← hsh_mp.map_eq]
        rw [Measure.map_apply hsh_mp.measurable (hZinf_m hU)]
        rfl
      rw [h_sh_eq]
      -- Use `iIndepFun` of coordinates on `Measure.infinitePi`.
      have h_ind_fun : IndepFun (fun ω : ℕ → N ↦ Zinf (sh ω)) (fun ω : ℕ → N ↦ ω 0) P := by
        have h_iInd : iIndepFun (fun n (ω : ℕ → N) ↦ ω n) P :=
          (iIndepFun_iff_map_fun_eq_infinitePi_map₀ (X := fun n (ω : ℕ → N) ↦ ω n)
            measurable_id.aemeasurable).mpr (by
              simp_rw [(hcoord_mp _).map_eq]
              exact Measure.map_id)
        have h_disj : Disjoint (Set.Ici (1 : ℕ)) ({0} : Set ℕ) := by
          rw [Set.disjoint_left]; intro k hk hk0
          simp only [Set.mem_singleton_iff] at hk0; subst hk0; exact absurd hk (by decide)
        have h_sub := ProbabilityTheory.indep_iSup_of_disjoint
          (fun n ↦ (measurable_pi_apply n).comap_le) h_iInd h_disj
        have hm_sh : Measurable[⨆ k ∈ Set.Ici (1 : ℕ),
            MeasurableSpace.comap (fun ω : ℕ → N ↦ ω k) inferInstance] sh := by
          rw [measurable_iff_comap_le, show MeasurableSpace.pi =
            ⨆ k : ℕ, MeasurableSpace.comap (fun ω : ℕ → N ↦ ω k) inferInstance from rfl,
            MeasurableSpace.comap_iSup]
          refine iSup_le fun k ↦ ?_
          rw [MeasurableSpace.comap_comp]
          exact le_biSup (fun j ↦ MeasurableSpace.comap (fun ω : ℕ → N ↦ ω j) inferInstance)
            (Nat.succ_pos k)
        have hm_z : Measurable[⨆ k ∈ Set.Ici (1 : ℕ),
            MeasurableSpace.comap (fun ω : ℕ → N ↦ ω k) inferInstance] (Zinf ∘ sh) :=
          hZinf_m.comp hm_sh
        have hm_0 : Measurable[⨆ k ∈ ({0} : Set ℕ),
            MeasurableSpace.comap (fun ω : ℕ → N ↦ ω k) inferInstance] (fun ω : ℕ → N ↦ ω 0) :=
          measurable_iff_comap_le.mpr (le_biSup
            (fun j ↦ MeasurableSpace.comap (fun ω : ℕ → N ↦ ω j) inferInstance) rfl)
        exact indep_of_indep_of_le_left
          (indep_of_indep_of_le_right h_sub (measurable_iff_comap_le.mp hm_0))
          (measurable_iff_comap_le.mp hm_z)
      have h_mul := h_ind_fun.measure_inter_preimage_eq_mul U V hU hV
      have h_eval0 : P ((fun ω : ℕ → N ↦ ω 0) ⁻¹' V) = ρ V := by
        rw [← (hcoord_mp 0).map_eq, Measure.map_apply (measurable_pi_apply 0) hV]
      have hpre : (fun ω ↦ (Zinf (sh ω), ω 0)) ⁻¹' (U ×ˢ V) =
          (fun ω ↦ Zinf (sh ω)) ⁻¹' U ∩ (fun ω ↦ ω 0) ⁻¹' V := rfl
      rw [hpre, h_mul, h_eval0]; rfl
    calc K ∘ₘ (π : Measure S)
        = ((P.map Zinf).prod ρ).map F := by
            ext A hA
            rw [Measure.bind_apply hA K.aemeasurable, Measure.map_apply hF hA,
              Measure.prod_apply (hF hA)]
            refine lintegral_congr fun x ↦ ?_
            rw [Kernel.randomMap_apply ν hF x]
            exact Measure.map_apply (hF.comp measurable_prodMk_left) hA
      _ = (P.map (fun ω ↦ (Zinf (sh ω), ω 0))).map F := by rw [h_ind]
      _ = P.map (fun ω ↦ F (Zinf (sh ω), ω 0)) :=
            Measure.map_map hF ((hZinf_m.comp hsh_mp.measurable).prodMk (measurable_pi_apply 0))
      _ = P.map Zinf := Measure.map_congr (hfp.mono fun _ h ↦ h.symm)
      _ = (π : Measure S) := rfl
  -- Moment bound via Fatou / triangle inequality.
  have h_mom : ∫⁻ x, edist x o ∂(π : Measure S) ≤ b / (1 - (q : ℝ≥0∞)) := by
    have h_zn_le : ∀ n : ℕ, ∫⁻ ω, edist (Z n ω) o ∂P ≤ b / (1 - (q : ℝ≥0∞)) := fun n ↦ by
      have htri : ∀ ω, edist (Z n ω) o ≤ ∑ k ∈ Finset.range n, edist (Z (k + 1) ω) (Z k ω) := by
        intro ω; induction n with
        | zero => simp [Z, backwardRandomIter]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          exact (edist_triangle _ (Z m ω) _).trans (by rw [add_comm]; exact add_le_add ih le_rfl)
      calc ∫⁻ ω, edist (Z n ω) o ∂P
          ≤ ∫⁻ ω, ∑ k ∈ Finset.range n, edist (Z (k + 1) ω) (Z k ω) ∂P := lintegral_mono htri
        _ = ∑ k ∈ Finset.range n, ∫⁻ ω, edist (Z (k + 1) ω) (Z k ω) ∂P :=
              lintegral_finsetSum _ fun k _ ↦
                measurable_edist.comp ((hZ_m (k + 1)).prodMk (hZ_m k))
        _ ≤ ∑ k ∈ Finset.range n, (q : ℝ≥0∞) ^ k * b := Finset.sum_le_sum fun k _ ↦ hstep_int k
        _ ≤ ∑' k : ℕ, (q : ℝ≥0∞) ^ k * b := ENNReal.sum_le_tsum _
        _ = (∑' k : ℕ, (q : ℝ≥0∞) ^ k) * b := ENNReal.tsum_mul_right
        _ = b / (1 - (q : ℝ≥0∞)) := by rw [ENNReal.tsum_geometric, div_eq_mul_inv, mul_comm]
    rw [show (π : Measure S) = P.map Zinf from rfl,
      lintegral_map' (f := fun x ↦ edist x o) (by fun_prop) hZinf_m.aemeasurable]
    have h_lim : ∀ᵐ ω ∂P, edist (Zinf ω) o = liminf (fun n ↦ edist (Z n ω) o) atTop := by
      filter_upwards [hZinf_tend] with ω hω
      exact ((continuous_edist.tendsto _).comp (hω.prodMk_nhds tendsto_const_nhds)).liminf_eq.symm
    calc ∫⁻ ω, edist (Zinf ω) o ∂P
        = ∫⁻ ω, liminf (fun n ↦ edist (Z n ω) o) atTop ∂P := lintegral_congr_ae h_lim
      _ ≤ liminf (fun n ↦ ∫⁻ ω, edist (Z n ω) o ∂P) atTop :=
            lintegral_liminf_le fun n ↦ measurable_edist.comp ((hZ_m n).prodMk measurable_const)
      _ ≤ b / (1 - (q : ℝ≥0∞)) := liminf_le_of_frequently_le' (Frequently.of_forall h_zn_le)
  -- Helper: `W₁` iteration bound + finite-moment finiteness.
  have h_iter : ∀ (μ₁ μ₂ : ProbabilityMeasure S) (n : ℕ),
      wassersteinOneEDist ((Kernel.probabilityPush K)^[n] μ₁ : Measure S)
        ((Kernel.probabilityPush K)^[n] μ₂ : Measure S) ≤
        (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ₁ : Measure S) (μ₂ : Measure S) :=
    fun μ₁ μ₂ n ↦ Kernel.randomMap_wasserstein_iterate_bound ν hF q hLip μ₁ μ₂ n
  have h_w1_fin : ∀ (μ₁ μ₂ : ProbabilityMeasure S),
      ∫⁻ x, edist x o ∂(μ₁ : Measure S) ≠ ⊤ →
      ∫⁻ x, edist x o ∂(μ₂ : Measure S) ≠ ⊤ →
      wassersteinOneEDist (μ₁ : Measure S) (μ₂ : Measure S) ≠ ⊤ := fun μ₁ μ₂ h1 h2 ↦ by
    have hle : wassersteinOneEDist (μ₁ : Measure S) (μ₂ : Measure S) ≤
        (∫⁻ x, edist x o ∂(μ₁ : Measure S)) + (∫⁻ x, edist x o ∂(μ₂ : Measure S)) := by
      refine (wassersteinOneEDist_le_lintegral (isCoupling_prod _ _)).trans ?_
      calc ∫⁻ p, edist p.1 p.2 ∂((μ₁ : Measure S).prod (μ₂ : Measure S))
          ≤ ∫⁻ p, (edist p.1 o + edist o p.2) ∂((μ₁ : Measure S).prod (μ₂ : Measure S)) :=
              lintegral_mono fun p ↦ edist_triangle _ o _
        _ = (∫⁻ p, edist p.1 o ∂((μ₁ : Measure S).prod (μ₂ : Measure S))) +
            (∫⁻ p, edist o p.2 ∂((μ₁ : Measure S).prod (μ₂ : Measure S))) :=
              lintegral_add_left (by fun_prop) _
        _ = (∫⁻ x, edist x o ∂(μ₁ : Measure S)) + (∫⁻ x, edist x o ∂(μ₂ : Measure S)) := by
              rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
              simp_rw [lintegral_const, measure_univ, mul_one, edist_comm o]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle
  have h_π_mom_fin : ∫⁻ x, edist x o ∂(π : Measure S) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top hb_fin (tsub_pos_of_lt hq_lt1).ne') h_mom
  have h_fix_π : ∀ n : ℕ, (Kernel.probabilityPush K)^[n] π = π := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ih]
      exact ProbabilityMeasure.toMeasure_injective h_inv
  refine ⟨π, h_inv, h_mom, fun π' hinv' hmom' ↦ ?_, fun μ hμ_fin ↦ ?_⟩
  · have h_fix' : ∀ n : ℕ, (Kernel.probabilityPush K)^[n] π' = π' := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ih]; exact ProbabilityMeasure.toMeasure_injective hinv'
    have h0 : Tendsto (fun n : ℕ ↦ (q : ℝ≥0∞) ^ n *
        wassersteinOneEDist (π' : Measure S) (π : Measure S)) atTop (𝓝 0) := by
      have h_pow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt1
      have h_mul := ENNReal.Tendsto.mul_const h_pow (Or.inr (h_w1_fin π' π hmom' h_π_mom_fin))
      simpa [zero_mul] using h_mul
    have h_eq0 : wassersteinOneEDist (π' : Measure S) (π : Measure S) = 0 :=
      le_antisymm (ge_of_tendsto' h0 fun n ↦ by
        simpa [h_fix' n, h_fix_π n] using h_iter π' π n) bot_le
    exact (ProbabilityMeasure.wassersteinOneEDist_eq_zero_iff π' π).mp h_eq0
  · have h_bound : ∀ n : ℕ,
        wassersteinOneEDist ((Kernel.probabilityPush K)^[n] μ : Measure S) (π : Measure S) ≤
          (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ : Measure S) (π : Measure S) := fun n ↦ by
      simpa [h_fix_π n] using h_iter μ π n
    refine ⟨h_bound, ?_⟩
    have h0 : Tendsto (fun n : ℕ ↦ (q : ℝ≥0∞) ^ n *
        wassersteinOneEDist (μ : Measure S) (π : Measure S)) atTop (𝓝 0) := by
      have h_pow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt1
      have h_mul := ENNReal.Tendsto.mul_const h_pow (Or.inr (h_w1_fin μ π hμ_fin h_π_mom_fin))
      simpa [zero_mul] using h_mul
    exact ProbabilityMeasure.tendsto_of_wassersteinOneEDist
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) h_bound)

end NonproperRandomMap

section HarrisWasserstein

variable {S : Type*} [MeasurableSpace S]

/-- Hairer–Mattingly weighted extended metric `d_β(x, y) := if x = y then 0 else 2 + β (V x + V y)`.
Requires no topology on `S`. -/
noncomputable def hmEDist (V : S → ℝ≥0) (β : ℝ≥0) (x y : S) : ℝ≥0∞ :=
  by classical exact if x = y then 0 else 2 + (β : ℝ≥0∞) * ((V x : ℝ≥0∞) + (V y : ℝ≥0∞))

/-- Weighted Wasserstein-1 transport distance associated with `hmEDist V β`. -/
noncomputable def hmWassersteinEDist (V : S → ℝ≥0) (β : ℝ≥0) (μ ν : Measure S) : ℝ≥0∞ :=
  ⨅ (π : Measure (S × S)) (_ : IsCoupling π μ ν), ∫⁻ p, hmEDist V β p.1 p.2 ∂π

omit [MeasurableSpace S] in
@[folklore, nolint taxonomy]
lemma hmEDist_comm (V : S → ℝ≥0) (β : ℝ≥0) (x y : S) :
    hmEDist V β x y = hmEDist V β y x := by
  classical
  unfold hmEDist
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun hy ↦ h hy.symm
    simp [h, h', add_comm]

omit [MeasurableSpace S] in
@[folklore, nolint taxonomy]
lemma hmEDist_self (V : S → ℝ≥0) (β : ℝ≥0) (x : S) : hmEDist V β x x = 0 := by
  classical simp [hmEDist]

@[folklore, nolint taxonomy]
lemma hmEDist_measurable (V : S → ℝ≥0) (hV : Measurable V) (β : ℝ≥0)
    (hdiag : MeasurableSet (Set.diagonal S)) :
    Measurable (fun p : S × S ↦ hmEDist V β p.1 p.2) := by
  have heq : (fun p : S × S ↦ hmEDist V β p.1 p.2) =
      (Set.diagonal S)ᶜ.indicator
        (fun p ↦ (2 : ℝ≥0∞) + (β : ℝ≥0∞) * ((V p.1 : ℝ≥0∞) + (V p.2 : ℝ≥0∞))) := by
    ext ⟨x, y⟩; classical
    by_cases h : x = y <;> simp [hmEDist, Set.diagonal, h]
  rw [heq]
  exact Measurable.indicator (by fun_prop) hdiag.compl

/-- Pointwise Hairer–Mattingly contraction for the maximal coupling kernel row
`maximalPairCouplingKernel K (x, y)`. -/
@[folklore, nolint taxonomy]
lemma lintegral_hmEDist_maximalPairCouplingKernel_le
    [MeasurableSpace.CountablyGenerated S]
    (hdiag : MeasurableSet (Set.diagonal S))
    {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V)
    {γ B R α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB0 : 0 ≤ B)
    (hR_gt : 2 * B / (1 - γ) < R) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdrift : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      ENNReal.ofReal γ * (V x : ℝ≥0∞) + ENNReal.ofReal B)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hmin : ∀ x : S, (V x : ℝ) ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal α * ν A ≤ K x A)
    (p : Kernel.HMParams γ B R α) (x y : S) :
    ∫⁻ q, hmEDist V (Real.toNNReal p.β) q.1 q.2 ∂maximalPairCouplingKernel K (x, y) ≤
      ENNReal.ofReal p.r * hmEDist V (Real.toNNReal p.β) x y := by
  classical
  have _ : γ < 1 := hγ1
  have _ : 2 * B / (1 - γ) < R := hR_gt
  let C := maximalPairCouplingKernel K (x, y)
  let βnn : ℝ≥0 := Real.toNNReal p.β
  have hβ_eq : (βnn : ℝ≥0∞) = ENNReal.ofReal p.β := by
    simp [βnn, ENNReal.ofReal]
  by_cases hxy : x = y
  · subst hxy
    have hoff0 : C {q : S × S | q.1 ≠ q.2} = 0 := by
      rw [maximalPairCouplingKernel_offdiag_eq_tvEDist K hdiag (x, x), tvEDist_self]
    have hzero : ∫⁻ q, hmEDist V βnn q.1 q.2 ∂C = 0 := by
      refine lintegral_eq_zero_iff (hmEDist_measurable V hV βnn hdiag) |>.mpr ?_
      have hsub : {q : S × S | hmEDist V βnn q.1 q.2 ≠ 0} ⊆ {q : S × S | q.1 ≠ q.2} := by
        intro q hq heq; exact hq (by simp [hmEDist, heq])
      exact measure_mono_null hsub hoff0
    change ∫⁻ q, hmEDist V βnn q.1 q.2 ∂C ≤ ENNReal.ofReal p.r * hmEDist V βnn x x
    rw [hzero, hmEDist_self, mul_zero]
  · have hc := isCoupling_maximalPairCouplingKernel K (x, y)
    have hoff_m : MeasurableSet {q : S × S | q.1 ≠ q.2} := by
      have : {q : S × S | q.1 ≠ q.2} = (Set.diagonal S)ᶜ := by ext ⟨a, b⟩; simp [Set.diagonal]
      rw [this]; exact hdiag.compl
    have h_ind : ∀ q : S × S, hmEDist V βnn q.1 q.2 ≤
        ({r : S × S | r.1 ≠ r.2}).indicator (fun _ ↦ (2 : ℝ≥0∞)) q +
        (βnn : ℝ≥0∞) * ((V q.1 : ℝ≥0∞) + (V q.2 : ℝ≥0∞)) := fun ⟨a, b⟩ ↦ by
      by_cases hab : a = b
      · subst hab; simp [hmEDist]
      · simp [hmEDist, hab]
    have h_fst_int : ∫⁻ q, (V q.1 : ℝ≥0∞) ∂C = ∫⁻ a, (V a : ℝ≥0∞) ∂K x := by
      rw [← hc.map_fst, lintegral_map' (by fun_prop) measurable_fst.aemeasurable]
    have h_snd_int : ∫⁻ q, (V q.2 : ℝ≥0∞) ∂C = ∫⁻ b, (V b : ℝ≥0∞) ∂K y := by
      rw [← hc.map_snd, lintegral_map' (by fun_prop) measurable_snd.aemeasurable]
    have h_main : ∫⁻ q, hmEDist V βnn q.1 q.2 ∂C ≤
        2 * tvEDist (K x) (K y) +
        ENNReal.ofReal p.β * (∫⁻ a, (V a : ℝ≥0∞) ∂K x + ∫⁻ b, (V b : ℝ≥0∞) ∂K y) := by
      calc ∫⁻ q, hmEDist V βnn q.1 q.2 ∂C
          ≤ ∫⁻ q, (({r : S × S | r.1 ≠ r.2}).indicator (fun _ ↦ (2 : ℝ≥0∞)) q +
              (βnn : ℝ≥0∞) * ((V q.1 : ℝ≥0∞) + (V q.2 : ℝ≥0∞))) ∂C := lintegral_mono h_ind
        _ = (∫⁻ q, ({r : S × S | r.1 ≠ r.2}).indicator (fun _ ↦ (2 : ℝ≥0∞)) q ∂C) +
            (βnn : ℝ≥0∞) * ((∫⁻ q, (V q.1 : ℝ≥0∞) ∂C) + (∫⁻ q, (V q.2 : ℝ≥0∞) ∂C)) := by
              rw [lintegral_add_left (measurable_const.indicator hoff_m),
                lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
        _ = 2 * tvEDist (K x) (K y) +
            ENNReal.ofReal p.β * (∫⁻ a, (V a : ℝ≥0∞) ∂K x + ∫⁻ b, (V b : ℝ≥0∞) ∂K y) := by
              rw [lintegral_indicator hoff_m, lintegral_const, Measure.restrict_apply_univ,
                maximalPairCouplingKernel_offdiag_eq_tvEDist K hdiag (x, y), h_fst_int, h_snd_int,
                hβ_eq]
    have h_drift_sum : ∫⁻ a, (V a : ℝ≥0∞) ∂K x + ∫⁻ b, (V b : ℝ≥0∞) ∂K y ≤
        ENNReal.ofReal (γ * ((V x : ℝ) + (V y : ℝ)) + 2 * B) := by
      calc ∫⁻ a, (V a : ℝ≥0∞) ∂K x + ∫⁻ b, (V b : ℝ≥0∞) ∂K y
          ≤ (ENNReal.ofReal γ * (V x : ℝ≥0∞) + ENNReal.ofReal B) +
            (ENNReal.ofReal γ * (V y : ℝ≥0∞) + ENNReal.ofReal B) :=
              add_le_add (hdrift x) (hdrift y)
        _ = ENNReal.ofReal (γ * ((V x : ℝ) + (V y : ℝ)) + 2 * B) := by
              rw [← ENNReal.ofReal_coe_nnreal (p := V x), ← ENNReal.ofReal_coe_nnreal (p := V y),
                ← ENNReal.ofReal_mul hγ0, ← ENNReal.ofReal_mul hγ0,
                ← ENNReal.ofReal_add (mul_nonneg hγ0 (V x).coe_nonneg) hB0,
                ← ENNReal.ofReal_add (mul_nonneg hγ0 (V y).coe_nonneg) hB0,
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
    have h_tv_small : (V x : ℝ) + (V y : ℝ) ≤ R →
        tvEDist (K x) (K y) ≤ ENNReal.ofReal (1 - α) := fun hsum ↦ by
      have hxR : (V x : ℝ) ≤ R := by linarith [(V y).coe_nonneg]
      have hyR : (V y : ℝ) ≤ R := by linarith [(V x).coe_nonneg]
      refine iSup₂_le fun A hA ↦ ?_
      have h1 : ENNReal.ofReal α * ν A ≤ K x A := hmin x hxR A hA
      have h2 : ENNReal.ofReal α * ν A ≤ K y A := hmin y hyR A hA
      have h_le : K x A - K y A ≤ ENNReal.ofReal (1 - α) := by
        calc K x A - K y A
            = (K x A - ENNReal.ofReal α * ν A) - (K y A - ENNReal.ofReal α * ν A) := by
                rw [tsub_tsub_tsub_cancel_right h2]
          _ ≤ K x A - ENNReal.ofReal α * ν A := tsub_le_self
          _ ≤ 1 - ENNReal.ofReal α := by
                calc K x A - ENNReal.ofReal α * ν A
                    ≤ (K x A - ENNReal.ofReal α * ν A) + (K x Aᶜ - ENNReal.ofReal α * ν Aᶜ) :=
                        le_add_of_nonneg_right bot_le
                  _ = (K x A + K x Aᶜ) - ENNReal.ofReal α * (ν A + ν Aᶜ) := by
                        rw [mul_add]
                        have hsub_add : ∀ a b c d : ℝ≥0∞, b ≤ a → d ≤ c → b ≠ ⊤ → d ≠ ⊤ →
                            (a - b) + (c - d) = (a + c) - (b + d) := fun a b c d h1 h2 hb hd ↦
                          (ENNReal.sub_eq_of_eq_add (ENNReal.add_ne_top.mpr ⟨hb, hd⟩) (by
                            calc a + c = (a - b + b) + (c - d + d) := by
                                  rw [tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
                              _ = (a - b) + (c - d) + (b + d) := by ac_rfl)).symm
                        exact hsub_add _ _ _ _ (hmin x hxR A hA) (hmin x hxR Aᶜ hA.compl)
                          (ne_top_of_le_ne_top (measure_ne_top (K x) A) (hmin x hxR A hA))
                          (ne_top_of_le_ne_top (measure_ne_top (K x) Aᶜ) (hmin x hxR Aᶜ hA.compl))
                  _ = 1 - ENNReal.ofReal α := by
                        rw [measure_add_measure_compl hA, measure_add_measure_compl hA,
                          measure_univ, measure_univ, mul_one]
          _ = ENNReal.ofReal (1 - α) := by
                rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hα0.le]
      by_cases hnn : 0 ≤ (K x).real A - (K y).real A
      · have hsub_eq : ENNReal.ofReal ((K x).real A - (K y).real A) = K x A - K y A := by
          rw [measureReal_def, measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [hsub_eq]; exact h_le
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hnn)]; exact bot_le
    -- Split by `V x + V y ≤ R` vs `R < V x + V y`.
    have h_rhs_eq : ENNReal.ofReal p.r * hmEDist V βnn x y =
        ENNReal.ofReal (p.r * (2 + p.β * ((V x : ℝ) + (V y : ℝ)))) := by
      simp only [hmEDist, hxy, ite_false, hβ_eq]
      rw [← ENNReal.ofReal_coe_nnreal (p := V x), ← ENNReal.ofReal_coe_nnreal (p := V y),
        ← ENNReal.ofReal_add (V x).coe_nonneg (V y).coe_nonneg,
        ← ENNReal.ofReal_mul p.β_pos.le,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2)
          (mul_nonneg p.β_pos.le (add_nonneg (V x).coe_nonneg (V y).coe_nonneg)),
        ← ENNReal.ofReal_mul p.r_nonneg]
    rw [h_rhs_eq]
    by_cases hsmall : (V x : ℝ) + (V y : ℝ) ≤ R
    · calc ∫⁻ q, hmEDist V βnn q.1 q.2 ∂C
          ≤ 2 * ENNReal.ofReal (1 - α) +
              ENNReal.ofReal p.β * ENNReal.ofReal (γ * ((V x : ℝ) + (V y : ℝ)) + 2 * B) :=
              h_main.trans (add_le_add (mul_le_mul_right (h_tv_small hsmall) 2)
                (mul_le_mul_right h_drift_sum _))
        _ = ENNReal.ofReal (2 * (1 - α) + p.β * (γ * ((V x : ℝ) + (V y : ℝ)) + 2 * B)) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← ENNReal.ofReal_mul p.β_pos.le,
                ← ENNReal.ofReal_add (by linarith)
                  (mul_nonneg p.β_pos.le (by positivity))]
        _ ≤ ENNReal.ofReal (p.r * (2 + p.β * ((V x : ℝ) + (V y : ℝ)))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hs := p.small_bound ((V x : ℝ) + (V y : ℝ)) (by positivity)
              linarith
    · have hlarge : R < (V x : ℝ) + (V y : ℝ) := lt_of_not_ge hsmall
      calc ∫⁻ q, hmEDist V βnn q.1 q.2 ∂C
          ≤ 2 * 1 +
              ENNReal.ofReal p.β * ENNReal.ofReal (γ * ((V x : ℝ) + (V y : ℝ)) + 2 * B) :=
              h_main.trans (add_le_add (mul_le_mul_right (tvEDist_le_one _ _) 2)
                (mul_le_mul_right h_drift_sum _))
        _ = ENNReal.ofReal (2 + p.β * (γ * ((V x : ℝ) + (V y : ℝ)) + 2 * B)) := by
              rw [mul_one, ← ENNReal.ofReal_mul p.β_pos.le,
                show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2)
                  (mul_nonneg p.β_pos.le (by positivity))]
        _ ≤ ENNReal.ofReal (p.r * (2 + p.β * ((V x : ℝ) + (V y : ℝ)))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hl := p.large_bound ((V x : ℝ) + (V y : ℝ)) hlarge.le
              linarith

/-- **One-step weighted Harris Wasserstein-1 contraction (`4.11`).** -/
@[folklore, nolint taxonomy]
theorem harris_wasserstein_comp_le
    [MeasurableSpace.CountablyGenerated S]
    (hdiag : MeasurableSet (Set.diagonal S))
    {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V)
    {γ B R α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB0 : 0 ≤ B)
    (hR_gt : 2 * B / (1 - γ) < R) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdrift : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      ENNReal.ofReal γ * (V x : ℝ≥0∞) + ENNReal.ofReal B)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hmin : ∀ x : S, (V x : ℝ) ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal α * ν A ≤ K x A)
    (p : Kernel.HMParams γ B R α) (μ₁ μ₂ : Measure S)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    hmWassersteinEDist V (Real.toNNReal p.β) (K ∘ₘ μ₁) (K ∘ₘ μ₂) ≤
      ENNReal.ofReal p.r * hmWassersteinEDist V (Real.toNNReal p.β) μ₁ μ₂ := by
  let βnn : ℝ≥0 := Real.toNNReal p.β
  let C := maximalPairCouplingKernel K
  have hstep : ∀ (π : Measure (S × S)), IsCoupling π μ₁ μ₂ →
      hmWassersteinEDist V βnn (K ∘ₘ μ₁) (K ∘ₘ μ₂) ≤
        ENNReal.ofReal p.r * ∫⁻ q, hmEDist V βnn q.1 q.2 ∂π := fun π hπ ↦ by
    have hc' : IsCoupling (C ∘ₘ π) (K ∘ₘ μ₁) (K ∘ₘ μ₂) :=
      hπ.comp_kernel K K C (isCoupling_maximalPairCouplingKernel K)
    calc hmWassersteinEDist V βnn (K ∘ₘ μ₁) (K ∘ₘ μ₂)
        ≤ ∫⁻ q, hmEDist V βnn q.1 q.2 ∂(C ∘ₘ π) := iInf₂_le (C ∘ₘ π) hc'
      _ = ∫⁻ z, (∫⁻ q, hmEDist V βnn q.1 q.2 ∂C z) ∂π :=
            Measure.lintegral_bind C.aemeasurable (hmEDist_measurable V hV βnn hdiag).aemeasurable
      _ ≤ ∫⁻ z, ENNReal.ofReal p.r * hmEDist V βnn z.1 z.2 ∂π :=
            lintegral_mono fun ⟨x, y⟩ ↦ lintegral_hmEDist_maximalPairCouplingKernel_le
              hdiag hV hγ0 hγ1 hB0 hR_gt hα0 hα1 hdrift ν hmin p x y
      _ = ENNReal.ofReal p.r * ∫⁻ z, hmEDist V βnn z.1 z.2 ∂π :=
            lintegral_const_mul _ (hmEDist_measurable V hV βnn hdiag)
  by_cases hρ0 : ENNReal.ofReal p.r = 0
  · rw [hρ0, zero_mul]
    have h0 := hstep (μ₁.prod μ₂) (isCoupling_prod μ₁ μ₂)
    rw [hρ0, zero_mul] at h0
    exact h0
  · conv_rhs => rw [hmWassersteinEDist, ENNReal.mul_iInf_of_ne hρ0 ENNReal.ofReal_ne_top]
    refine le_iInf fun π ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hρ0 ENNReal.ofReal_ne_top]
    exact le_iInf (hstep π)

/-- **Noncontractive Hairer–Mattingly weak Harris Wasserstein mixing (`4.11`):**
On any nonempty countably generated measurable space with measurable diagonal (NO topology, NO
Feller continuity, NO contractivity assumed), drift + small-set minorization constructs the unique
invariant probability law `π` and proves geometric contraction of `hmWassersteinEDist V β` for
every initial probability measure `μ`.

Adapted from [hairer2011]: differs from the source theorem by proving the weighted transport
contraction directly via the measurable Radon–Nikodym `maximalPairCouplingKernel` and connecting
it to `exists_unique_invariant_of_drift_minorization`. -/
@[main_result, cite hairer2011 "Weak Harris weighted Wasserstein mixing" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "geometric")]
theorem harris_wasserstein_mixing
    [Nonempty S] [MeasurableSpace.CountablyGenerated S]
    (hdiag : MeasurableSet (Set.diagonal S))
    {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V)
    {γ B R α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB0 : 0 ≤ B)
    (hR_gt : 2 * B / (1 - γ) < R) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdrift : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      ENNReal.ofReal γ * (V x : ℝ≥0∞) + ENNReal.ofReal B)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hmin : ∀ x : S, (V x : ℝ) ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal α * ν A ≤ K x A) :
    ∃ (π : ProbabilityMeasure S) (β : ℝ≥0) (ρ : ℝ),
      0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (K ∘ₘ (π : Measure S) = (π : Measure S)) ∧
      (∫⁻ x, (V x : ℝ≥0∞) ∂(π : Measure S) ≤ ENNReal.ofReal (B / (1 - γ))) ∧
      (∀ (μ : ProbabilityMeasure S) (n : ℕ),
        hmWassersteinEDist V β ((Kernel.probabilityPush K)^[n] μ : Measure S) (π : Measure S) ≤
          (ENNReal.ofReal ρ) ^ n * hmWassersteinEDist V β (μ : Measure S) (π : Measure S)) := by
  have hR_mul : 2 * B < (1 - γ) * R := by
    have h := (div_lt_iff₀ (sub_pos.mpr hγ1)).mp hR_gt
    linarith
  obtain ⟨p⟩ := Kernel.exists_hmParams hγ0 hγ1 hB0 hα0 hα1 hR_mul
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ 2 * B / (1 - γ) := div_nonneg (by positivity) (sub_pos.mpr hγ1).le
    linarith
  let γnn : ℝ≥0 := Real.toNNReal γ
  let Bnn : ℝ≥0 := Real.toNNReal B
  let Rnn : ℝ≥0 := Real.toNNReal R
  let αnn : ℝ≥0 := Real.toNNReal α
  have hγ_coe : (γnn : ℝ) = γ := Real.coe_toNNReal γ hγ0
  have hB_coe : (Bnn : ℝ) = B := Real.coe_toNNReal B hB0
  have hR_coe : (Rnn : ℝ) = R := Real.coe_toNNReal R hR_nonneg
  have hα_coe : (αnn : ℝ) = α := Real.coe_toNNReal α hα0.le
  obtain ⟨πm, hπprob, hinv, hmom_nn, -, -, -⟩ :=
    Kernel.exists_unique_invariant_of_drift_minorization K hV
      (γ := γnn) (B := Bnn) (R := Rnn) (α := αnn)
      (show γnn < 1 by exact_mod_cast (by rwa [hγ_coe] : (γnn : ℝ) < 1))
      (fun x ↦ by
        simpa only [γnn, Bnn, ENNReal.ofReal] using hdrift x)
      (ν := ν) (show 0 < αnn by exact_mod_cast (by rwa [hα_coe] : (0 : ℝ) < αnn))
      (show αnn ≤ 1 by exact_mod_cast (by rwa [hα_coe] : (αnn : ℝ) ≤ 1))
      (by rwa [hB_coe, hγ_coe, hR_coe])
      (fun x hx ↦ Measure.le_iff.mpr fun A hA ↦ by
        have hxR : (V x : ℝ) ≤ R := by rwa [← hR_coe]
        simpa only [Measure.smul_apply, smul_eq_mul, αnn, ENNReal.ofReal] using hmin x hxR A hA)
  have : IsProbabilityMeasure πm := hπprob
  let π : ProbabilityMeasure S := πm.toProbabilityMeasure
  have hmom : ∫⁻ x, (V x : ℝ≥0∞) ∂(π : Measure S) ≤ ENNReal.ofReal (B / (1 - γ)) := by
    refine hmom_nn.trans_eq ?_
    rw [show ((Bnn / (1 - γnn) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((Bnn / (1 - γnn) : ℝ≥0) : ℝ) from
      (ENNReal.ofReal_coe_nnreal).symm]
    congr 1
    have hγnn_le1 : γnn ≤ 1 := by exact_mod_cast (by rw [hγ_coe]; exact hγ1.le : (γnn : ℝ) ≤ 1)
    rw [NNReal.coe_div, NNReal.coe_sub hγnn_le1, NNReal.coe_one, hB_coe, hγ_coe]
  refine ⟨π, Real.toNNReal p.β, p.r, Real.toNNReal_pos.mpr p.β_pos, p.r_nonneg, p.r_lt_one,
    hinv, hmom, fun μ n ↦ ?_⟩
  have hfix : ∀ k : ℕ, (Kernel.probabilityPush K)^[k] π = π := fun k ↦ by
    induction k with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ih]; exact ProbabilityMeasure.toMeasure_injective hinv
  have h_it : ∀ k : ℕ,
      hmWassersteinEDist V (Real.toNNReal p.β)
        ((Kernel.probabilityPush K)^[k] μ : Measure S)
        ((Kernel.probabilityPush K)^[k] π : Measure S) ≤
      (ENNReal.ofReal p.r) ^ k *
        hmWassersteinEDist V (Real.toNNReal p.β) (μ : Measure S) (π : Measure S) := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
      exact (harris_wasserstein_comp_le hdiag hV hγ0 hγ1 hB0 hR_gt hα0 hα1 hdrift ν hmin p _ _)
        |>.trans (mul_le_mul_right ih _)
  simpa [hfix n] using h_it n

/-- **Noncontractive ordinary `W₁` geometric mixing on bounded metric spaces (`4.11`):**
If `dist x y ≤ D` everywhere, then `hmWassersteinEDist` dominates `(2 / D) * wassersteinOneEDist`,
yielding geometric `W₁` mixing for noncontractive Harris chains.

Adapted from [hairer2011]: differs from the source weighted mixing theorem by bounding the
ordinary metric `edist` by `(D / 2) * hmEDist`. -/
@[cite hairer2011 "Weak Harris mixing on bounded metric spaces" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "geometric")]
theorem harris_bounded_metric_wasserstein_mixing
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E]
    {D : ℝ≥0} (hD : ∀ x y : E, dist x y ≤ D)
    {K : Kernel E E} [IsMarkovKernel K]
    {V : E → ℝ≥0} (hV : Measurable V)
    {γ B R α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB0 : 0 ≤ B)
    (hR_gt : 2 * B / (1 - γ) < R) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdrift : ∀ x : E, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      ENNReal.ofReal γ * (V x : ℝ≥0∞) + ENNReal.ofReal B)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hmin : ∀ x : E, (V x : ℝ) ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal α * ν A ≤ K x A) :
    ∃ (π : ProbabilityMeasure E) (β : ℝ≥0) (ρ : ℝ),
      0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (K ∘ₘ (π : Measure E) = (π : Measure E)) ∧
      (∀ (μ : ProbabilityMeasure E) (n : ℕ),
        wassersteinOneEDist ((Kernel.probabilityPush K)^[n] μ : Measure E) (π : Measure E) ≤
          ((D : ℝ≥0∞) / 2) * (ENNReal.ofReal ρ) ^ n *
            hmWassersteinEDist V β (μ : Measure E) (π : Measure E)) := by
  have hdiag : MeasurableSet (Set.diagonal E) := isClosed_diagonal.measurableSet
  obtain ⟨π, β, ρ, hβ, hρ0, hρ1, hinv, -, hmix⟩ :=
    harris_wasserstein_mixing hdiag hV hγ0 hγ1 hB0 hR_gt hα0 hα1 hdrift ν hmin
  refine ⟨π, β, ρ, hβ, hρ0, hρ1, hinv, fun μ n ↦ ?_⟩
  have hdom : ∀ (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      wassersteinOneEDist μ₁ μ₂ ≤ ((D : ℝ≥0∞) / 2) * hmWassersteinEDist V β μ₁ μ₂ :=
    fun μ₁ μ₂ _ _ ↦ by
    have hpt : ∀ x y : E, edist x y ≤ ((D : ℝ≥0∞) / 2) * hmEDist V β x y := fun x y ↦ by
      classical
      by_cases hxy : x = y
      · subst hxy; simp
      · calc edist x y ≤ (D : ℝ≥0∞) := by rw [edist_dist]; exact_mod_cast hD x y
          _ = ((D : ℝ≥0∞) / 2) * 2 := by
                rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
          _ ≤ ((D : ℝ≥0∞) / 2) * hmEDist V β x y := by
                refine mul_le_mul_right ?_ _
                simp [hmEDist, hxy]
    by_cases hD0 : D = 0
    · have h_zero : ∀ x y : E, edist x y = 0 := fun x y ↦ by
        rw [edist_dist]
        have : dist x y = 0 := le_antisymm (by simpa [hD0] using hD x y) dist_nonneg
        simp [this]
      calc wassersteinOneEDist μ₁ μ₂
          ≤ ∫⁻ p : E × E, edist p.1 p.2 ∂(μ₁.prod μ₂) :=
              wassersteinOneEDist_le_lintegral (isCoupling_prod μ₁ μ₂)
        _ = 0 := by simp [h_zero]
        _ ≤ ((D : ℝ≥0∞) / 2) * hmWassersteinEDist V β μ₁ μ₂ := bot_le
    · have h_ne0 : ((D : ℝ≥0∞) / 2) ≠ 0 := by
        intro h
        have hmul := congrArg (· * 2) h
        rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num), zero_mul] at hmul
        exact hD0 (by exact_mod_cast hmul)
      have h_ne_top : ((D : ℝ≥0∞) / 2) ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)
      conv_rhs => rw [hmWassersteinEDist, ENNReal.mul_iInf_of_ne h_ne0 h_ne_top]
      refine le_iInf fun π ↦ ?_
      rw [ENNReal.mul_iInf_of_ne h_ne0 h_ne_top]
      refine le_iInf fun hπ ↦ ?_
      exact (wassersteinOneEDist_le_lintegral hπ).trans
        ((lintegral_mono fun p : E × E ↦ hpt p.1 p.2).trans_eq
          (lintegral_const_mul _ (hmEDist_measurable V hV β hdiag)))
  calc wassersteinOneEDist ((Kernel.probabilityPush K)^[n] μ : Measure E) (π : Measure E)
      ≤ ((D : ℝ≥0∞) / 2) * hmWassersteinEDist V β
          ((Kernel.probabilityPush K)^[n] μ : Measure E) (π : Measure E) := hdom _ _
    _ ≤ ((D : ℝ≥0∞) / 2) * ((ENNReal.ofReal ρ) ^ n *
          hmWassersteinEDist V β (μ : Measure E) (π : Measure E)) :=
          mul_le_mul_right (hmix μ n) _
    _ = ((D : ℝ≥0∞) / 2) * (ENNReal.ofReal ρ) ^ n *
          hmWassersteinEDist V β (μ : Measure E) (π : Measure E) := by rw [mul_assoc]

/-- Trajectory-marginal corollary: weighted Harris Wasserstein mixing holds for the actual sampled
coordinate laws `markovMarginal K μ n`.

Adapted from [hairer2011]: differs from the source theorem by restating the pushforward bound in
terms of `markovMarginal K μ n`. -/
@[cite hairer2011 "Trajectory marginal Harris Wasserstein mixing" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "geometric")]
theorem harris_trajectory_wasserstein_mixing
    [Nonempty S] [MeasurableSpace.CountablyGenerated S]
    (hdiag : MeasurableSet (Set.diagonal S))
    {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V)
    {γ B R α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB0 : 0 ≤ B)
    (hR_gt : 2 * B / (1 - γ) < R) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdrift : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      ENNReal.ofReal γ * (V x : ℝ≥0∞) + ENNReal.ofReal B)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hmin : ∀ x : S, (V x : ℝ) ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal α * ν A ≤ K x A) :
    ∃ (π : ProbabilityMeasure S) (β : ℝ≥0) (ρ : ℝ),
      0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (K ∘ₘ (π : Measure S) = (π : Measure S)) ∧
      (∀ (μ : ProbabilityMeasure S) (n : ℕ),
        hmWassersteinEDist V β (markovMarginal K μ n : Measure S) (π : Measure S) ≤
          (ENNReal.ofReal ρ) ^ n * hmWassersteinEDist V β (μ : Measure S) (π : Measure S)) := by
  obtain ⟨π, β, ρ, hβ, hρ0, hρ1, hinv, -, hmix⟩ :=
    harris_wasserstein_mixing hdiag hV hγ0 hγ1 hB0 hR_gt hα0 hα1 hdrift ν hmin
  refine ⟨π, β, ρ, hβ, hρ0, hρ1, hinv, fun μ n ↦ ?_⟩
  simpa [markovMarginal_eq_iterate] using hmix μ n

end HarrisWasserstein

end OptimizationDynamics
