/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.OnlineLearning.CombUCB1Peeling
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Combinatorial Semi-Bandits: `CombUCB1` (`12.16`)

Formalizes `CombUCB1` (`[kveton2015]`) for stochastic combinatorial semi-bandits over arbitrary
nonempty feasible families `𝒜 : Finset (Finset ι)` of base arms (`∀ S ∈ 𝒜, S.card ≤ m`) on an
actual sequential filtered probability space `(Ω, mΩ, P, ℱ)`:

1. **Adaptive martingale Hoeffding bound** (`combUCB1_bad_event_prob_le`).
2. **Headline expected regret bounds** (`[kveton2015]`):
   - `comb_ucb1_gap_dependent_regret_le`: `900 * (∑_{Δ_i > 0} m / Δ_i) * log T + 5 * m * K`.
   - `comb_ucb1_gap_independent_regret_le`: `60 * √(m * K * T * log T) + 5 * m * K`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal Topology

namespace OptimizationDynamics.OnlineLearning

section CombinatorialBandits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Part 2: Sequential adaptive martingale Hoeffding bound -/

section Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}

omit [Fintype ι] [DecidableEq ι] in
/-- Adaptive exponential supermartingale bound for conditionally unbiased `[0, 1]` rewards:
for any `ℱ_s`-measurable indicator `I s ∈ {0, 1}` and `ℱ_{s+1}`-measurable `X s ∈ [0, 1]` with
`P[X s | ℱ s] =ᵐ[P] const μ`, we have
`∫ ω, exp(λ * ∑_{s<t} I s (X s - μ) - (λ²/8) * ∑_{s<t} I s) dP ≤ 1`. -/
lemma integral_exp_indicator_martingale_le
    {X : ℕ → Ω → ℝ} {I : ℕ → Ω → ℝ} {μ lam : ℝ}
    (hX_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s))
    (hX_mem : ∀ s, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ s, P[X s | ℱ s] =ᵐ[P] fun _ ↦ μ)
    (hI_meas : ∀ s, StronglyMeasurable[ℱ s] (I s))
    (hI_bin : ∀ s ω, I s ω = 0 ∨ I s ω = 1) :
    ∀ t : ℕ, ∫ ω, Real.exp (lam * (∑ s ∈ range t, I s ω * (X s ω - μ)) -
      (lam ^ 2 / 8) * (∑ s ∈ range t, I s ω)) ∂P ≤ 1 := by
  intro t
  have hS_meas (k : ℕ) : StronglyMeasurable[ℱ k]
      (fun ω ↦ Real.exp (lam * (∑ s ∈ range k, I s ω * (X s ω - μ)) -
        (lam ^ 2 / 8) * (∑ s ∈ range k, I s ω))) := by
    have hsum1 : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ s ∈ range k, I s ω * (X s ω - μ)) :=
      Finset.stronglyMeasurable_fun_sum (range k) fun s hs ↦ by
        have hsk : s + 1 ≤ k := mem_range.mp hs
        exact ((hI_meas s).mono (ℱ.mono (by omega))).mul
          (((hX_meas s).mono (ℱ.mono hsk)).sub stronglyMeasurable_const)
    have hsum2 : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ s ∈ range k, I s ω) :=
      Finset.stronglyMeasurable_fun_sum (range k) fun s hs ↦
        (hI_meas s).mono (ℱ.mono (le_of_lt (mem_range.mp hs)))
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hsum1.const_mul lam).sub (hsum2.const_mul (lam ^ 2 / 8)))
  have hS_bdd (k : ℕ) : ∀ᵐ ω ∂P,
      Real.exp (lam * (∑ s ∈ range k, I s ω * (X s ω - μ)) -
        (lam ^ 2 / 8) * (∑ s ∈ range k, I s ω)) ≤ Real.exp (k * |lam|) := by
    have hall : ∀ᵐ ω ∂P, ∀ s ∈ range k, X s ω ∈ Set.Icc (0 : ℝ) 1 :=
      (eventually_all_finset (range k)).mpr fun s _ ↦ hX_mem s
    have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := by
      have hX_int : Integrable (X 0) P :=
        (integrable_const (1 : ℝ)).mono' ((hX_meas 0).mono (ℱ.le 1)).aestronglyMeasurable
          (by filter_upwards [hX_mem 0] with ω hω
              rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
      have hint_eq : ∫ ω, X 0 ω ∂P = μ := by
        rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hX_mean 0), integral_const]; simp
      constructor
      · rw [← hint_eq]
        exact integral_nonneg_of_ae (by filter_upwards [hX_mem 0] with ω hω; exact hω.1)
      · rw [← hint_eq]
        calc ∫ ω, X 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
              integral_mono_ae hX_int (integrable_const 1)
                (by filter_upwards [hX_mem 0] with ω hω; exact hω.2)
          _ = 1 := by simp
    filter_upwards [hall] with ω hω
    refine Real.exp_le_exp.mpr ?_
    have h1 : lam * (∑ s ∈ range k, I s ω * (X s ω - μ)) ≤ k * |lam| := by
      calc lam * (∑ s ∈ range k, I s ω * (X s ω - μ))
          ≤ |lam * (∑ s ∈ range k, I s ω * (X s ω - μ))| := le_abs_self _
        _ = |lam| * |∑ s ∈ range k, I s ω * (X s ω - μ)| := abs_mul _ _
        _ ≤ |lam| * ∑ s ∈ range k, |I s ω * (X s ω - μ)| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ ≤ |lam| * ∑ _s ∈ range k, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun s hs ↦ ?_) (abs_nonneg _)
            have hI1 : |I s ω| ≤ 1 := by rcases hI_bin s ω with h | h <;> simp [h]
            have hX1 : |X s ω - μ| ≤ 1 :=
              abs_le.mpr ⟨by linarith [(hω s hs).1, hμ_mem.2], by linarith [(hω s hs).2, hμ_mem.1]⟩
            rw [abs_mul]; nlinarith [abs_nonneg (I s ω), abs_nonneg (X s ω - μ)]
        _ = k * |lam| := by simp; ring
    have h2 : 0 ≤ (lam ^ 2 / 8) * ∑ s ∈ range k, I s ω :=
      mul_nonneg (by positivity) (sum_nonneg fun s _ ↦ by rcases hI_bin s ω with h | h <;> simp [h])
    linarith
  have hS_int (k : ℕ) : Integrable
      (fun ω ↦ Real.exp (lam * (∑ s ∈ range k, I s ω * (X s ω - μ)) -
        (lam ^ 2 / 8) * (∑ s ∈ range k, I s ω))) P :=
    (integrable_const _).mono' ((hS_meas k).mono (ℱ.le k)).aestronglyMeasurable
      (by filter_upwards [hS_bdd k] with ω hω
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
  induction t with
  | zero => simp
  | succ k ih =>
    let Z_k (ω : Ω) := Real.exp (lam * (∑ s ∈ range k, I s ω * (X s ω - μ)) -
      (lam ^ 2 / 8) * (∑ s ∈ range k, I s ω))
    let F_k (ω : Ω) := Real.exp (lam * I k ω * (X k ω - μ) - (lam ^ 2 / 8) * I k ω)
    have hprod_eq (ω : Ω) :
        Real.exp (lam * (∑ s ∈ range (k + 1), I s ω * (X s ω - μ)) -
          (lam ^ 2 / 8) * (∑ s ∈ range (k + 1), I s ω)) = Z_k ω * F_k ω := by
      dsimp [Z_k, F_k]
      rw [← Real.exp_add, sum_range_succ, sum_range_succ]
      congr 1; ring
    have hF_cond : P[F_k | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      -- Conditional Hoeffding: X k - μ ∈ [-μ, 1 - μ] (width 1) and P[X k - μ | ℱ k] = 0
      -- imply P[exp(lam * (X k - μ)) | ℱ k] ≤ exp(lam^2 / 8).
      have hX_int : Integrable (X k) P :=
        (integrable_const (1 : ℝ)).mono' ((hX_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
          (by filter_upwards [hX_mem k] with ω hω
              rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
      have hD_zero : P[fun ω ↦ X k ω - μ | ℱ k] =ᵐ[P] 0 := by
        have hsub := condExp_sub hX_int (integrable_const μ) (ℱ k)
        have hc := condExp_const (μ := P) (ℱ.le k) μ
        filter_upwards [hsub, hX_mean k] with ω hs hm
        change P[X k - fun _ ↦ μ | ℱ k] ω = 0
        rw [hs, Pi.sub_apply, hc, hm]; ring
      have hsubg : HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (fun ω ↦ X k ω - μ) (1 / 4 : ℝ≥0) P := by
        have hmem_Icc : ∀ᵐ ω ∂P, X k ω - μ ∈ Set.Icc (-μ) (1 - μ) := by
          filter_upwards [hX_mem k] with ω hω
          exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
        have hcenter : ∀ᵐ ω' ∂P.trim (ℱ.le k),
            ∫ ω, (X k ω - μ) ∂condExpKernel P (ℱ k) ω' = 0 := by
          have h1 : P[fun ω ↦ X k ω - μ | ℱ k] =ᵐ[P.trim (ℱ.le k)] 0 :=
            StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable (ℱ.le k)
              stronglyMeasurable_condExp stronglyMeasurable_const hD_zero
          filter_upwards [h1, condExp_ae_eq_trim_integral_condExpKernel (ℱ.le k)
            (hX_int.sub (integrable_const μ))] with ω h1 h2
          exact h2.symm.trans h1
        have hD_aem : AEMeasurable (fun ω ↦ X k ω - μ) P :=
          (((hX_meas k).mono (ℱ.le (k + 1))).sub stronglyMeasurable_const).aemeasurable
        have hlocalMeas : ∀ᵐ ω' ∂P.trim (ℱ.le k),
            (fun ω ↦ X k ω - μ) =ᵐ[condExpKernel P (ℱ k) ω'] hD_aem.mk _ := by
          apply Measure.ae_ae_of_ae_comp
          rw [condExpKernel_comp_trim (ℱ.le k)]
          exact hD_aem.ae_eq_mk
        have hlocalBound : ∀ᵐ ω' ∂P.trim (ℱ.le k),
            ∀ᵐ ω ∂condExpKernel P (ℱ k) ω', X k ω - μ ∈ Set.Icc (-μ) (1 - μ) := by
          apply Measure.ae_ae_of_ae_comp
          rw [condExpKernel_comp_trim (ℱ.le k)]
          exact hmem_Icc
        refine ⟨fun u ↦ ?_, ?_⟩
        · rw [condExpKernel_comp_trim (ℱ.le k)]
          exact integrable_exp_mul_of_mem_Icc hD_aem hmem_Icc
        · filter_upwards [hlocalMeas, hlocalBound, hcenter] with ω' hmeas hbd hc u
          have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
            (hD_aem.measurable_mk.aemeasurable.congr hmeas.symm)
            hbd hc
          refine (hsg.mgf_le u).trans (Real.exp_le_exp.mpr ?_)
          have hwidth : ((‖(1 - μ) - (-μ)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
            ext; simp; norm_num
          rw [hwidth]
      have hmgf_le : P[fun ω ↦ Real.exp (lam * (X k ω - μ)) | ℱ k] ≤ᵐ[P]
          fun _ ↦ Real.exp (lam ^ 2 / 8) := by
        have htrim := condExp_ae_eq_trim_integral_condExpKernel (ℱ.le k)
          (hsubg.integrable_exp_mul lam)
        have hle_trim : P[fun ω ↦ Real.exp (lam * (X k ω - μ)) | ℱ k] ≤ᵐ[P.trim (ℱ.le k)]
            fun _ ↦ Real.exp (lam ^ 2 / 8) := by
          filter_upwards [htrim, hsubg.mgf_le] with ω' ht hmg
          rw [ht]
          refine (hmg lam).trans_eq ?_
          congr 1; push_cast; ring
        have hae := ae_of_ae_trim (ℱ.le k) hle_trim
        exact hae
      have hF_eq : ∀ ω, F_k ω =
          (1 - I k ω) * 1 + I k ω * (Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam * (X k ω - μ))) := by
        intro ω; dsimp [F_k]
        rcases hI_bin k ω with h | h <;> simp [h, ← Real.exp_add]; ring_nf
      have hE_int : Integrable (fun ω ↦ Real.exp (lam * (X k ω - μ))) P :=
        hsubg.integrable_exp_mul lam
      have hI_int_prod : Integrable (fun ω ↦ I k ω *
          (Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam * (X k ω - μ)))) P :=
        (hE_int.const_mul (Real.exp (-(lam ^ 2 / 8)))).mono'
          ((((hI_meas k).mono (ℱ.le k)).mul
            ((Real.continuous_exp.comp_stronglyMeasurable
              (((hX_meas k).mono (ℱ.le (k + 1))).sub stronglyMeasurable_const
                |>.const_mul lam)).const_mul _)).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            rcases hI_bin k ω with h | h
            · simp only [h, zero_mul, norm_zero]; positivity
            · simp [h, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)])
      have hI_bdd : Integrable (fun ω ↦ 1 - I k ω) P :=
        (integrable_const (1 : ℝ)).mono'
          ((stronglyMeasurable_const.sub (hI_meas k)).mono (ℱ.le k)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by rcases hI_bin k ω with h | h <;> simp [h])
      have hce : P[F_k | ℱ k] =ᵐ[P] fun ω ↦
          (1 - I k ω) + I k ω * Real.exp (-(lam ^ 2 / 8)) *
            P[fun ω' ↦ Real.exp (lam * (X k ω' - μ)) | ℱ k] ω := by
        have hF_fun : F_k = fun ω ↦ (1 - I k ω) + I k ω *
            (Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam * (X k ω - μ))) :=
          funext fun ω ↦ by rw [hF_eq ω, mul_one]
        rw [hF_fun]
        have hadd := condExp_add hI_bdd hI_int_prod (ℱ k)
        have h1 : P[fun ω ↦ 1 - I k ω | ℱ k] = fun ω ↦ 1 - I k ω :=
          condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_const.sub (hI_meas k)) hI_bdd
        have h2 : P[fun ω ↦ I k ω *
            (Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam * (X k ω - μ))) | ℱ k] =ᵐ[P]
            fun ω ↦ I k ω * P[fun ω' ↦
              Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam * (X k ω' - μ)) | ℱ k] ω :=
          condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) (hI_meas k)
            (hE_int.const_mul _) 1 (Eventually.of_forall fun ω ↦ by
              rcases hI_bin k ω with h | h <;> simp [h])
        have h3 : P[fun ω' ↦ Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam * (X k ω' - μ)) | ℱ k] =ᵐ[P]
            fun ω' ↦ Real.exp (-(lam ^ 2 / 8)) *
              P[fun ω'' ↦ Real.exp (lam * (X k ω'' - μ)) | ℱ k] ω' :=
          condExp_smul (Real.exp (-(lam ^ 2 / 8)))
            (fun ω'' ↦ Real.exp (lam * (X k ω'' - μ))) (ℱ k)
        filter_upwards [hadd, h2, h3] with ω ha h2w h3w
        change P[(fun ω ↦ 1 - I k ω) + _ | ℱ k] ω = _
        rw [ha, Pi.add_apply, h1, h2w, h3w, mul_assoc]
      filter_upwards [hce, hmgf_le] with ω hcew hmw
      rw [hcew]
      have hI_nn : 0 ≤ I k ω := by rcases hI_bin k ω with h | h <;> simp [h]
      calc (1 - I k ω) + I k ω * Real.exp (-(lam ^ 2 / 8)) *
              P[fun ω' ↦ Real.exp (lam * (X k ω' - μ)) | ℱ k] ω
          ≤ (1 - I k ω) + I k ω * Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam ^ 2 / 8) := by
            gcongr
        _ = 1 := by rw [mul_assoc, ← Real.exp_add]; simp
    calc ∫ ω, Real.exp (lam * (∑ s ∈ range (k + 1), I s ω * (X s ω - μ)) -
            (lam ^ 2 / 8) * (∑ s ∈ range (k + 1), I s ω)) ∂P
        = ∫ ω, Z_k ω * F_k ω ∂P := integral_congr_ae (Eventually.of_forall hprod_eq)
      _ = ∫ ω, P[fun ω' ↦ Z_k ω' * F_k ω' | ℱ k] ω ∂P := (integral_condExp (ℱ.le k)).symm
      _ = ∫ ω, Z_k ω * P[F_k | ℱ k] ω ∂P := by
          refine integral_congr_ae ?_
          have hpull := condExp_mul_of_stronglyMeasurable_left (hS_meas k)
            ((hS_int (k + 1)).congr (Eventually.of_forall hprod_eq))
            (by
              have hF_bdd : ∀ᵐ ω ∂P, ‖F_k ω‖ ≤ Real.exp |lam| := by
                filter_upwards [hX_mem k] with ω hω
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                refine Real.exp_le_exp.mpr ?_
                have : lam * I k ω * (X k ω - μ) ≤ |lam| := by
                  rcases hI_bin k ω with h | h
                  · simp [h]
                  · simp only [h, mul_one]
                    have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := by
                      have hX_int : Integrable (X k) P :=
                        (integrable_const (1 : ℝ)).mono'
                          ((hX_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
                          (by filter_upwards [hX_mem k] with ω' hω'
                              rw [Real.norm_eq_abs, abs_of_nonneg hω'.1]; exact hω'.2)
                      have heq : ∫ ω', X k ω' ∂P = μ := by
                        rw [← integral_condExp (ℱ.le k), integral_congr_ae (hX_mean k),
                          integral_const]; simp
                      exact ⟨heq ▸ integral_nonneg_of_ae
                          (by filter_upwards [hX_mem k] with ω' hω'; exact hω'.1),
                        heq ▸ (integral_mono_ae hX_int (integrable_const 1)
                          (by filter_upwards [hX_mem k] with ω' hω'; exact hω'.2)).trans_eq
                            (by simp)⟩
                    have hdiff : |X k ω - μ| ≤ 1 :=
                      abs_le.mpr ⟨by linarith [hω.1, hμ_mem.2], by linarith [hω.2, hμ_mem.1]⟩
                    calc lam * (X k ω - μ) ≤ |lam * (X k ω - μ)| := le_abs_self _
                      _ = |lam| * |X k ω - μ| := abs_mul _ _
                      _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
                      _ = |lam| := mul_one _
                have h2 : 0 ≤ (lam ^ 2 / 8) * I k ω :=
                  mul_nonneg (by positivity) (by rcases hI_bin k ω with h | h <;> simp [h])
                linarith
              exact (integrable_const _).mono'
                (Real.continuous_exp.comp_stronglyMeasurable
                  ((((hI_meas k).mono (ℱ.le k)).const_mul lam |>.mul
                    (((hX_meas k).mono (ℱ.le (k + 1))).sub stronglyMeasurable_const))
                    |>.sub (((hI_meas k).mono (ℱ.le k)).const_mul
                      (lam ^ 2 / 8)))).aestronglyMeasurable
                hF_bdd)
          exact hpull
      _ ≤ ∫ ω, Z_k ω ∂P := by
          refine integral_mono_ae ?_ (hS_int k) ?_
          · have haesm : AEStronglyMeasurable (fun ω ↦ Z_k ω * P[F_k | ℱ k] ω) P :=
              ((hS_meas k).mono (ℱ.le k)).aestronglyMeasurable.mul
                (stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable
            exact (hS_int k).mono' haesm
              (by
                filter_upwards [hF_cond,
                  condExp_nonneg (μ := P) (m := ℱ k)
                    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
                  with ω hle hnn
                rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
                calc Z_k ω * P[F_k | ℱ k] ω ≤ Z_k ω * 1 :=
                      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
                  _ = Z_k ω := mul_one _)
          · filter_upwards [hF_cond] with ω hle
            calc Z_k ω * P[F_k | ℱ k] ω ≤ Z_k ω * 1 :=
                  mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
              _ = Z_k ω := mul_one _
      _ ≤ 1 := ih

omit [Fintype ι] in
/-- **Adaptive confidence failure bound for `CombUCB1`** on a filtered probability space:
at any round `t ≥ 1` and for any base arm `i`,
`P(|μ̂_{t, i} - μ_i| > √(3 log t / (2 N_{t, i})) ∧ N_{t, i} ≥ 1) ≤ 2 / t²`. -/
lemma combUCB1_bad_event_prob_le [Finite ι] {A : ℕ → Ω → Finset ι} {X : ℕ → ι → Ω → ℝ}
    {μ : ι → ℝ}
    (hX_meas : ∀ s i, StronglyMeasurable[ℱ (s + 1)] (X s i))
    (hX_mem : ∀ s i, ∀ᵐ ω ∂P, X s i ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ s i, P[X s i | ℱ s] =ᵐ[P] fun _ ↦ μ i)
    (hA_meas : ∀ s S, MeasurableSet[ℱ s] {ω | A s ω = S})
    (i : ι) {t : ℕ} (ht : 1 ≤ t) :
    P.real {ω | 1 ≤ combPullCount A i t ω ∧
      combConfRadius t (combPullCount A i t ω) < |combEmpMean A X i t ω - μ i|} ≤
      2 / (t : ℝ) ^ 2 := by
  let : Fintype ι := Fintype.ofFinite ι
  let I : ℕ → Ω → ℝ := fun s ω ↦ if i ∈ A s ω then 1 else 0
  have hI_meas (s : ℕ) : StronglyMeasurable[ℱ s] (I s) := by
    refine StronglyMeasurable.ite ?_ stronglyMeasurable_const stronglyMeasurable_const
    have hset : {ω | i ∈ A s ω} = ⋃ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
        {ω | A s ω = S} := by
      ext ω; simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun S _ ↦ hA_meas s S
  have hI_bin (s : ℕ) (ω : Ω) : I s ω = 0 ∨ I s ω = 1 := by
    dsimp [I]; split_ifs <;> simp
  have hsum_I (ω : Ω) : ∑ s ∈ range t, I s ω = (combPullCount A i t ω : ℝ) := by
    simp [I, combPullCount]
  have hsum_dev (ω : Ω) : ∑ s ∈ range t, I s ω * (X s i ω - μ i) =
      combEmpSum A X i t ω - (combPullCount A i t ω : ℝ) * μ i := by
    simp only [I, combEmpSum, combPullCount, ite_mul, one_mul, zero_mul, mul_sub,
      sum_sub_distrib, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
  have hfixed_n (n : ℕ) (hn : 1 ≤ n) :
      P.real {ω | combPullCount A i t ω = n ∧
        combConfRadius t n < |combEmpMean A X i t ω - μ i|} ≤ 2 / (t : ℝ) ^ 3 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have ht_pos : (0 : ℝ) < t := by positivity
    set ε := combConfRadius t n
    set lam := 4 * ε
    have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
    have hε_sq : ε ^ 2 = 3 * Real.log (t : ℝ) / (2 * (n : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hexp_val : Real.exp (lam * (n : ℝ) * ε - (lam ^ 2 / 8) * (n : ℝ)) = (t : ℝ) ^ 3 := by
      have harg : lam * (n : ℝ) * ε - (lam ^ 2 / 8) * (n : ℝ) = 3 * Real.log (t : ℝ) := by
        dsimp [lam]
        nlinarith [hε_sq,
          mul_div_cancel₀ (3 * Real.log (t : ℝ)) (by positivity : (2 * (n : ℝ)) ≠ 0)]
      rw [harg, show (3 : ℝ) * Real.log (t : ℝ) = Real.log ((t : ℝ) ^ 3) by rw [Real.log_pow]; ring,
        Real.exp_log (by positivity)]
    have hside (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
        P.real {ω | combPullCount A i t ω = n ∧
          ε < sgn * (combEmpMean A X i t ω - μ i)} ≤ 1 / (t : ℝ) ^ 3 := by
      let M (ω : Ω) := Real.exp ((sgn * lam) * (∑ s ∈ range t, I s ω * (X s i ω - μ i)) -
        ((sgn * lam) ^ 2 / 8) * (∑ s ∈ range t, I s ω))
      have hM_int_le : ∫ ω, M ω ∂P ≤ 1 :=
        integral_exp_indicator_martingale_le (hX_meas · i) (hX_mem · i) (hX_mean · i)
          hI_meas hI_bin t
      have hM_int : Integrable M P := by
        have hS_meas : StronglyMeasurable[ℱ t] M := by
          have hs1 : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ s ∈ range t, I s ω * (X s i ω - μ i)) :=
            Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
              ((hI_meas s).mono (ℱ.mono (le_of_lt (mem_range.mp hs)))).mul
                (((hX_meas s i).mono (ℱ.mono (mem_range.mp hs))).sub stronglyMeasurable_const)
          have hs2 : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ s ∈ range t, I s ω) :=
            Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
              (hI_meas s).mono (ℱ.mono (le_of_lt (mem_range.mp hs)))
          exact Real.continuous_exp.comp_stronglyMeasurable
            ((hs1.const_mul (sgn * lam)).sub (hs2.const_mul ((sgn * lam) ^ 2 / 8)))
        have hμ_mem : μ i ∈ Set.Icc (0 : ℝ) 1 := by
          have hXi : Integrable (X 0 i) P :=
            (integrable_const (1 : ℝ)).mono'
              ((hX_meas 0 i).mono (ℱ.le 1)).aestronglyMeasurable
              (by filter_upwards [hX_mem 0 i] with ω hω
                  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
          have heq : ∫ ω, X 0 i ω ∂P = μ i := by
            rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hX_mean 0 i), integral_const]; simp
          exact ⟨heq ▸ integral_nonneg_of_ae (by filter_upwards [hX_mem 0 i] with ω hω; exact hω.1),
            heq ▸ (integral_mono_ae hXi (integrable_const 1)
              (by filter_upwards [hX_mem 0 i] with ω hω; exact hω.2)).trans_eq (by simp)⟩
        refine (integrable_const (Real.exp ((t : ℝ) * |sgn * lam|))).mono'
          (hS_meas.mono (ℱ.le t)).aestronglyMeasurable ?_
        have hall : ∀ᵐ ω ∂P, ∀ s ∈ range t, X s i ω ∈ Set.Icc (0 : ℝ) 1 :=
          (eventually_all_finset (range t)).mpr fun s _ ↦ hX_mem s i
        filter_upwards [hall] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (sgn * lam) * (∑ s ∈ range t, I s ω * (X s i ω - μ i)) ≤ t * |sgn * lam| := by
          calc _ ≤ |(sgn * lam) * (∑ s ∈ range t, I s ω * (X s i ω - μ i))| := le_abs_self _
            _ = |sgn * lam| * |∑ s ∈ range t, I s ω * (X s i ω - μ i)| := abs_mul _ _
            _ ≤ |sgn * lam| * ∑ s ∈ range t, |I s ω * (X s i ω - μ i)| :=
                mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
            _ ≤ |sgn * lam| * ∑ _s ∈ range t, (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum fun s hs ↦ ?_) (abs_nonneg _)
                have hI1 : |I s ω| ≤ 1 := by rcases hI_bin s ω with h | h <;> simp [h]
                have hX1 : |X s i ω - μ i| ≤ 1 :=
                  abs_le.mpr ⟨by linarith [(hω s hs).1, hμ_mem.2],
                    by linarith [(hω s hs).2, hμ_mem.1]⟩
                rw [abs_mul]; nlinarith [abs_nonneg (I s ω), abs_nonneg (X s i ω - μ i)]
            _ = t * |sgn * lam| := by simp; ring
        have h2 : 0 ≤ ((sgn * lam) ^ 2 / 8) * ∑ s ∈ range t, I s ω :=
          mul_nonneg (by positivity)
            (sum_nonneg fun s _ ↦ by rcases hI_bin s ω with h | h <;> simp [h])
        linarith
      have hsub : {ω | combPullCount A i t ω = n ∧ ε < sgn * (combEmpMean A X i t ω - μ i)} ⊆
          {ω | (t : ℝ) ^ 3 ≤ M ω} := by
        intro ω ⟨hcnt, hgt⟩
        dsimp only [Set.mem_ofPred_eq, M]
        rw [hsum_I ω, hsum_dev ω, hcnt, ← hexp_val]
        refine Real.exp_le_exp.mpr ?_
        have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hdev : (n : ℝ) * ε < sgn * (combEmpSum A X i t ω - (n : ℝ) * μ i) := by
          unfold combEmpMean at hgt
          rw [hcnt] at hgt
          have hm := mul_lt_mul_of_pos_left hgt hn_pos
          have heq : (n : ℝ) * (sgn * (combEmpSum A X i t ω / (n : ℝ) - μ i)) =
              sgn * (combEmpSum A X i t ω - (n : ℝ) * μ i) := by
            field_simp [hn_pos.ne']
          linarith
        have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
        have : (sgn * lam) ^ 2 = lam ^ 2 := by rw [mul_pow, hsgn_sq, one_mul]
        rw [this]
        nlinarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hM_int ((t : ℝ) ^ 3)
      have hm1 : (t : ℝ) ^ 3 * P.real {ω | (t : ℝ) ^ 3 ≤ M ω} ≤ 1 := hmarkov.trans hM_int_le
      calc P.real {ω | combPullCount A i t ω = n ∧ ε < sgn * (combEmpMean A X i t ω - μ i)}
          ≤ P.real {ω | (t : ℝ) ^ 3 ≤ M ω} := measureReal_mono hsub
        _ ≤ 1 / (t : ℝ) ^ 3 := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ 3)]
            linarith
    have hunion : {ω | combPullCount A i t ω = n ∧ ε < |combEmpMean A X i t ω - μ i|} ⊆
        {ω | combPullCount A i t ω = n ∧ ε < 1 * (combEmpMean A X i t ω - μ i)} ∪
        {ω | combPullCount A i t ω = n ∧ ε < (-1) * (combEmpMean A X i t ω - μ i)} := by
      intro ω ⟨hcnt, habs⟩
      rcases lt_abs.mp habs with hpos | hneg
      · left; exact ⟨hcnt, by linarith⟩
      · right; exact ⟨hcnt, by linarith⟩
    calc P.real {ω | combPullCount A i t ω = n ∧ ε < |combEmpMean A X i t ω - μ i|}
        ≤ P.real ({ω | combPullCount A i t ω = n ∧ ε < 1 * (combEmpMean A X i t ω - μ i)} ∪
            {ω | combPullCount A i t ω = n ∧ ε < (-1) * (combEmpMean A X i t ω - μ i)}) :=
          measureReal_mono hunion
      _ ≤ P.real {ω | combPullCount A i t ω = n ∧ ε < 1 * (combEmpMean A X i t ω - μ i)} +
          P.real {ω | combPullCount A i t ω = n ∧ ε < (-1) * (combEmpMean A X i t ω - μ i)} :=
          measureReal_union_le _ _
      _ ≤ 1 / (t : ℝ) ^ 3 + 1 / (t : ℝ) ^ 3 :=
          add_le_add (hside 1 (Or.inl rfl)) (hside (-1) (Or.inr rfl))
      _ = 2 / (t : ℝ) ^ 3 := by ring
  have hcover : {ω | 1 ≤ combPullCount A i t ω ∧
      combConfRadius t (combPullCount A i t ω) < |combEmpMean A X i t ω - μ i|} ⊆
      ⋃ n ∈ Finset.Icc 1 t, {ω | combPullCount A i t ω = n ∧
        combConfRadius t n < |combEmpMean A X i t ω - μ i|} := by
    intro ω ⟨h1, hgt⟩
    have hle_t : combPullCount A i t ω ≤ t := by
      calc combPullCount A i t ω ≤ ∑ _s ∈ range t, 1 :=
            sum_le_sum fun s _ ↦ by split_ifs <;> omega
        _ = t := by simp
    exact mem_iUnion₂.mpr ⟨combPullCount A i t ω, Finset.mem_Icc.mpr ⟨h1, hle_t⟩, rfl, hgt⟩
  calc P.real {ω | 1 ≤ combPullCount A i t ω ∧
          combConfRadius t (combPullCount A i t ω) < |combEmpMean A X i t ω - μ i|}
      ≤ P.real (⋃ n ∈ Finset.Icc 1 t, {ω | combPullCount A i t ω = n ∧
          combConfRadius t n < |combEmpMean A X i t ω - μ i|}) :=
        measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ n ∈ Finset.Icc 1 t, P.real {ω | combPullCount A i t ω = n ∧
          combConfRadius t n < |combEmpMean A X i t ω - μ i|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 t, (2 / (t : ℝ) ^ 3) :=
        sum_le_sum fun n hn ↦ hfixed_n n (Finset.mem_Icc.mp hn).1
    _ = 2 / (t : ℝ) ^ 2 := by
        rw [sum_const, nsmul_eq_mul, show (Finset.Icc 1 t).card = t by simp]
        have ht_ne : (t : ℝ) ≠ 0 := by positivity
        field_simp [ht_ne]

/-- Elementary Basel-series bound: `∑ t ∈ Finset.Icc 1 T, 1 / t² ≤ 2`. -/
private lemma sum_inv_sq_le_two (T : ℕ) : ∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ 2 ≤ 2 := by
  cases T with
  | zero => simp
  | succ n =>
    have hsp : ∑ t ∈ Finset.Icc 1 (n + 1), 1 / (t : ℝ) ^ 2 =
        1 + ∑ t ∈ Finset.Icc 2 (n + 1), 1 / (t : ℝ) ^ 2 := by
      have : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by ext x; simp; omega
      rw [this, sum_insert (by simp)]; norm_num
    rw [hsp]
    have htel : ∑ t ∈ Finset.Icc 2 (n + 1), 1 / (t : ℝ) ^ 2 ≤
        ∑ k ∈ range n, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
      have hre : ∑ t ∈ Finset.Icc 2 (n + 1), 1 / (t : ℝ) ^ 2 =
          ∑ k ∈ range n, 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
        refine sum_bij (fun t _ ↦ t - 2) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
        · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; rw [Finset.mem_Icc] at ht
          simp [Nat.sub_add_cancel (by omega : 2 ≤ t)]
      rw [hre]
      refine sum_le_sum fun k _ ↦ ?_
      have h1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have h2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      rw [div_sub_div _ _ h1.ne' h2.ne']
      have : (1 : ℝ) * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * 1 = 1 := by push_cast; ring
      rw [this]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2)
        (by push_cast; nlinarith)
    have htval : ∑ k ∈ range n, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
        1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      have := Finset.sum_range_sub (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) n
      have heq : ∑ k ∈ range n, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
          -(∑ k ∈ range n, (1 / ((k + 1 + 1 : ℕ) : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ ↦ by ring
      rw [heq, this]; push_cast; ring
    have : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Structure packaging a `CombUCB1` execution on a filtered probability space `(Ω, mΩ, P, ℱ)`. -/
structure CombUCB1Run (𝒜 : Finset (Finset ι)) (μ : ι → ℝ) (SStar : Finset ι) (m : ℕ)
    (Ω : Type*) {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℕ mΩ) where
  /-- Reward process `X t i ω ∈ [0, 1]`. -/
  X : ℕ → ι → Ω → ℝ
  /-- Selected feasible super-arm `A t ω ∈ 𝒜`. -/
  A : ℕ → Ω → Finset ι
  /-- Rewards are `ℱ_{t+1}`-measurable. -/
  X_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (X t i)
  /-- Rewards lie in `[0, 1]` almost surely. -/
  X_mem : ∀ t i, ∀ᵐ ω ∂P, X t i ω ∈ Set.Icc (0 : ℝ) 1
  /-- Conditional mean reward equals `μ i`. -/
  X_mean : ∀ t i, P[X t i | ℱ t] =ᵐ[P] fun _ ↦ μ i
  /-- Selected super-arms are `ℱ_t`-measurable (predictable). -/
  A_meas : ∀ t S, MeasurableSet[ℱ t] {ω | A t ω = S}
  /-- Every selected super-arm is feasible. -/
  A_mem : ∀ t ω, A t ω ∈ 𝒜
  /-- Maximum super-arm cardinality bound. -/
  card_le : ∀ S ∈ 𝒜, S.card ≤ m
  /-- Optimal super-arm feasibility. -/
  SStar_mem : SStar ∈ 𝒜
  /-- Optimal super-arm maximizes expected reward. -/
  SStar_opt : ∀ S ∈ 𝒜, ∑ i ∈ S, μ i ≤ ∑ i ∈ SStar, μ i
  /-- `CombUCB1` initialization rule: while any arm has not yet been pulled, the selected
  super-arm includes at least one unpulled arm (completing initialization in at most `K` rounds). -/
  init_rule : ∀ t ω, (∃ i : ι, combPullCount A i t ω = 0) →
    ∃ i ∈ A t ω, combPullCount A i t ω = 0
  /-- `CombUCB1` selection rule: if all arms have been pulled at least once, `A t ω` maximizes
  the UCB score `∑ i ∈ S, (μ̂_{t, i} + c_{t, N_{t, i}})` over `𝒜`. -/
  ucb_rule : ∀ t ω, (∀ i : ι, 1 ≤ combPullCount A i t ω) →
    ∑ i ∈ SStar, (combEmpMean A X i t ω + combConfRadius t (combPullCount A i t ω)) ≤
      ∑ i ∈ A t ω, (combEmpMean A X i t ω + combConfRadius t (combPullCount A i t ω))

/-- Helper: decompose `CombUCB1` expected regret into initialization (`≤ m K`), confidence
failure (`≤ 4 m K`), and good suboptimal rounds (bounded pathwise by `B`). -/
private lemma comb_ucb1_expected_regret_le_of_good {𝒜 : Finset (Finset ι)} {μ : ι → ℝ}
    {SStar : Finset ι} {m : ℕ} (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1)
    (run : CombUCB1Run 𝒜 μ SStar m Ω P ℱ) (T : ℕ) {B : ℝ}
    (hgood_bd : ∀ ω (G : Finset ℕ), G ⊆ range T →
      (∀ t ∈ G, ∀ i : ι, 1 ≤ combPullCount run.A i t ω) →
      (∀ t ∈ G, 0 < superArmGap μ SStar (run.A t ω)) →
      (∀ t ∈ G, superArmGap μ SStar (run.A t ω) ≤
        2 * ∑ i ∈ run.A t ω, Real.sqrt (3 * Real.log (T : ℝ) /
          (2 * (combPullCount run.A i t ω : ℝ)))) →
      ∑ t ∈ G, superArmGap μ SStar (run.A t ω) ≤ B) :
    ∫ ω, (∑ t ∈ range T, superArmGap μ SStar (run.A t ω)) ∂P ≤
      B + 5 * (m : ℝ) * (Fintype.card ι : ℝ) := by
  classical
  have hgap_nonneg (ω : Ω) (t : ℕ) : 0 ≤ superArmGap μ SStar (run.A t ω) :=
    sub_nonneg.mpr (run.SStar_opt _ (run.A_mem t ω))
  have hgap_le_m (ω : Ω) (t : ℕ) : superArmGap μ SStar (run.A t ω) ≤ (m : ℝ) := by
    unfold superArmGap
    have h1 : ∑ j ∈ SStar, μ j ≤ (m : ℝ) :=
      (sum_le_sum fun j _ ↦ (hμ j).2).trans (by
        simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
        exact run.card_le SStar run.SStar_mem)
    have h2 : 0 ≤ ∑ j ∈ run.A t ω, μ j := sum_nonneg fun j _ ↦ (hμ j).1
    linarith
  have hgap_int (t : ℕ) : Integrable (fun ω ↦ superArmGap μ SStar (run.A t ω)) P :=
    (integrable_const (m : ℝ)).mono'
      ((stronglyMeasurable_const.sub (by
        have hrew : (fun ω ↦ ∑ j ∈ run.A t ω, μ j) =
            fun ω ↦ ∑ S ∈ 𝒜, if run.A t ω = S then ∑ j ∈ S, μ j else 0 := by
          ext ω; rw [Finset.sum_ite_eq 𝒜 (run.A t ω) (fun S ↦ ∑ j ∈ S, μ j)]
          simp [run.A_mem t ω]
        rw [hrew]
        exact Finset.stronglyMeasurable_fun_sum 𝒜 fun S _ ↦
          StronglyMeasurable.ite (ℱ.le t _ (run.A_meas t S))
            stronglyMeasurable_const stronglyMeasurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hgap_nonneg ω t)]; exact hgap_le_m ω t)
  let initSet (ω : Ω) : Finset ℕ :=
    (range T).filter (fun t ↦ ∃ i : ι, combPullCount run.A i t ω = 0)
  let badEvent (t : ℕ) (i : ι) : Set Ω :=
    {ω | 1 ≤ combPullCount run.A i t ω ∧
      combConfRadius t (combPullCount run.A i t ω) < |combEmpMean run.A run.X i t ω - μ i|}
  let badRound (t : ℕ) : Set Ω := ⋃ i : ι, badEvent t i
  have hbad_meas (t : ℕ) (i : ι) : MeasurableSet (badEvent t i) := by
    have hi_meas (s : ℕ) : MeasurableSet {ω | i ∈ run.A s ω} := by
      have hset : {ω | i ∈ run.A s ω} = ⋃ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
          {ω | run.A s ω = S} := by ext ω; simp
      rw [hset]
      exact Finset.measurableSet_biUnion _ fun S _ ↦ ℱ.le s _ (run.A_meas s S)
    have hN_meas : Measurable (fun ω ↦ combPullCount run.A i t ω) :=
      Finset.measurable_fun_sum (range t) fun s _ ↦
        Measurable.ite (hi_meas s) measurable_const measurable_const
    have hS_meas : Measurable (fun ω ↦ combEmpSum run.A run.X i t ω) :=
      Finset.measurable_fun_sum (range t) fun s _ ↦
        Measurable.ite (hi_meas s)
          ((run.X_meas s i).mono (ℱ.le (s + 1))).measurable measurable_const
    have hM_meas : Measurable (fun ω ↦ combEmpMean run.A run.X i t ω) :=
      hS_meas.div (measurable_from_top.comp hN_meas)
    have hR_meas : Measurable (fun ω ↦ combConfRadius t (combPullCount run.A i t ω)) :=
      (measurable_of_countable (combConfRadius t)).comp hN_meas
    exact (measurableSet_le measurable_const hN_meas).inter
      (measurableSet_lt hR_meas (continuous_abs.measurable.comp (hM_meas.sub measurable_const)))
  have hbadRound_meas (t : ℕ) : MeasurableSet (badRound t) :=
    MeasurableSet.iUnion (hbad_meas t)
  -- Pathwise: at most K initialization rounds.
  have hinit_card (ω : Ω) : (initSet ω).card ≤ Fintype.card ι := by
    have hmap : ∀ t ∈ initSet ω, ∃ i : ι, i ∈ run.A t ω ∧ combPullCount run.A i t ω = 0 :=
      fun t ht ↦ run.init_rule t ω (mem_filter.mp ht).2
    choose pick hpick using hmap
    have hinj : ∀ (t1) (ht1 : t1 ∈ initSet ω) (t2) (ht2 : t2 ∈ initSet ω),
        pick t1 ht1 = pick t2 ht2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 heq
      set i := pick t1 ht1
      have h1 := hpick t1 ht1
      have h2 := hpick t2 ht2
      rw [← heq] at h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 1 ≤ combPullCount run.A i t2 ω :=
          calc 1 = combPullCount run.A i t1 ω + 1 := by rw [h1.2]
            _ = combPullCount run.A i (t1 + 1) ω := by rw [combPullCount_succ, ite_eq_left h1.1]
            _ ≤ combPullCount run.A i t2 ω := combPullCount_mono run.A i ω hlt
        omega
      · have hpos : 1 ≤ combPullCount run.A i t1 ω :=
          calc 1 = combPullCount run.A i t2 ω + 1 := by rw [h2.2]
            _ = combPullCount run.A i (t2 + 1) ω := by rw [combPullCount_succ, ite_eq_left h2.1]
            _ ≤ combPullCount run.A i t1 ω := combPullCount_mono run.A i ω hgt
        exact absurd hpos (by rw [show combPullCount run.A i t1 ω = 0 from h1.2]; norm_num)
    let g : initSet ω → ι := fun t ↦ pick t.1 t.2
    have hginj : Function.Injective g := fun ⟨t1, ht1⟩ ⟨t2, ht2⟩ heq ↦
      Subtype.ext (hinj t1 ht1 t2 ht2 heq)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
  -- Pathwise decomposition.
  have hpath (ω : Ω) :
      ∑ t ∈ range T, superArmGap μ SStar (run.A t ω) ≤
        B + (m : ℝ) * (Fintype.card ι : ℝ) +
          ∑ t ∈ range T, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω := by
    let G : Finset ℕ := (range T).filter (fun t ↦
      (∀ i : ι, 1 ≤ combPullCount run.A i t ω) ∧
      ω ∉ badRound t ∧
      0 < superArmGap μ SStar (run.A t ω))
    have hG_bd : ∑ t ∈ G, superArmGap μ SStar (run.A t ω) ≤ B := by
      refine hgood_bd ω G (filter_subset _ _) (fun t ht ↦ (mem_filter.mp ht).2.1)
        (fun t ht ↦ (mem_filter.mp ht).2.2.2) ?_
      intro t ht
      have hpos : ∀ i : ι, 1 ≤ combPullCount run.A i t ω := (mem_filter.mp ht).2.1
      have hnbad : ω ∉ badRound t := (mem_filter.mp ht).2.2.1
      have hconf (i : ι) :
          |combEmpMean run.A run.X i t ω - μ i| ≤ combConfRadius t (combPullCount run.A i t ω) := by
        by_contra hgt; push Not at hgt
        exact hnbad (mem_iUnion.mpr ⟨i, hpos i, hgt⟩)
      have hucb := run.ucb_rule t ω hpos
      have hlo : ∑ i ∈ SStar, μ i ≤
          ∑ i ∈ SStar,
            (combEmpMean run.A run.X i t ω + combConfRadius t (combPullCount run.A i t ω)) :=
        sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (hconf i)).1]
      have hhi : ∑ i ∈ run.A t ω,
            (combEmpMean run.A run.X i t ω + combConfRadius t (combPullCount run.A i t ω)) ≤
          ∑ i ∈ run.A t ω, (μ i + 2 * combConfRadius t (combPullCount run.A i t ω)) :=
        sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (hconf i)).2]
      have ht_le_T : t ≤ T := (mem_range.mp (mem_filter.mp ht).1).le
      have hrad_le (i : ι) :
          combConfRadius t (combPullCount run.A i t ω) ≤
            Real.sqrt (3 * Real.log (T : ℝ) / (2 * (combPullCount run.A i t ω : ℝ))) := by
        unfold combConfRadius
        refine Real.sqrt_le_sqrt ?_
        by_cases ht0 : t = 0
        · subst ht0; simp
          exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
            by_cases hT0 : T = 0
            · have hm := (mem_filter.mp ht).1; subst hT0; simp at hm
            · exact_mod_cast (by omega : 1 ≤ T)))) (by positivity)
        · gcongr
      calc superArmGap μ SStar (run.A t ω)
          ≤ 2 * ∑ i ∈ run.A t ω, combConfRadius t (combPullCount run.A i t ω) := by
            unfold superArmGap
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hhi
            rw [sum_add_distrib, sum_add_distrib] at hucb
            rw [sum_add_distrib] at hlo
            linarith
        _ ≤ 2 * ∑ i ∈ run.A t ω,
              Real.sqrt (3 * Real.log (T : ℝ) / (2 * (combPullCount run.A i t ω : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hrad_le i) (by norm_num)
    have hsplit : ∑ t ∈ range T, superArmGap μ SStar (run.A t ω) ≤
        ∑ t ∈ G, superArmGap μ SStar (run.A t ω) +
        ∑ t ∈ initSet ω, (m : ℝ) +
        ∑ t ∈ range T, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω := by
      have hterm (t : ℕ) (ht : t ∈ range T) :
          superArmGap μ SStar (run.A t ω) ≤
            (if t ∈ G then superArmGap μ SStar (run.A t ω) else 0) +
            (if t ∈ initSet ω then (m : ℝ) else 0) +
            (badRound t).indicator (fun _ ↦ (m : ℝ)) ω := by
        by_cases hinit : ∃ i : ι, combPullCount run.A i t ω = 0
        · have hm1 : t ∈ initSet ω := mem_filter.mpr ⟨ht, hinit⟩
          rw [ite_eq_left hm1]
          have : 0 ≤ if t ∈ G then superArmGap μ SStar (run.A t ω) else 0 := by
            split_ifs <;> [exact hgap_nonneg ω t; exact le_rfl]
          have : 0 ≤ (badRound t).indicator (fun _ ↦ (m : ℝ)) ω :=
            Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
          linarith [hgap_le_m ω t]
        · push Not at hinit
          have hpos : ∀ i : ι, 1 ≤ combPullCount run.A i t ω := fun i ↦ Nat.pos_of_ne_zero (hinit i)
          by_cases hbad : ω ∈ badRound t
          · rw [Set.indicator_of_mem hbad]
            have : 0 ≤ if t ∈ G then superArmGap μ SStar (run.A t ω) else 0 := by
              split_ifs <;> [exact hgap_nonneg ω t; exact le_rfl]
            have : 0 ≤ if t ∈ initSet ω then (m : ℝ) else 0 := by split_ifs <;> positivity
            linarith [hgap_le_m ω t]
          · by_cases hgp : 0 < superArmGap μ SStar (run.A t ω)
            · have hmG : t ∈ G := mem_filter.mpr ⟨ht, hpos, hbad, hgp⟩
              rw [ite_eq_left hmG]
              have : 0 ≤ if t ∈ initSet ω then (m : ℝ) else 0 := by split_ifs <;> positivity
              have : 0 ≤ (badRound t).indicator (fun _ ↦ (m : ℝ)) ω :=
                Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
              linarith
            · have hz : superArmGap μ SStar (run.A t ω) = 0 :=
                le_antisymm (not_lt.mp hgp) (hgap_nonneg ω t)
              rw [hz, ite_self]
              have : 0 ≤ if t ∈ initSet ω then (m : ℝ) else 0 := by split_ifs <;> positivity
              have : 0 ≤ (badRound t).indicator (fun _ ↦ (m : ℝ)) ω :=
                Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
              linarith
      calc ∑ t ∈ range T, superArmGap μ SStar (run.A t ω)
          ≤ ∑ t ∈ range T, ((if t ∈ G then superArmGap μ SStar (run.A t ω) else 0) +
              (if t ∈ initSet ω then (m : ℝ) else 0) +
              (badRound t).indicator (fun _ ↦ (m : ℝ)) ω) := sum_le_sum hterm
        _ = (∑ t ∈ range T, if t ∈ G then superArmGap μ SStar (run.A t ω) else 0) +
            (∑ t ∈ range T, if t ∈ initSet ω then (m : ℝ) else 0) +
            ∑ t ∈ range T, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω := by
            simp_rw [sum_add_distrib]
        _ = ∑ t ∈ G, superArmGap μ SStar (run.A t ω) +
            ∑ t ∈ initSet ω, (m : ℝ) +
            ∑ t ∈ range T, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω := by
            congr 1; congr 1
            · rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr (filter_subset _ _)]
            · rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr (filter_subset _ _)]
    have hinit_bd : ∑ t ∈ initSet ω, (m : ℝ) ≤ (m : ℝ) * (Fintype.card ι : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hinit_card ω)) (by positivity)
    linarith
  have hbad_int (t : ℕ) : Integrable ((badRound t).indicator (fun _ ↦ (m : ℝ))) P :=
    (integrable_const (m : ℝ)).indicator (hbadRound_meas t)
  have hbad_sum_le : ∑ t ∈ range T, ∫ ω, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω ∂P ≤
      4 * (m : ℝ) * (Fintype.card ι : ℝ) := by
    have hterm (t : ℕ) : ∫ ω, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω ∂P =
        (m : ℝ) * P.real (badRound t) := by
      rw [integral_indicator (hbadRound_meas t), setIntegral_const, smul_eq_mul, mul_comm]
    simp_rw [hterm, ← mul_sum]
    have hprob_t (t : ℕ) : P.real (badRound t) ≤
        if t = 0 then 0 else (Fintype.card ι : ℝ) * (2 / (t : ℝ) ^ 2) := by
      by_cases ht0 : t = 0
      · subst ht0
        have hemp : badRound 0 = ∅ := by
          ext ω; simp [badRound, badEvent, combPullCount]
        simp [hemp]
      · rw [ite_eq_right ht0]
        calc P.real (badRound t)
            ≤ ∑ i : ι, P.real (badEvent t i) := measureReal_iUnion_fintype_le (badEvent t)
          _ ≤ ∑ _i : ι, (2 / (t : ℝ) ^ 2) :=
              sum_le_sum fun i _ ↦ combUCB1_bad_event_prob_le run.X_meas run.X_mem run.X_mean
                run.A_meas i (Nat.pos_of_ne_zero ht0)
          _ = (Fintype.card ι : ℝ) * (2 / (t : ℝ) ^ 2) := by simp
    have hsum_prob : ∑ t ∈ range T, P.real (badRound t) ≤ 4 * (Fintype.card ι : ℝ) := by
      calc ∑ t ∈ range T, P.real (badRound t)
          ≤ ∑ t ∈ range T, (if t = 0 then (0 : ℝ) else (Fintype.card ι : ℝ) * (2 / (t : ℝ) ^ 2)) :=
            sum_le_sum fun t _ ↦ hprob_t t
        _ ≤ (Fintype.card ι : ℝ) * 2 * ∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ 2 := by
            have hsub : ∑ t ∈ range T,
                (if t = 0 then (0 : ℝ) else (Fintype.card ι : ℝ) * (2 / (t : ℝ) ^ 2)) =
                ∑ t ∈ Finset.Ico 1 T, (Fintype.card ι : ℝ) * (2 / (t : ℝ) ^ 2) := by
              cases T with
              | zero => simp
              | succ n =>
                have : Finset.Ico 1 (n + 1) = (range (n + 1)).erase 0 := by ext x; simp; omega
                have h0 : 0 ∈ range (n + 1) := by simp
                rw [this, ← add_sum_erase (range (n + 1)) _ h0]
                simp only [↓reduceIte, zero_add]
                exact sum_congr rfl fun t ht ↦ by rw [ite_eq_right (ne_of_mem_erase ht)]
            rw [hsub, mul_sum]
            calc ∑ t ∈ Finset.Ico 1 T, (Fintype.card ι : ℝ) * (2 / (t : ℝ) ^ 2)
                ≤ ∑ t ∈ Finset.Icc 1 T, (Fintype.card ι : ℝ) * (2 / (t : ℝ) ^ 2) :=
                  sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
                    rw [Finset.mem_Ico] at hx; exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.le⟩)
                    (fun _ _ _ ↦ by positivity)
              _ = _ := sum_congr rfl fun t _ ↦ by ring
        _ ≤ (Fintype.card ι : ℝ) * 2 * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_two T) (by positivity)
        _ = 4 * (Fintype.card ι : ℝ) := by ring
    nlinarith
  have hrhs_int : Integrable (fun ω ↦ B + (m : ℝ) * (Fintype.card ι : ℝ) +
      ∑ t ∈ range T, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω) P :=
    (integrable_const _).add (integrable_finsetSum _ fun t _ ↦ hbad_int t)
  calc ∫ ω, (∑ t ∈ range T, superArmGap μ SStar (run.A t ω)) ∂P
      ≤ ∫ ω, (B + (m : ℝ) * (Fintype.card ι : ℝ) +
          ∑ t ∈ range T, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω) ∂P :=
        integral_mono (integrable_finsetSum _ fun t _ ↦ hgap_int t) hrhs_int hpath
    _ = B + (m : ℝ) * (Fintype.card ι : ℝ) +
          ∑ t ∈ range T, ∫ ω, (badRound t).indicator (fun _ ↦ (m : ℝ)) ω ∂P := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun t _ ↦ hbad_int t),
          integral_const, integral_finsetSum _ fun t _ ↦ hbad_int t]
        simp
    _ ≤ B + 5 * (m : ℝ) * (Fintype.card ι : ℝ) := by linarith

/-- **Gap-dependent expected regret bound for `CombUCB1`** (`[kveton2015]`):
for any finite combinatorial semi-bandit over arbitrary feasible subsets `𝒜` of cardinality
at most `m` on an actual filtered probability space `(Ω, mΩ, P, ℱ)`,
`E[R_T] ≤ 900 * (∑_{i, Δ_i > 0} m / Δ_i) * log T + 5 * m * K` for all `T : ℕ`.
This statement differs from `[kveton2015]` by using the explicit rational peeling sequence
`β_k = 3^{-k}`, `α_k = 25 · 4^{-k}` (yielding constant `900`) and holding unconditionally for
all `T : ℕ` on arbitrary conditionally unbiased `[0, 1]` reward martingales. -/
@[main_result, cite kveton2015 "Theorem 1, gap-dependent CombUCB1 regret bound"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "900 * (sum m / Delta_i) * log T + 5 * m * K")]
theorem comb_ucb1_gap_dependent_regret_le {𝒜 : Finset (Finset ι)} {μ : ι → ℝ}
    {SStar : Finset ι} {m : ℕ} (hm : 1 ≤ m) (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1)
    (run : CombUCB1Run 𝒜 μ SStar m Ω P ℱ) (T : ℕ) :
    let sub : Finset ι := univ.filter (fun i ↦ 0 < combArmGap μ 𝒜 SStar i)
    ∫ ω, (∑ t ∈ range T, superArmGap μ SStar (run.A t ω)) ∂P ≤
      900 * (m : ℝ) * Real.log (T : ℝ) * (∑ i ∈ sub, 1 / combArmGap μ 𝒜 SStar i) +
        5 * (m : ℝ) * (Fintype.card ι : ℝ) := by
  intro sub
  refine comb_ucb1_expected_regret_le_of_good hμ run T ?_
  intro ω G hG_sub hpos hgp hucb
  by_cases hT : T ≤ 1
  · have hG_empty_or_zero : ∀ t ∈ G, superArmGap μ SStar (run.A t ω) ≤ 0 := by
      intro t ht
      have hlog0 : Real.log (T : ℝ) = 0 := by interval_cases T <;> simp
      have h := hucb t ht; simpa [hlog0] using h
    have hsum0 : ∑ t ∈ G, superArmGap μ SStar (run.A t ω) = 0 :=
      sum_eq_zero fun t ht ↦ le_antisymm (hG_empty_or_zero t ht) (hgp t ht).le
    rw [hsum0]
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := by interval_cases T <;> simp
    have hsub_nn : 0 ≤ ∑ i ∈ sub, 1 / combArmGap μ 𝒜 SStar i :=
      sum_nonneg fun i _ ↦ div_nonneg zero_le_one (combArmGap_nonneg i)
    positivity
  · push Not at hT
    refine combUCB1_peeling_regret_le hm hT (fun t ↦ run.A t ω) (superArmGap μ SStar)
      G sub (combArmGap μ 𝒜 SStar)
      (fun t _ ↦ run.card_le _ (run.A_mem t ω))
      (fun t ht i hi ↦ mem_filter.mpr ⟨mem_univ i,
        (combArmGap_le_superArmGap (run.A_mem t ω) hi (hgp t ht)).1⟩)
      hgp
      (fun t ht i _ ↦ hpos t ht i)
      (fun i hi ↦ (mem_filter.mp hi).2)
      (fun t ht i hi ↦ (combArmGap_le_superArmGap (run.A_mem t ω) hi (hgp t ht)).2)
      hucb

/-- **Gap-independent expected regret bound for `CombUCB1`** (`[kveton2015]`):
for any finite combinatorial semi-bandit over arbitrary feasible subsets `𝒜` of cardinality
at most `m` on an actual filtered probability space `(Ω, mΩ, P, ℱ)`,
`E[R_T] ≤ 60 * √(m * K * T * log T) + 5 * m * K` for all `T : ℕ`.
This statement differs from `[kveton2015]` by using the explicit constant `60` from the
rational peeling sequence `β_k = 3^{-k}`, `α_k = 25 · 4^{-k}` and holding unconditionally
for all `T : ℕ` on arbitrary conditionally unbiased `[0, 1]` reward martingales. -/
@[main_result, cite kveton2015 "Theorem 2, gap-independent CombUCB1 regret bound"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "60 * sqrt(m * K * T * log T) + 5 * m * K")]
theorem comb_ucb1_gap_independent_regret_le {𝒜 : Finset (Finset ι)} {μ : ι → ℝ}
    {SStar : Finset ι} {m : ℕ} (hm : 1 ≤ m) (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1)
    (run : CombUCB1Run 𝒜 μ SStar m Ω P ℱ) (T : ℕ) :
    ∫ ω, (∑ t ∈ range T, superArmGap μ SStar (run.A t ω)) ∂P ≤
      60 * Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) +
        5 * (m : ℝ) * (Fintype.card ι : ℝ) := by
  refine comb_ucb1_expected_regret_le_of_good hμ run T ?_
  intro ω G hG_sub hpos hgp hucb
  by_cases hT : T ≤ 1
  · have hsum0 : ∑ t ∈ G, superArmGap μ SStar (run.A t ω) = 0 :=
      sum_eq_zero fun t ht ↦ le_antisymm
        (by have hlog0 : Real.log (T : ℝ) = 0 := by interval_cases T <;> simp
            simpa [hlog0] using hucb t ht)
        (hgp t ht).le
    rw [hsum0]; positivity
  · push Not at hT
    by_cases hK : Fintype.card ι = 0
    · have : ∀ t ∈ G, run.A t ω = ∅ := fun t _ ↦ by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i _; exact (Fintype.card_eq_zero_iff.mp hK).elim i
      have hS0 : SStar = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i _; exact (Fintype.card_eq_zero_iff.mp hK).elim i
      have hsum0 : ∑ t ∈ G, superArmGap μ SStar (run.A t ω) = 0 :=
        sum_eq_zero fun t ht ↦ by simp [superArmGap, this t ht, hS0]
      rw [hsum0]; positivity
    · have hK_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero hK
      have hT_pos : (0 : ℝ) < T := by positivity
      have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      set ε : ℝ := 30 * Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ))
      have hε_pos : 0 < ε := by positivity
      let Gsmall : Finset ℕ := G.filter (fun t ↦ superArmGap μ SStar (run.A t ω) ≤ ε)
      let Gbig : Finset ℕ := G.filter (fun t ↦ ε < superArmGap μ SStar (run.A t ω))
      have hsplit : ∑ t ∈ G, superArmGap μ SStar (run.A t ω) =
          ∑ t ∈ Gsmall, superArmGap μ SStar (run.A t ω) +
          ∑ t ∈ Gbig, superArmGap μ SStar (run.A t ω) := by
        rw [← sum_filter_add_sum_filter_not G (fun t ↦ superArmGap μ SStar (run.A t ω) ≤ ε)]
        congr 2; ext t; simp [Gbig]
      have hsmall_bd : ∑ t ∈ Gsmall, superArmGap μ SStar (run.A t ω) ≤ (T : ℝ) * ε := by
        calc ∑ t ∈ Gsmall, superArmGap μ SStar (run.A t ω)
            ≤ ∑ _t ∈ Gsmall, ε := sum_le_sum fun t ht ↦ (mem_filter.mp ht).2
          _ = (Gsmall.card : ℝ) * ε := by simp
          _ ≤ (T : ℝ) * ε := by
              refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
              have hcard : Gsmall.card ≤ T :=
                (Finset.card_le_card ((filter_subset _ _).trans hG_sub)).trans_eq (by simp)
              exact_mod_cast hcard
      have hbig_bd : ∑ t ∈ Gbig, superArmGap μ SStar (run.A t ω) ≤
          900 * (m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / ε := by
        have hpeel := combUCB1_peeling_regret_le hm hT (fun t ↦ run.A t ω) (superArmGap μ SStar)
          Gbig univ (fun _ ↦ ε)
          (fun t _ ↦ run.card_le _ (run.A_mem t ω))
          (fun _ _ _ _ ↦ mem_univ _)
          (fun t ht ↦ hgp t (mem_filter.mp ht).1)
          (fun t ht i _ ↦ hpos t (mem_filter.mp ht).1 i)
          (fun _ _ ↦ hε_pos)
          (fun t ht _ _ ↦ (mem_filter.mp ht).2.le)
          (fun t ht ↦ hucb t (mem_filter.mp ht).1)
        calc ∑ t ∈ Gbig, superArmGap μ SStar (run.A t ω)
            ≤ 900 * (m : ℝ) * Real.log (T : ℝ) * ∑ _i : ι, 1 / ε := hpeel
          _ = 900 * (m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / ε := by
              simp [card_univ]; ring
      have hbalance : (T : ℝ) * ε =
          30 * Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
        dsimp [ε]
        have hsq : (T : ℝ) *
            Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ)) =
            Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
          calc (T : ℝ) * Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ))
              = Real.sqrt ((T : ℝ) ^ 2) *
                  Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ)) := by
                rw [Real.sqrt_sq hT_pos.le]
            _ = Real.sqrt ((T : ℝ) ^ 2 *
                  ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ))) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
            _ = Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
                congr 1; field_simp [hT_pos.ne']
        linarith
      have hbalance2 : 900 * (m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / ε =
          30 * Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
        rw [div_eq_iff hε_pos.ne']
        have hprod :
            30 * Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) * ε =
            900 * (Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ)) *
              Real.sqrt ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ))) := by
          dsimp [ε]; ring
        rw [hprod, ← Real.sqrt_mul (by positivity)]
        have hsimp :
            (m : ℝ) * (Fintype.card ι : ℝ) * (T : ℝ) * Real.log (T : ℝ) *
              ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ) / (T : ℝ)) =
            ((m : ℝ) * (Fintype.card ι : ℝ) * Real.log (T : ℝ)) ^ 2 := by
          field_simp [hT_pos.ne']
        rw [hsimp, Real.sqrt_sq (by positivity)]; ring
      linarith

end Probability

end CombinatorialBandits

attribute [nolint provenance taxonomy]
  CombUCB1Run.mk.injEq CombUCB1Run.mk.inj CombUCB1Run.mk.sizeOf_spec
  CombUCB1Run.X_meas CombUCB1Run.X_mem CombUCB1Run.X_mean
  CombUCB1Run.A_meas CombUCB1Run.A_mem CombUCB1Run.card_le
  CombUCB1Run.SStar_mem CombUCB1Run.SStar_opt CombUCB1Run.init_rule CombUCB1Run.ucb_rule
  integral_exp_indicator_martingale_le combUCB1_bad_event_prob_le

end OptimizationDynamics.OnlineLearning
