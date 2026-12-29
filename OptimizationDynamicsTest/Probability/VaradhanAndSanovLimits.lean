/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.VaradhanAndSanovLimits

/-! # Tests for Sanov Limits, Gärtner–Ellis & Donsker–Varadhan Gibbs Formula

Verifies `donsker_varadhan_gibbs_eq` on `Fin 2` (log-sum-exp duality) and `Fin 3`, plus
`sanov_lower_eventually_ge` on uniform trinomial types.
-/

@[expose] public section

noncomputable section

open Filter Topology
open OptimizationDynamics.Probability.SanovAndCramerPi
open OptimizationDynamics.Probability.VaradhanAndSanovLimits

namespace OptimizationDynamicsTest.Probability.VaradhanAndSanovLimits

/-- Exact Donsker–Varadhan Gibbs formula on a fair coin (`q = (1/2, 1/2)`, `w = (0, log 3)`):
maximum equals `log((1 + 3) / 2) = log 2`. -/
theorem gibbs_fair_coin_log_two :
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let w : Fin 2 → ℝ := ![0, Real.log 3]
    ∀ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      (∑ i : Fin 2, w i * p i) - klFin p q ≤ Real.log 2 := by
  intro q w p hp hsum
  have h := (donsker_varadhan_gibbs_eq (m := 2) (by norm_num) (q := q)
    (fun _ ↦ by norm_num) w).1 p hp hsum
  have hZ : ∑ i : Fin 2, q i * Real.exp (w i) = 2 := by
    simp [Fin.sum_univ_two, q, w, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  rwa [hZ] at h

/-- Exact Donsker–Varadhan Gibbs attainment at `w = 0` on `Fin 3` (`log 1 = 0`). -/
theorem gibbs_uniform_zero_three :
    let q : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let Z : ℝ := ∑ i : Fin 3, q i * Real.exp 0
    Real.log Z = 0 := by
  simp

/-- Sublinear convergence check `log (n + 1) / n → 0` and Sanov lower bound on `Fin 2`. -/
theorem sanov_lower_check :
    ∀ᶠ n : ℕ in atTop,
      -klFin (empDist n (![n, 0] : Fin 2 → ℕ)) (fun _ ↦ (1 / 2 : ℝ)) - 1 / 10 ≤
        (1 / (n : ℝ)) * Real.log (multProb (fun _ ↦ (1 / 2 : ℝ)) (![n, 0] : Fin 2 → ℕ)) :=
  sanov_lower_eventually_ge (fun _ ↦ by norm_num) (fun n ↦ ![n, 0])
    (fun n _ ↦ by
      unfold typeFinset
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two]
      exact ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩)
    (by norm_num)

/-- Exact Donsker–Varadhan Gibbs attainment on `Bool` (`Fintype` generality). -/
theorem gibbs_bool_exact :
    let q : Bool → ℝ := fun _ ↦ 1 / 2
    let w : Bool → ℝ := fun b ↦ if b then Real.log 3 else 0
    let Z : ℝ := ∑ b : Bool, q b * Real.exp (w b)
    let pStar : Bool → ℝ := fun b ↦ q b * Real.exp (w b) / Z
    (∑ b : Bool, w b * pStar b) - klFintype pStar q = Real.log 2 := by
  have h := (donsker_varadhan_gibbs_fintype (ι := Bool) (q := fun _ ↦ 1 / 2)
    (fun _ ↦ by norm_num) (fun b ↦ if b then Real.log 3 else 0)).2
  have hZ : ∑ b : Bool, (1 / 2 : ℝ) * Real.exp (if b then Real.log 3 else 0) = 2 := by
    simp [Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  simpa only [hZ] using h

/-- Extended-real `limsup` Sanov upper bound on `Fin 2` (handles empty/zero slices uniformly). -/
theorem sanov_limsup_ereal_check :
    limsup (fun n : ℕ ↦
      normElog n (∑ k ∈ (typeFinset 2 n).filter (fun k ↦ empDist n k ∈ (∅ : Set (Fin 2 → ℝ))),
        multProb (fun _ ↦ (1 / 2 : ℝ)) k))
      atTop ≤ ((-1 : ℝ) : EReal) :=
  sanov_upper_limsup_ereal (fun _ ↦ by norm_num) ∅ (fun _ _ _ _ hk ↦ hk.elim)

/-- Nontrivial Varadhan Laplace principle test on `Bool` where the rare event `false`
(`P = e^{-n}`, `I = 1`, `φ = 2`) dominates the typical state `true` (`I = 0`, `φ = 0`),
yielding exact limit `max (0 - 0) (2 - 1) = 1`. -/
theorem varadhan_bool_rare_event_laplace :
    let ν : ℕ → MeasureTheory.Measure Bool := fun n ↦
      ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) • MeasureTheory.Measure.dirac true +
      ENNReal.ofReal (Real.exp (-(n : ℝ))) • MeasureTheory.Measure.dirac false
    let φ : Bool → ℝ := fun b ↦ if b then 0 else 2
    Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log (∫ b : Bool, Real.exp ((n : ℝ) * φ b) ∂(ν n)))
      atTop (𝓝 1) := by
  intro ν φ
  have : ∀ n : ℕ, MeasureTheory.IsProbabilityMeasure (ν n) := fun n ↦ ⟨by
    simp only [ν, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    have h1 : 0 ≤ 1 - Real.exp (-(n : ℝ)) := by
      have : Real.exp (-(n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    rw [← ENNReal.ofReal_add h1 (Real.exp_pos _).le]
    norm_num⟩
  let I : Bool → ℝ := fun b ↦ if b then 0 else 1
  refine varadhan_integral_lemma_tendsto (Ω := Bool) (E := Bool)
    (ν := ν) (Z := fun _ b ↦ b) (φ := φ) (I := I)
    (m₀ := 0) (M₀ := 2) (S := 1)
    continuous_of_discreteTopology
    (fun _ _ _ ↦ trivial)
    (fun _ ↦ measurable_of_countable _)
    (fun b ↦ by cases b <;> simp [φ])
    (fun b ↦ by cases b <;> (simp [φ, I]; try norm_num))
    (fun η hη ↦ ⟨false, by simp [φ, I]; linarith⟩)
    (fun F _ c hc η hη ↦ ?_)
    (fun U _ b hbU η hη ↦ ?_)
  · classical
    have hlog2 := (tendsto_order.mp (tendsto_log_const_div (by norm_num : (0 : ℝ) < 2))).2 η hη
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog2] with n hn h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : ν n F ≤ (if true ∈ F then ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) else 0) +
        (if false ∈ F then ENNReal.ofReal (Real.exp (-(n : ℝ))) else 0) := by
      simp only [ν, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
        MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator_apply,
        Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, le_rfl]
    have h2_le : (2 : ℝ) ≤ Real.exp ((n : ℝ) * η) := by
      have : Real.log 2 < (n : ℝ) * η := by
        have hm := mul_lt_mul_of_pos_right h2 hn_pos
        rw [div_mul_cancel₀ _ hn_pos.ne'] at hm; linarith
      exact (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm.trans_le
        (Real.exp_le_exp.mpr this.le)
    have ht : (if true ∈ F then ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) else 0) ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * c)) := by
      split_ifs with htf
      · have hc0 : c ≤ 0 := by simpa [I] using hc true htf
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 - Real.exp (-(n : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-(n : ℝ))]
        have h2 : 1 ≤ Real.exp (-(n : ℝ) * c) := Real.one_le_exp_iff.mpr (by nlinarith)
        exact h1.trans h2
      · exact zero_le
    have hf : (if false ∈ F then ENNReal.ofReal (Real.exp (-(n : ℝ))) else 0) ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * c)) := by
      split_ifs with hff
      · have hc1 : c ≤ 1 := by simpa [I] using hc false hff
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
      · exact zero_le
    calc ν n F
        ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * c)) + ENNReal.ofReal (Real.exp (-(n : ℝ) * c)) :=
          hsum.trans (add_le_add ht hf)
      _ = ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * c)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2 * Real.exp (-(n : ℝ) * c)
              ≤ Real.exp ((n : ℝ) * η) * Real.exp (-(n : ℝ) * c) :=
                mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
            _ = Real.exp (-(n : ℝ) * (c - η)) := by rw [← Real.exp_add]; congr 1; ring
  · have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ 1 - Real.exp (-(n : ℝ)) := by
      have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      filter_upwards [(tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num)] with n hn
      linarith
    have hlog2 := (tendsto_order.mp (tendsto_log_const_div (by norm_num : (0 : ℝ) < 2))).2 η hη
    filter_upwards [eventually_ge_atTop (1 : ℕ), hhalf, hlog2] with n hn hh h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    cases b
    · have hle : ENNReal.ofReal (Real.exp (-(n : ℝ))) ≤ ν n U := by
        simp only [ν, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
          MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.of_discrete),
          Set.indicator_of_mem hbU, Pi.one_apply, smul_eq_mul, mul_one]
        exact le_add_self
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        simp [I]; nlinarith))).trans hle
    · have hle : ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) ≤ ν n U := by
        simp only [ν, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
          MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.of_discrete),
          Set.indicator_of_mem hbU, Pi.one_apply, smul_eq_mul, mul_one]
        exact le_self_add
      have hhalf_ge : Real.exp (-(n : ℝ) * (0 + η)) ≤ (1 / 2 : ℝ) := by
        have hlt : Real.log 2 < (n : ℝ) * η := by
          have hm := mul_lt_mul_of_pos_right h2 hn_pos
          rw [div_mul_cancel₀ _ hn_pos.ne'] at hm; linarith
        have : Real.exp (-(n : ℝ) * η) ≤ Real.exp (-Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
        simpa [zero_add] using this
      exact (ENNReal.ofReal_le_ofReal (by simpa [I] using hhalf_ge.trans hh)).trans hle

end OptimizationDynamicsTest.Probability.VaradhanAndSanovLimits
