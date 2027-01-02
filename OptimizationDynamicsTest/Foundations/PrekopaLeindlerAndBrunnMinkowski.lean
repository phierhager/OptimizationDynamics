/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.Integral.PrekopaLeindlerAndBrunnMinkowski
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for Prékopa–Leindler, Brunn–Minkowski & Minkowski Content Isoperimetric

Sharp concrete checks:
1. **Exact Brunn–Minkowski equality** on homothetic cubes `[0, 1]^3` and `[0, 2]^3`
   in `Fin 3 → ℝ` (`1 + 2 = 3`).
2. **Exact Minkowski content isoperimetric saturation** on the unit ball in
   `EuclideanSpace ℝ (Fin 3)` (`lim_{ε → 0⁺} (μ(B_1 + B_ε) - μ(B_1)) / ε = 3 μ(B_1)`).
3. **Log-concavity of Gaussian marginal** on `ℝ × ℝ` via `prekopa_marginal_logConcave`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace OptimizationDynamics.Test.Foundations.PrekopaLeindlerAndBrunnMinkowski

open OptimizationDynamics.Foundations.MeasureTheory.PrekopaLeindlerAndBrunnMinkowski

/-- **Exact Brunn–Minkowski equality** on homothetic cubes `[0, 1]^3` and `[0, 2]^3`
in `Fin 3 → ℝ`: `1 + 2 = 3` and `brunn_minkowski_add` holds with equality. -/
theorem brunn_minkowski_cube_eq :
    let Q1 : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
    let Q2 : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 2
    let d : ℝ := (Module.finrank ℝ (Fin 3 → ℝ) : ℝ)
    volume Q1 ^ (1 / d) + volume Q2 ^ (1 / d) ≤ volume (Q1 + Q2) ^ (1 / d) ∧
    volume Q1 ^ (1 / d) + volume Q2 ^ (1 / d) = 3 ∧
    volume (Q1 + Q2) ^ (1 / d) = 3 := by
  intro Q1 Q2 d
  have hd : 0 < Module.finrank ℝ (Fin 3 → ℝ) := by simp
  have hd_eq : d = 3 := by simp [d]
  have hQ1_m : MeasurableSet Q1 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ2_m : MeasurableSet Q2 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ1_ne : Q1.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hQ2_ne : Q2.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hsum_eq : Q1 + Q2 = Set.univ.pi fun _ ↦ Icc (0 : ℝ) 3 := by
    ext x; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩ i _
      exact ⟨add_nonneg (ha i trivial).1 (hb i trivial).1,
             by change a i + b i ≤ 3; linarith [(ha i trivial).2, (hb i trivial).2]⟩
    · intro hx
      refine ⟨(1 / 3 : ℝ) • x, fun i _ ↦ ?_, (2 / 3 : ℝ) • x, fun i _ ↦ ?_, ?_⟩
      · exact ⟨mul_nonneg (by norm_num) (hx i trivial).1,
               by change (1 / 3 : ℝ) * x i ≤ 1; linarith [(hx i trivial).2]⟩
      · exact ⟨mul_nonneg (by norm_num) (hx i trivial).1,
               by change (2 / 3 : ℝ) * x i ≤ 2; linarith [(hx i trivial).2]⟩
      · ext i; simp; ring
  have hvol : ∀ c : ℝ, 0 ≤ c →
      volume (Set.univ.pi fun _ : Fin 3 ↦ Icc (0 : ℝ) c) = ENNReal.ofReal (c ^ 3) := fun c hc ↦ by
    change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi fun _ ↦ Icc 0 c) = _
    rw [Measure.pi_pi]; simp [Real.volume_Icc, ENNReal.ofReal_pow hc]
  have hroot : ∀ c : ℝ, 0 ≤ c → (ENNReal.ofReal (c ^ 3)) ^ (1 / d) = ENNReal.ofReal c :=
    fun c hc ↦ by
      rw [hd_eq, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hc 3) (by norm_num),
          ← Real.rpow_natCast c, ← Real.rpow_mul hc]
      norm_num
  have h1 : volume Q1 ^ (1 / d) = 1 := by
    rw [hvol 1 zero_le_one, hroot 1 zero_le_one, ENNReal.ofReal_one]
  have h2 : volume Q2 ^ (1 / d) = 2 := by
    rw [hvol 2 (by norm_num), hroot 2 (by norm_num)]; norm_num
  have h3 : volume (Q1 + Q2) ^ (1 / d) = 3 := by
    rw [hsum_eq, hvol 3 (by norm_num), hroot 3 (by norm_num)]; norm_num
  refine ⟨brunn_minkowski_add volume hd hQ1_m hQ2_m hQ1_ne hQ2_ne, ?_, h3⟩
  rw [h1, h2]; norm_num

/-- **Exact Minkowski content isoperimetric saturation** on the unit ball in
`EuclideanSpace ℝ (Fin 3)` (for ANY additive Haar measure `μ` on `EuclideanSpace ℝ (Fin 3)`!):
`lim_{ε → 0⁺} (μ(B_1 + B_ε) - μ(B_1)) / ε = 3 μ(B_1) = 3 μ(B_1)^{1/3} μ(B_1)^{2/3}`. -/
theorem minkowski_isoperimetric_ball3_eq
    [MeasurableSpace (EuclideanSpace ℝ (Fin 3))] [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure] :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) *
      μ B ^ (1 / d) * μ B ^ ((d - 1) / d) ≤
      Filter.liminf (fun ε : ℝ ↦ (μ (B + Metric.ball 0 ε) - μ B) / ENNReal.ofReal ε)
        (𝓝[>] 0) ∧
    Tendsto (fun ε : ℝ ↦ (μ (B + Metric.ball 0 ε) - μ B) / ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 (3 * μ B)) ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) *
      μ B ^ (1 / d) * μ B ^ ((d - 1) / d) = 3 * μ B := by
  intro B d
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hd_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by omega
  have hd_eq : d = 3 := by simp [d, hfin]
  have hB_fin : μ B < ⊤ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).measure_lt_top
    |>.trans_le' (measure_mono Metric.ball_subset_closedBall)
  have hlim_lb := minkowski_content_isoperimetric μ hd_pos
    Metric.isOpen_ball.measurableSet ⟨0, Metric.mem_ball_self one_pos⟩ hB_fin
  have hball_add : ∀ ε : ℝ, 0 < ε →
      B + Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ε =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + ε) := fun ε hε ↦ by
    ext x; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at ha hb ⊢
      exact (norm_add_le a b).trans_lt (add_lt_add ha hb)
    · intro hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      refine ⟨(1 / (1 + ε)) • x, ?_, (ε / (1 + ε)) • x, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_lt_mul_of_pos_left hx (by positivity : 0 < 1 / (1 + ε))
        rwa [one_div_mul_cancel (by linarith)] at this
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_lt_mul_of_pos_left hx (by positivity : 0 < ε / (1 + ε))
        rwa [div_mul_cancel₀ _ (by linarith)] at this
      · dsimp only; rw [← add_smul, ← add_div, div_self (by linarith), one_smul]
  have hquot_eq : ∀ ε : ℝ, 0 < ε →
      (μ (B + Metric.ball 0 ε) - μ B) / ENNReal.ofReal ε =
        ENNReal.ofReal (3 + 3 * ε + ε ^ 2) * μ B := fun ε hε ↦ by
    rw [hball_add ε hε, Measure.addHaar_ball_of_pos μ 0 (by linarith), hfin]
    have hsub : ENNReal.ofReal ((1 + ε) ^ 3) * μ B - μ B =
        ENNReal.ofReal ((1 + ε) ^ 3 - 1) * μ B := by
      calc ENNReal.ofReal ((1 + ε) ^ 3) * μ B - μ B
          = ENNReal.ofReal ((1 + ε) ^ 3) * μ B - ENNReal.ofReal 1 * μ B := by simp
        _ = (ENNReal.ofReal ((1 + ε) ^ 3) - ENNReal.ofReal 1) * μ B :=
            (ENNReal.sub_mul (fun _ _ ↦ hB_fin.ne)).symm
        _ = ENNReal.ofReal ((1 + ε) ^ 3 - 1) * μ B := by
            rw [← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hsub, show (1 + ε) ^ 3 - 1 = (3 + 3 * ε + ε ^ 2) * ε by ring,
        ENNReal.ofReal_mul (by nlinarith),
        mul_comm _ (ENNReal.ofReal ε), mul_assoc,
        mul_comm (ENNReal.ofReal ε),
        ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top]
  have htend : Tendsto (fun ε : ℝ ↦ (μ (B + Metric.ball 0 ε) - μ B) / ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 (3 * μ B)) := by
    have hpoly : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (3 + 3 * ε + ε ^ 2) * μ B)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal 3 * μ B)) := by
      have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (3 + 3 * ε + ε ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h0 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (3 + 3 * ε + ε ^ 2))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal 3)) := by
        have h := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h
      exact ENNReal.Tendsto.mul_const h0 (Or.inr hB_fin.ne)
    have h3 : ENNReal.ofReal 3 = (3 : ℝ≥0∞) := by norm_num
    rw [h3] at hpoly
    exact hpoly.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      (hquot_eq ε hε).symm)
  have heq_sat : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) *
      μ B ^ (1 / d) * μ B ^ ((d - 1) / d) = 3 * μ B := by
    rw [hfin, hd_eq, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hlim_lb, htend, heq_sat⟩

/-- **Log-concavity of the 2D standard Gaussian marginal** on `ℝ × ℝ` via
`prekopa_marginal_logConcave`. -/
theorem gaussian_marginal_logConcave {x₁ x₂ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
    (∫⁻ y : ℝ, φ (x₁, y)) ^ (1 - lam) * (∫⁻ y : ℝ, φ (x₂, y)) ^ lam ≤
      ∫⁻ y : ℝ, φ ((1 - lam) * x₁ + lam * x₂, y) := by
  intro φ
  have hφ_m : Measurable φ :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (by fun_prop))
  have hlog : ∀ (a₁ a₂ b₁ b₂ t : ℝ), 0 < t → t < 1 →
      φ (a₁, b₁) ^ (1 - t) * φ (a₂, b₂) ^ t ≤
        φ ((1 - t) • a₁ + t • a₂, (1 - t) • b₁ + t • b₂) := fun a₁ a₂ b₁ b₂ t ht0 ht1 ↦ by
    dsimp [φ]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (sub_pos.mpr ht1).le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht0.le,
        ← Real.exp_mul, ← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsq : ∀ u v : ℝ, ((1 - t) * u + t * v) ^ 2 ≤ (1 - t) * u ^ 2 + t * v ^ 2 := fun u v ↦ by
      have : (1 - t) * u ^ 2 + t * v ^ 2 - ((1 - t) * u + t * v) ^ 2 =
          t * (1 - t) * (u - v) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ht0.le (sub_pos.mpr ht1).le) (sq_nonneg (u - v))]
    linarith [hsq a₁ a₂, hsq b₁ b₂]
  simpa [smul_eq_mul] using prekopa_marginal_logConcave volume hφ_m hlog hlam0 hlam1

end OptimizationDynamics.Test.Foundations.PrekopaLeindlerAndBrunnMinkowski
