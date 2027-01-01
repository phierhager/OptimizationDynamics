/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.MultidimContinuity
import OptimizationDynamics.Transport.MultidimBrenier
import OptimizationDynamics.Meta.Provenance

/-!
# Benamou–Brenier Dynamic Optimal Transport Action Bounds

Connects the multidimensional weak continuity equation `IsWeakFokkerPlanck`
(`MultidimContinuity.lean`) and Brenier–McCann displacement interpolation
(`MultidimBrenier.lean`) to the dynamic Benamou–Brenier kinetic action functional
(Benamou–Brenier 2000; `[ambrosio2008]`, Chapter 8; `[villani2009]`, Chapter 7):

1. **Kinetic action functional (`benamouBrenierAction`)**:
   `A(μ, v) := ∫⁻ t in Icc 0 1, ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2) dμ_t(x) dt : ℝ≥0∞`,
   avoiding Bochner nonintegrability defaults.
2. **Barycentric velocity `L²` action bound (`barycentric_velocity_action_le`)**:
   Using elementary truncation `g_n(y) = max (-n) (min n (w_i y))`, AM–GM, and monotone
   convergence (`lintegral_iSup`), the Radon–Nikodym barycentric velocity of any pushforward flow
   `γ t # μ₀` satisfies `∫⁻ ‖v t‖² dμ_t ≤ ∫⁻ ‖u‖² dμ₀`.
3. **Geodesic attainment (`benamou_brenier_geodesic_attains`)**:
   For any `μ₀, ν ∈ P₂(ℝ^d)` with `μ₀ ≪ volume`, the Brenier–McCann geodesic `μ_geo` and its
   barycentric velocity `v` solve `IsWeakFokkerPlanck μ_geo v 0 univ` and satisfy
   `benamouBrenierAction μ_geo v ≤ wassersteinTwoCost μ₀ ν`.
4. **Hamilton–Jacobi dual lower bound (`benamou_brenier_hj_dual_lower_bound`)**:
   Any `TimeBoundedC2Test` subsolution of `∂_t φ + (1/2) ‖∇ φ‖² ≤ 0` on `[0, 1] × ℝ^d` yields
   `2 * (∫ φ(1, ·) dμ₁ - ∫ φ(0, ·) dμ₀) ≤ (benamouBrenierAction μ v).toReal` along every weak
   continuity curve `(μ, v)` with finite action.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Gradient

namespace OptimizationDynamics.BenamouBrenier

section ActionDefinition

/-- Dynamic Benamou–Brenier kinetic energy action on `[0, 1]` valued in `ℝ≥0∞`:
`∫⁻ t in Icc 0 1, ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2) dμ_t(x)`. -/
def benamouBrenierAction {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1,
    ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2) ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))

/-- Action monotonicity under pointwise `L²`-slice domination on `[0, 1]`. -/
lemma benamouBrenierAction_le_of_slice_le {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0∞}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2) ∂(μ t : Measure (EuclideanSpace ℝ (Fin d))) ≤ C) :
    benamouBrenierAction μ v ≤ C := by
  unfold benamouBrenierAction
  calc ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2) ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))
      ≤ ∫⁻ _t in Set.Icc (0 : ℝ) 1, C := setLIntegral_mono' measurableSet_Icc h
    _ = C * volume (Set.Icc (0 : ℝ) 1) := by rw [setLIntegral_const]
    _ = C := by simp [Real.volume_Icc]

end ActionDefinition

section BarycentricVelocityAndAction

private lemma isFiniteMeasure_withDensity_ofReal_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → ℝ} (hw : Integrable w μ) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_of_le_of_lt
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (le_abs_self (w x)))
    (by
      have hfin := hw.hasFiniteIntegral
      change ∫⁻ x, ‖w x‖ₑ ∂μ < ∞ at hfin
      simpa only [← Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal (abs_nonneg _),
        Real.norm_eq_abs] using hfin)

private lemma integral_mul_rnDeriv_pushforward {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ]
    {T : α → β} (hT : Measurable T)
    {w : α → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (_hw_meas : Measurable w) (hw_int : Integrable w μ)
    {g : β → ℝ} (hg_meas : Measurable g) (_hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    let ν : Measure β := (μ.withDensity fun x ↦ ENNReal.ofReal (w x)).map T
    let μT : Measure β := μ.map T
    ∫ y, g y * (ν.rnDeriv μT y).toReal ∂μT = ∫ x, g (T x) * w x ∂μ := by
  intro ν μT
  have hfin_wd : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
    isFiniteMeasure_withDensity_ofReal_integrable hw_int
  have hfin_ν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ T
  have hfin_μT : IsFiniteMeasure μT := Measure.isFiniteMeasure_map μ T
  have h_ac_wd : μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) ≪ μ :=
    withDensity_absolutelyContinuous _ _
  have h_ac : ν ≪ μT := h_ac_wd.map hT
  have h_eq1 : ∫ y, g y * (ν.rnDeriv μT y).toReal ∂μT = ∫ y, g y ∂ν := by
    have h_rn := integral_rnDeriv_smul (μ := ν) (ν := μT) h_ac (f := g)
    rw [← h_rn]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, mul_comm]
  have h_eq2 : ∫ y, g y ∂ν = ∫ x, g (T x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    dsimp only [ν]
    exact integral_map hT.aemeasurable hg_meas.aestronglyMeasurable
  have h_eq3 : ∫ x, g (T x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫ x, g (T x) * w x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, mul_comm]
  exact (h_eq1.trans h_eq2).trans h_eq3

/-- Elementary truncation `clampSym M t := max (-M) (min M t)`. -/
private def clampSym (M t : ℝ) : ℝ := max (-M) (min M t)

private lemma clampSym_abs_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampSym M t| ≤ M := by
  dsimp only [clampSym]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampSym_sq_le_mul {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    clampSym M t ^ 2 ≤ clampSym M t * t := by
  dsimp only [clampSym]
  rcases le_total t (-M) with h1 | h1
  · have hmin : min M t = t := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1]
    nlinarith
  · rcases le_total t M with h2 | h2
    · have hmin : min M t = t := min_eq_right h2
      rw [hmin, max_eq_right h1]
      ring_nf; exact le_rfl
    · have hmin : min M t = M := min_eq_left h2
      rw [hmin, max_eq_right (by linarith)]
      nlinarith

private lemma clampSym_sq_mono {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hle : M₁ ≤ M₂) (t : ℝ) :
    clampSym M₁ t ^ 2 ≤ clampSym M₂ t ^ 2 := by
  have h1 : |clampSym M₁ t| ≤ |clampSym M₂ t| := by
    dsimp only [clampSym]
    rcases le_total t (-M₂) with ha | ha
    · rw [show min M₁ t = t from min_eq_right (by linarith),
        show max (-M₁) t = -M₁ from max_eq_left (by linarith),
        show min M₂ t = t from min_eq_right (by linarith),
        show max (-M₂) t = -M₂ from max_eq_left ha,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total t (-M₁) with hb | hb
      · rw [show min M₁ t = t from min_eq_right (by linarith),
          show max (-M₁) t = -M₁ from max_eq_left hb,
          show min M₂ t = t from min_eq_right (by linarith),
          show max (-M₂) t = t from max_eq_right ha,
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rcases le_total t M₁ with hc | hc
        · rw [show min M₁ t = t from min_eq_right hc,
            show max (-M₁) t = t from max_eq_right hb,
            show min M₂ t = t from min_eq_right (by linarith),
            show max (-M₂) t = t from max_eq_right ha]
        · rcases le_total t M₂ with hd | hd
          · rw [show min M₁ t = M₁ from min_eq_left hc,
              show max (-M₁) M₁ = M₁ from max_eq_right (by linarith),
              show min M₂ t = t from min_eq_right hd,
              show max (-M₂) t = t from max_eq_right ha,
              abs_of_nonneg hM₁, abs_of_nonneg (by linarith)]
            linarith
          · rw [show min M₁ t = M₁ from min_eq_left hc,
              show max (-M₁) M₁ = M₁ from max_eq_right (by linarith),
              show min M₂ t = M₂ from min_eq_left hd,
              show max (-M₂) M₂ = M₂ from max_eq_right (by linarith),
              abs_of_nonneg hM₁, abs_of_nonneg (by linarith)]
            exact hle
  nlinarith [sq_abs (clampSym M₁ t), sq_abs (clampSym M₂ t),
    abs_nonneg (clampSym M₁ t), abs_nonneg (clampSym M₂ t)]

private lemma iSup_ofReal_clampSym_sq (t : ℝ) :
    ⨆ n : ℕ, ENNReal.ofReal (clampSym (n : ℝ) t ^ 2) = ENNReal.ofReal (t ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    have habs : |clampSym (n : ℝ) t| ≤ |t| := by
      dsimp only [clampSym]
      rcases le_total t (-(n : ℝ)) with h1 | h1
      · rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n]), max_eq_left h1,
          abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]), abs_of_nonpos (by linarith)]
        linarith
      · rcases le_total t (n : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n]),
            abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
          exact h2
    nlinarith [sq_abs (clampSym (n : ℝ) t), sq_abs t,
      abs_nonneg (clampSym (n : ℝ) t), abs_nonneg t]
  · obtain ⟨N, hN⟩ := exists_nat_ge |t|
    refine le_iSup_of_le N ?_
    have h1 : -(N : ℝ) ≤ t := by linarith [(abs_le.mp hN).1]
    have h2 : t ≤ (N : ℝ) := (abs_le.mp hN).2
    simp only [clampSym, min_eq_right h2, max_eq_right h1, le_refl]

/-- **Barycentric velocity with sharp `L²` action bound.**
Given a probability measure `μ₀`, a measurable flow `γ : ℝ → E → E`, and a measurable velocity
field `u ∈ L²(μ₀; E)`, constructs a measurable Eulerian velocity `v : ℝ → E → E` such that:
1. For every `t : ℝ` and `φ : BoundedC2Test E`, `⟪∇ φ, v t⟫` is integrable under `μ₀.map (γ t)`
   and `∫ ⟪∇ φ, v t⟫ d(μ₀.map (γ t)) = ∫ ⟪∇ φ (γ t x), u x⟫ dμ₀(x)`.
2. For every `t : ℝ`, the Eulerian kinetic energy obeys the sharp Jensen/AM–GM bound
   `∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2) d(μ₀.map (γ t))(y) ≤`
   `∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) dμ₀(x)`. -/
theorem barycentric_velocity_exists_with_action_le {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hγ : ∀ t, Measurable (γ t)) (hu_meas : Measurable u)
    (hu_L2 : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) < ∞) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ t, Measurable (v t)) ∧
      (∀ t (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))),
        Integrable (fun y ↦ inner ℝ (gradient φ y) (v t y))
          ((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (γ t)) ∧
        ∫ y, inner ℝ (gradient φ y) (v t y)
            ∂((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (γ t)) =
          ∫ x, inner ℝ (gradient φ (γ t x)) (u x)
            ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ t,
        ∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2)
            ∂((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (γ t)) ≤
          ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2)
            ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  have hu_sq_int : Integrable (fun x : E ↦ ‖u x‖ ^ 2) μ0 :=
    ⟨((hu_meas.norm).pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hu_L2⟩
  have hu_int : Integrable u μ0 := by
    refine ((integrable_const (1 : ℝ)).add hu_sq_int).mono' hu_meas.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖u x‖ ≤ 1 + ‖u x‖ ^ 2
    nlinarith [sq_nonneg (‖u x‖ - 1 / 2)]
  let posW : Fin d → E → ℝ := fun i x ↦ max (u x i) 0
  let negW : Fin d → E → ℝ := fun i x ↦ max (-u x i) 0
  let νpos : ℝ → Fin d → Measure E :=
    fun t i ↦ (μ0.withDensity fun x ↦ ENNReal.ofReal (posW i x)).map (γ t)
  let νneg : ℝ → Fin d → Measure E :=
    fun t i ↦ (μ0.withDensity fun x ↦ ENNReal.ofReal (negW i x)).map (γ t)
  let v : ℝ → E → E :=
    fun t y ↦ WithLp.toLp 2 fun i ↦
      ((νpos t i).rnDeriv (μ0.map (γ t)) y).toReal -
        ((νneg t i).rnDeriv (μ0.map (γ t)) y).toReal
  have hu_coord_meas : ∀ i : Fin d, Measurable (fun x : E ↦ u x i) := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable.comp hu_meas
  have hu_coord_sq_int : ∀ i : Fin d, Integrable (fun x : E ↦ u x i ^ 2) μ0 := fun i ↦ by
    refine hu_sq_int.mono' ((hu_coord_meas i).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := PiLp.norm_apply_le (u x) i
    rw [Real.norm_eq_abs] at h
    nlinarith [sq_abs (u x i), abs_nonneg (u x i)]
  have hu_coord_int : ∀ i : Fin d, Integrable (fun x : E ↦ u x i) μ0 := fun i ↦ by
    refine hu_int.norm.mono' (hu_coord_meas i).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact PiLp.norm_apply_le (u x) i
  have hpos_int : ∀ i : Fin d, Integrable (posW i) μ0 := fun i ↦ (hu_coord_int i).pos_part
  have hneg_int : ∀ i : Fin d, Integrable (negW i) μ0 := fun i ↦ (hu_coord_int i).neg.pos_part
  have hpos_meas : ∀ i : Fin d, Measurable (posW i) := fun i ↦
    (Continuous.max continuous_id continuous_const).measurable.comp (hu_coord_meas i)
  have hneg_meas : ∀ i : Fin d, Measurable (negW i) := fun i ↦
    (Continuous.max continuous_id continuous_const).measurable.comp (hu_coord_meas i).neg
  have hv_meas : ∀ t, Measurable (v t) := fun t ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have h_test_id : ∀ (t : ℝ) (i : Fin d) {g : E → ℝ} (hg_meas : Measurable g)
      (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M),
      ∫ y, g y * v t y i ∂(μ0.map (γ t)) = ∫ x, g (γ t x) * u x i ∂μ0 := by
    intro t i g hg_meas hg_bdd
    obtain ⟨M, hM⟩ := hg_bdd
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
    have h_p := integral_mul_rnDeriv_pushforward (hγ t)
      (fun x ↦ le_max_right (u x i) 0) (hpos_meas i) (hpos_int i) hg_meas ⟨M, hM⟩
    have h_n := integral_mul_rnDeriv_pushforward (hγ t)
      (fun x ↦ le_max_right (-u x i) 0) (hneg_meas i) (hneg_int i) hg_meas ⟨M, hM⟩
    let μt : Measure E := μ0.map (γ t)
    have hfin_p : IsFiniteMeasure (νpos t i) := by
      have := isFiniteMeasure_withDensity_ofReal_integrable (hpos_int i)
      exact Measure.isFiniteMeasure_map _ (γ t)
    have hfin_n : IsFiniteMeasure (νneg t i) := by
      have := isFiniteMeasure_withDensity_ofReal_integrable (hneg_int i)
      exact Measure.isFiniteMeasure_map _ (γ t)
    have hp_rn : Integrable (fun y ↦ ((νpos t i).rnDeriv μt y).toReal) μt := by
      rw [← integrableOn_univ]
      exact Measure.integrableOn_toReal_rnDeriv hfin_p.measure_univ_lt_top.ne
    have hn_rn : Integrable (fun y ↦ ((νneg t i).rnDeriv μt y).toReal) μt := by
      rw [← integrableOn_univ]
      exact Measure.integrableOn_toReal_rnDeriv hfin_n.measure_univ_lt_top.ne
    have hip : Integrable (fun y ↦ g y * ((νpos t i).rnDeriv μt y).toReal) μt := by
      refine (hp_rn.norm.const_mul M).mono'
        (hg_meas.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
    have hin : Integrable (fun y ↦ g y * ((νneg t i).rnDeriv μt y).toReal) μt := by
      refine (hn_rn.norm.const_mul M).mono'
        (hg_meas.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
    have hxp : Integrable (fun x ↦ g (γ t x) * posW i x) μ0 := by
      refine ((hpos_int i).norm.const_mul M).mono'
        ((hg_meas.comp (hγ t)).mul (hpos_meas i)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM (γ t x)) (abs_nonneg _)
    have hxn : Integrable (fun x ↦ g (γ t x) * negW i x) μ0 := by
      refine ((hneg_int i).norm.const_mul M).mono'
        ((hg_meas.comp (hγ t)).mul (hneg_meas i)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM (γ t x)) (abs_nonneg _)
    have hlhs : ∫ y, g y * v t y i ∂μt =
        (∫ y, g y * ((νpos t i).rnDeriv μt y).toReal ∂μt) -
        (∫ y, g y * ((νneg t i).rnDeriv μt y).toReal ∂μt) := by
      rw [← integral_sub hip hin]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change g y * (((νpos t i).rnDeriv μt y).toReal - ((νneg t i).rnDeriv μt y).toReal) = _
      ring
    have hrhs : ∫ x, g (γ t x) * u x i ∂μ0 =
        (∫ x, g (γ t x) * posW i x ∂μ0) - (∫ x, g (γ t x) * negW i x ∂μ0) := by
      rw [← integral_sub hxp hxn]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hsplit : u x i = posW i x - negW i x := by
        dsimp only [posW, negW]
        rcases le_total 0 (u x i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      dsimp only
      rw [hsplit]; ring
    rw [hlhs, hrhs, h_p, h_n]
  refine ⟨v, hv_meas, ?_, ?_⟩
  · intro t φ
    let μt : Measure E := μ0.map (γ t)
    have hfin_μt : IsFiniteMeasure μt := Measure.isFiniteMeasure_map μ0 (γ t)
    have hg_meas : ∀ i : Fin d, Measurable (fun y : E ↦ (gradient φ y) i) := fun i ↦ by
      have heq : (fun y : E ↦ (gradient φ y) i) =
          fun y ↦ fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i) := by
        funext y
        rw [← inner_gradient_eq_fderiv, PiLp.inner_apply]
        simp [EuclideanSpace.basisFun_apply]
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.basisFun (Fin d) ℝ i)).continuous.measurable.comp
        φ.continuous_fderiv.measurable
    have hg_bound : ∀ i : Fin d, ∀ y : E, |(gradient φ y) i| ≤ φ.bound₁ := fun i y ↦ by
      have hnorm : |(gradient φ y) i| ≤ ‖gradient φ y‖ := PiLp.norm_apply_le (gradient φ y) i
      have hgr : ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      exact hnorm.trans (hgr ▸ φ.le_bound₁ y)
    have hterm_int : ∀ i : Fin d, Integrable (fun y ↦ (gradient φ y) i * v t y i) μt := fun i ↦ by
      have hfin_p : IsFiniteMeasure (νpos t i) := by
        have := isFiniteMeasure_withDensity_ofReal_integrable (hpos_int i)
        exact Measure.isFiniteMeasure_map _ (γ t)
      have hfin_n : IsFiniteMeasure (νneg t i) := by
        have := isFiniteMeasure_withDensity_ofReal_integrable (hneg_int i)
        exact Measure.isFiniteMeasure_map _ (γ t)
      have hp_rn : Integrable (fun y ↦ ((νpos t i).rnDeriv μt y).toReal) μt := by
        rw [← integrableOn_univ]
        exact Measure.integrableOn_toReal_rnDeriv hfin_p.measure_univ_lt_top.ne
      have hn_rn : Integrable (fun y ↦ ((νneg t i).rnDeriv μt y).toReal) μt := by
        rw [← integrableOn_univ]
        exact Measure.integrableOn_toReal_rnDeriv hfin_n.measure_univ_lt_top.ne
      have hv_i_int : Integrable (fun y ↦ v t y i) μt := hp_rn.sub hn_rn
      refine (hv_i_int.norm.const_mul φ.bound₁).mono'
        ((hg_meas i).mul
          ((EuclideanSpace.proj i).continuous.measurable.comp
            (hv_meas t))).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_bound i y) (abs_nonneg _)
    have hint_full : Integrable (fun y ↦ inner ℝ (gradient φ y) (v t y)) μt := by
      have heq : (fun y ↦ inner ℝ (gradient φ y) (v t y)) =
          fun y ↦ ∑ i : Fin d, (gradient φ y) i * v t y i := by
        funext y; rw [PiLp.inner_apply]; simp [mul_comm]
      rw [heq]
      exact integrable_finsetSum _ fun i _ ↦ hterm_int i
    refine ⟨hint_full, ?_⟩
    have hlhs : ∫ y, inner ℝ (gradient φ y) (v t y) ∂μt =
        ∑ i : Fin d, ∫ y, (gradient φ y) i * v t y i ∂μt := by
      have heq : (fun y ↦ inner ℝ (gradient φ y) (v t y)) =
          fun y ↦ ∑ i : Fin d, (gradient φ y) i * v t y i := by
        funext y; rw [PiLp.inner_apply]; simp [mul_comm]
      rw [heq, integral_finsetSum _ fun i _ ↦ hterm_int i]
    have hrhs : ∫ x, inner ℝ (gradient φ (γ t x)) (u x) ∂μ0 =
        ∑ i : Fin d, ∫ x, (gradient φ (γ t x)) i * u x i ∂μ0 := by
      have heq : (fun x ↦ inner ℝ (gradient φ (γ t x)) (u x)) =
          fun x ↦ ∑ i : Fin d, (gradient φ (γ t x)) i * u x i := by
        funext x; rw [PiLp.inner_apply]; simp [mul_comm]
      rw [heq, integral_finsetSum _ fun i _ ↦ by
        refine ((hu_coord_int i).norm.const_mul φ.bound₁).mono'
          (((hg_meas i).comp (hγ t)).mul (hu_coord_meas i)).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bound i (γ t x)) (abs_nonneg _)]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact h_test_id t i (hg_meas i) ⟨φ.bound₁, hg_bound i⟩
  · intro t
    let μt : Measure E := μ0.map (γ t)
    have hfin_μt : IsFiniteMeasure μt := Measure.isFiniteMeasure_map μ0 (γ t)
    have hcoord_le : ∀ i : Fin d,
        ∫⁻ y, ENNReal.ofReal (v t y i ^ 2) ∂μt ≤
        ∫⁻ x, ENNReal.ofReal (u x i ^ 2) ∂μ0 := fun i ↦ by
      have hvi_meas : Measurable (fun y : E ↦ v t y i) :=
        (EuclideanSpace.proj i).continuous.measurable.comp (hv_meas t)
      have hstep : ∀ n : ℕ,
          ∫⁻ y, ENNReal.ofReal (clampSym (n : ℝ) (v t y i) ^ 2) ∂μt ≤
          ∫⁻ x, ENNReal.ofReal (u x i ^ 2) ∂μ0 := fun n ↦ by
        let g : E → ℝ := fun y ↦ clampSym (n : ℝ) (v t y i)
        have hg_meas : Measurable g :=
          ((continuous_const.max (continuous_const.min continuous_id)).measurable).comp hvi_meas
        have hg_bdd : ∀ y, |g y| ≤ (n : ℝ) := fun y ↦ clampSym_abs_le (Nat.cast_nonneg n) _
        have hgsq_int : Integrable (fun y ↦ g y ^ 2) μt := by
          refine (integrable_const ((n : ℝ) ^ 2)).mono'
            (hg_meas.pow_const 2).aestronglyMeasurable ?_
          filter_upwards with y
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [hg_bdd y, sq_abs (g y), abs_nonneg (g y)]
        have hgsq_comp_int : Integrable (fun x ↦ g (γ t x) ^ 2) μ0 :=
          (integrable_map_measure (hg_meas.pow_const 2).aestronglyMeasurable (hγ t).aemeasurable).mp
            hgsq_int
        have h_gw_int : Integrable (fun y ↦ g y * v t y i) μt := by
          have hfin_p : IsFiniteMeasure (νpos t i) := by
            have := isFiniteMeasure_withDensity_ofReal_integrable (hpos_int i)
            exact Measure.isFiniteMeasure_map _ (γ t)
          have hfin_n : IsFiniteMeasure (νneg t i) := by
            have := isFiniteMeasure_withDensity_ofReal_integrable (hneg_int i)
            exact Measure.isFiniteMeasure_map _ (γ t)
          have hp_rn : Integrable (fun y ↦ ((νpos t i).rnDeriv μt y).toReal) μt := by
            rw [← integrableOn_univ]
            exact Measure.integrableOn_toReal_rnDeriv hfin_p.measure_univ_lt_top.ne
          have hn_rn : Integrable (fun y ↦ ((νneg t i).rnDeriv μt y).toReal) μt := by
            rw [← integrableOn_univ]
            exact Measure.integrableOn_toReal_rnDeriv hfin_n.measure_univ_lt_top.ne
          refine ((hp_rn.sub hn_rn).norm.const_mul (n : ℝ)).mono'
            (hg_meas.mul hvi_meas).aestronglyMeasurable ?_
          filter_upwards with y
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hg_bdd y) (abs_nonneg _)
        have h_gu_int : Integrable (fun x ↦ g (γ t x) * u x i) μ0 := by
          refine ((hu_coord_int i).norm.const_mul (n : ℝ)).mono'
            ((hg_meas.comp (hγ t)).mul (hu_coord_meas i)).aestronglyMeasurable ?_
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hg_bdd (γ t x)) (abs_nonneg _)
        have h1 : ∫ y, g y ^ 2 ∂μt ≤ ∫ y, g y * v t y i ∂μt :=
          integral_mono hgsq_int h_gw_int fun y ↦ clampSym_sq_le_mul (Nat.cast_nonneg n) _
        have h2 : ∫ y, g y * v t y i ∂μt = ∫ x, g (γ t x) * u x i ∂μ0 :=
          h_test_id t i hg_meas ⟨(n : ℝ), hg_bdd⟩
        have h3 : ∫ x, g (γ t x) * u x i ∂μ0 ≤
            (1 / 2 : ℝ) * (∫ x, g (γ t x) ^ 2 ∂μ0) + (1 / 2 : ℝ) * (∫ x, u x i ^ 2 ∂μ0) := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hgsq_comp_int.const_mul _) ((hu_coord_sq_int i).const_mul _)]
          refine integral_mono h_gu_int
            ((hgsq_comp_int.const_mul _).add ((hu_coord_sq_int i).const_mul _)) fun x ↦ ?_
          nlinarith [sq_nonneg (g (γ t x) - u x i)]
        have h4 : ∫ x, g (γ t x) ^ 2 ∂μ0 = ∫ y, g y ^ 2 ∂μt :=
          (integral_map (hγ t).aemeasurable (hg_meas.pow_const 2).aestronglyMeasurable).symm
        have hreal : ∫ y, g y ^ 2 ∂μt ≤ ∫ x, u x i ^ 2 ∂μ0 := by linarith
        rw [← ofReal_integral_eq_lintegral_ofReal hgsq_int (ae_of_all _ fun _ ↦ sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal (hu_coord_sq_int i)
            (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hreal
      have h_mono :
          Monotone fun (n : ℕ) (y : E) ↦ ENNReal.ofReal (clampSym (n : ℝ) (v t y i) ^ 2) :=
        fun n m hnm y ↦ ENNReal.ofReal_le_ofReal
          (clampSym_sq_mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hnm) _)
      have h_meas_n : ∀ n : ℕ,
          Measurable fun y : E ↦ ENNReal.ofReal (clampSym (n : ℝ) (v t y i) ^ 2) := fun n ↦
        ENNReal.measurable_ofReal.comp
          ((((continuous_const.max (continuous_const.min continuous_id)).measurable).comp
            hvi_meas).pow_const 2)
      calc ∫⁻ y, ENNReal.ofReal (v t y i ^ 2) ∂μt
          = ∫⁻ y, ⨆ n : ℕ, ENNReal.ofReal (clampSym (n : ℝ) (v t y i) ^ 2) ∂μt := by
              congr 1; funext y; exact (iSup_ofReal_clampSym_sq (v t y i)).symm
        _ = ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (clampSym (n : ℝ) (v t y i) ^ 2) ∂μt :=
              lintegral_iSup h_meas_n h_mono
        _ ≤ ∫⁻ x, ENNReal.ofReal (u x i ^ 2) ∂μ0 := iSup_le hstep
    have hnorm_sum : ∀ w : E,
        ENNReal.ofReal (‖w‖ ^ 2) = ∑ i : Fin d, ENNReal.ofReal (w i ^ 2) := fun w ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg (w i)
    simp_rw [hnorm_sum]
    have h_lhs_sum :
        ∫⁻ y : E, ∑ i : Fin d, ENNReal.ofReal (v t y i ^ 2) ∂μt =
        ∑ i : Fin d, ∫⁻ y : E, ENNReal.ofReal (v t y i ^ 2) ∂μt :=
      lintegral_finsetSum Finset.univ fun i _ ↦
        ENNReal.measurable_ofReal.comp
          (((EuclideanSpace.proj i).continuous.measurable.comp (hv_meas t)).pow_const 2)
    have h_rhs_sum :
        ∫⁻ x : E, ∑ i : Fin d, ENNReal.ofReal (u x i ^ 2) ∂μ0 =
        ∑ i : Fin d, ∫⁻ x : E, ENNReal.ofReal (u x i ^ 2) ∂μ0 :=
      lintegral_finsetSum Finset.univ fun i _ ↦
        ENNReal.measurable_ofReal.comp ((hu_coord_meas i).pow_const 2)
    calc ∫⁻ y : E, ∑ i : Fin d, ENNReal.ofReal (v t y i ^ 2) ∂μt
        = ∑ i : Fin d, ∫⁻ y : E, ENNReal.ofReal (v t y i ^ 2) ∂μt := h_lhs_sum
      _ ≤ ∑ i : Fin d, ∫⁻ x : E, ENNReal.ofReal (u x i ^ 2) ∂μ0 :=
          Finset.sum_le_sum fun i _ ↦ hcoord_le i
      _ = ∫⁻ x : E, ∑ i : Fin d, ENNReal.ofReal (u x i ^ 2) ∂μ0 := h_rhs_sum.symm

/-- **Benamou–Brenier geodesic action attainment**
(Benamou–Brenier 2000; `[brenier1991]`, `[ambrosio2008]` Theorem 7.2.2, `[villani2009]` Ch. 7).
For any `μ₀, ν ∈ P₂(ℝ^d)` with `μ₀ ≪ volume`, the Brenier–McCann displacement interpolation
`μ_geo` and its barycentric velocity `v` solve `IsWeakFokkerPlanck μ_geo v 0 univ` and attain
`benamouBrenierAction μ_geo v ≤ wassersteinTwoCost μ₀ ν`.
Adapted; differs from [ambrosio2008] in formalization scope. -/
@[main_result, cite ambrosio2008 "Chapter 8 / Benamou-Brenier geodesic attainment"
  (relation := adapted)]
theorem benamou_brenier_geodesic_attains {d : ℕ}
    {μ₀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ∈
      secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hν : (ν : Measure (EuclideanSpace ℝ (Fin d))) ∈
      secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hμ₀_ac : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume) :
    ∃ (μ_geo : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      μ_geo 0 = μ₀ ∧ μ_geo 1 = ν ∧
      IsWeakFokkerPlanck μ_geo v 0 Set.univ ∧
      benamouBrenierAction μ_geo v ≤
        wassersteinTwoCost (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
          (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  let ν0 : Measure E := ν
  obtain ⟨_, ψ, _, _, _, _, hT_meas, h_map, h_uniq, h_det, _⟩ :=
    brenier_mccann_existence hμ₀ hν hμ₀_ac
  let T : E → E := gradient ψ
  let γ : ℝ → E → E := fun t x ↦ (1 - t) • x + t • T x
  have hγ : ∀ t, Measurable (γ t) := fun t ↦
    (measurable_id.const_smul (1 - t)).add (hT_meas.const_smul t)
  let u : E → E := fun x ↦ T x - x
  have hu_meas : Measurable u := hT_meas.sub measurable_id
  have h_opt_cost : (∫⁻ x, edist x (T x) ^ 2 ∂μ0) = wassersteinTwoCost μ0 ν0 := by
    obtain ⟨π, hπ, _⟩ := h_uniq
    have hdet := h_det π hπ.1 hπ.2
    have hprod_meas : Measurable (fun x : E ↦ (x, T x)) := measurable_id.prodMk hT_meas
    change ∫⁻ x, edist x (T x) ^ 2 ∂(μ₀ : Measure E) = wassersteinTwoCost μ0 ν0
    rw [← hπ.2, hdet.2, lintegral_map (f := fun p : E × E ↦ edist p.1 p.2 ^ 2)
      (by fun_prop) hprod_meas]
  have hu_cost : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ0) = wassersteinTwoCost μ0 ν0 := by
    rw [← h_opt_cost]
    congr 1; funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← edist_eq_enorm_sub, edist_comm]
  have hu_L2 : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ0) < ∞ := by
    rw [hu_cost]
    calc wassersteinTwoCost μ0 ν0
        ≤ ∫⁻ x, edist x (T x) ^ 2 ∂μ0 := h_opt_cost.symm.le
      _ ≤ ∫⁻ x, (2 * edist x 0 ^ 2 + 2 * edist (T x) 0 ^ 2) ∂μ0 :=
          lintegral_mono fun x ↦ edist_sq_le_two_mul x 0 (T x)
      _ = 2 * (∫⁻ x, edist x 0 ^ 2 ∂μ0) + 2 * (∫⁻ y, edist y 0 ^ 2 ∂ν0) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ (by fun_prop)]
          congr 2
          change ∫⁻ x, edist (T x) 0 ^ 2 ∂(μ₀ : Measure E) =
            ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure E)
          rw [← h_map, lintegral_map (f := fun y : E ↦ edist y 0 ^ 2) (by fun_prop) hT_meas]
      _ < ∞ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top (by norm_num) hμ₀.2, ENNReal.mul_lt_top (by norm_num) hν.2⟩
  obtain ⟨v, _, hv_eq, hv_action⟩ :=
    barycentric_velocity_exists_with_action_le μ₀ γ u hγ hu_meas hu_L2
  let μ_geo : ℝ → ProbabilityMeasure E := characteristicFlow μ₀ γ hγ
  have hu_int : Integrable u μ0 := by
    have hu_sq_int : Integrable (fun x : E ↦ ‖u x‖ ^ 2) μ0 :=
      ⟨((hu_meas.norm).pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hu_L2⟩
    refine ((integrable_const (1 : ℝ)).add hu_sq_int).mono' hu_meas.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖u x‖ ≤ 1 + ‖u x‖ ^ 2
    nlinarith [sq_nonneg (‖u x‖ - 1 / 2)]
  have h0 : μ_geo 0 = μ₀ := by
    apply Subtype.ext
    have hγ0 : γ 0 = id := by funext x; simp [γ]
    simp [μ_geo, coe_characteristicFlow, hγ0]
  have h1 : μ_geo 1 = ν := by
    apply Subtype.ext
    have hγ1 : γ 1 = T := by funext x; simp [γ]
    change (μ_geo 1 : Measure E) = (ν : Measure E)
    change (μ₀ : Measure E).map (γ 1) = (ν : Measure E)
    rw [hγ1]
    exact h_map
  have hfp : IsWeakFokkerPlanck μ_geo v 0 Set.univ := by
    intro φ t _
    have h_fp_eq : fpGenerator v 0 φ t = fun y ↦ inner ℝ (gradient φ y) (v t y) := by
      funext y; simp [fpGenerator]
    obtain ⟨hv_int, hv_integral⟩ := hv_eq t φ
    refine ⟨by simpa [μ_geo, coe_characteristicFlow, h_fp_eq] using hv_int, ?_⟩
    have h_lhs : (fun r ↦ ∫ y, φ y ∂(μ_geo r : Measure E)) = fun r ↦ ∫ x, φ (γ r x) ∂μ0 := by
      funext r
      rw [coe_characteristicFlow,
        integral_map (hγ r).aemeasurable φ.continuous.aestronglyMeasurable]
    have h_rhs : ∫ y, fpGenerator v 0 φ t y ∂(μ_geo t : Measure E) =
        ∫ x, inner ℝ (gradient φ (γ t x)) (u x) ∂μ0 := by
      rw [coe_characteristicFlow, h_fp_eq]
      exact hv_integral
    rw [h_lhs, h_rhs]
    have h_deriv : ∀ᵐ x ∂μ0, ∀ r ∈ Set.univ,
        HasDerivAt (fun τ ↦ φ (γ τ x)) (inner ℝ (gradient φ (γ r x)) (u x)) r := by
      refine ae_of_all _ fun x r _ ↦ ?_
      have hγ_d : HasDerivAt (fun τ ↦ γ τ x) (u x) r := by
        have ha : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • x) ((-1 : ℝ) • x) r := by
          simpa using ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).smul_const x
        have hb : HasDerivAt (fun τ : ℝ ↦ τ • T x) ((1 : ℝ) • T x) r :=
          (hasDerivAt_id r).smul_const (T x)
        convert ha.add hb using 1
        dsimp only [u]; module
      have hd := (φ.differentiable (γ r x)).hasFDerivAt.comp_hasDerivAt r hγ_d
      rwa [← inner_gradient_eq_fderiv] at hd
    have h_bound : ∀ᵐ x ∂μ0, ∀ r ∈ Set.univ,
        ‖inner ℝ (gradient φ (γ r x)) (u x)‖ ≤ φ.bound₁ * ‖u x‖ := by
      refine ae_of_all _ fun x r _ ↦ ?_
      rw [inner_gradient_eq_fderiv]
      calc ‖fderiv ℝ φ (γ r x) (u x)‖
          ≤ ‖fderiv ℝ φ (γ r x)‖ * ‖u x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ φ.bound₁ * ‖u x‖ :=
          mul_le_mul_of_nonneg_right (φ.le_bound₁ _) (norm_nonneg _)
    have h_grad_meas : Measurable (gradient (φ : E → ℝ)) :=
      (continuous_gradient_of_boundedC2Test φ).measurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun r ↦
        (φ.continuous.measurable.comp (hγ r)).aestronglyMeasurable)
      (by
        refine (integrable_const φ.bound₀).mono'
          (φ.continuous.measurable.comp (hγ t)).aestronglyMeasurable ?_
        filter_upwards with x
        simpa [Real.norm_eq_abs] using φ.le_bound₀ (γ t x))
      (continuous_inner.measurable.comp
        ((h_grad_meas.comp (hγ t)).prodMk hu_meas)).aestronglyMeasurable
      h_bound (hu_int.norm.const_mul φ.bound₁) h_deriv).2
  have hact : benamouBrenierAction μ_geo v ≤ wassersteinTwoCost μ0 ν0 := by
    refine benamouBrenierAction_le_of_slice_le fun t _ ↦ ?_
    rw [← hu_cost]
    exact hv_action t
  exact ⟨μ_geo, v, h0, h1, hfp, hact⟩

end BarycentricVelocityAndAction

section DualLowerBound

/-- **Benamou–Brenier Hamilton–Jacobi dual lower bound** (`[ambrosio2008]`, `[villani2009]`).
Along any weak continuity curve `(μ, v)` on `[0, 1]` satisfying
`∫₀¹ ∫ (∂_t φ + ⟨∇φ, v⟩) dμ_t = ∫ φ₁ dμ₁ - ∫ φ₀ dμ₀`, every smooth subsolution of
`∂_t φ + (1/2) ‖∇ φ‖² ≤ 0` obeys
`2 * (∫ φ₁ dμ₁ - ∫ φ₀ dμ₀) ≤ (benamouBrenierAction μ v).toReal`.
Adapted; differs from [villani2009] in formalization scope. -/
@[main_result, cite villani2009 "Chapter 7 (Benamou-Brenier Hamilton-Jacobi dual lower bound)"
  (relation := adapted)]
theorem benamou_brenier_hj_dual_lower_bound {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {dtφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      dtφ t x + (1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 ≤ 0)
    (_h_action_fin : benamouBrenierAction μ v < ∞)
    (h_weak : (∫ x, φ 1 x ∂(μ 1 : Measure _)) - (∫ x, φ 0 x ∂(μ 0 : Measure _)) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        ∫ x, (dtφ t x + inner ℝ (gradient (φ t) x) (v t x)) ∂(μ t : Measure _))
    (h_lhs_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x ↦ dtφ t x + inner ℝ (gradient (φ t) x) (v t x)) (μ t : Measure _))
    (h_vsq_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x ↦ ‖v t x‖ ^ 2) (μ t : Measure _))
    (h_t_lhs : IntegrableOn
      (fun t ↦ ∫ x, (dtφ t x + inner ℝ (gradient (φ t) x) (v t x)) ∂(μ t : Measure _))
      (Set.Icc (0 : ℝ) 1))
    (h_t_vsq : IntegrableOn
      (fun t ↦ ∫ x, ‖v t x‖ ^ 2 ∂(μ t : Measure _)) (Set.Icc (0 : ℝ) 1)) :
    2 * ((∫ x, φ 1 x ∂(μ 1 : Measure _)) - (∫ x, φ 0 x ∂(μ 0 : Measure _))) ≤
      (benamouBrenierAction μ v).toReal := by
  have hslice : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * ∫ x, (dtφ t x + inner ℝ (gradient (φ t) x) (v t x)) ∂(μ t : Measure _) ≤
      ∫ x, ‖v t x‖ ^ 2 ∂(μ t : Measure _) := fun t ht ↦ by
    rw [← integral_const_mul]
    refine integral_mono ((h_lhs_int t ht).const_mul 2) (h_vsq_int t ht) fun x ↦ ?_
    have hcs : inner ℝ (gradient (φ t) x) (v t x) ≤
        (1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 + (1 / 2 : ℝ) * ‖v t x‖ ^ 2 := by
      have h1 := real_inner_le_norm (gradient (φ t) x) (v t x)
      nlinarith [sq_nonneg (‖gradient (φ t) x‖ - ‖v t x‖)]
    linarith [h_sub t ht x]
  have htime : 2 * ∫ t in Set.Icc (0 : ℝ) 1,
        ∫ x, (dtφ t x + inner ℝ (gradient (φ t) x) (v t x)) ∂(μ t : Measure _) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, ∫ x, ‖v t x‖ ^ 2 ∂(μ t : Measure _) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (h_t_lhs.const_mul 2) h_t_vsq measurableSet_Icc hslice
  have hact_eq : (∫ t in Set.Icc (0 : ℝ) 1, ∫ x, ‖v t x‖ ^ 2 ∂(μ t : Measure _)) =
      (benamouBrenierAction μ v).toReal := by
    have h_inner_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (∫ x, ‖v t x‖ ^ 2 ∂(μ t : Measure _)) =
        ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2) ∂(μ t : Measure _) := fun t ht ↦
      ofReal_integral_eq_lintegral_ofReal (h_vsq_int t ht) (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h_ofReal : ENNReal.ofReal
        (∫ t in Set.Icc (0 : ℝ) 1, ∫ x, ‖v t x‖ ^ 2 ∂(μ t : Measure _)) =
        benamouBrenierAction μ v := by
      rw [ofReal_integral_eq_lintegral_ofReal h_t_vsq
        (ae_of_all _ fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      unfold benamouBrenierAction
      exact setLIntegral_congr_fun measurableSet_Icc (fun t ht ↦ h_inner_eq t ht)
    rw [← h_ofReal, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h_weak, ← hact_eq]
  exact htime

end DualLowerBound

end OptimizationDynamics.BenamouBrenier
