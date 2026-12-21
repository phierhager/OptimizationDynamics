/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Stochastic.GeneratorHJB
import OptimizationDynamics.OptimalControl.Stochastic.DynamicProgramming
import OptimizationDynamics.OptimalControl.Stochastic.BSDEStability
import OptimizationDynamics.OptimalControl.Stochastic.BSDEExistence
import OptimizationDynamics.OptimalControl.Stochastic.FBSDE
import OptimizationDynamics.OptimalControl.Stochastic.FBSDEContraction
import Mathlib.Tactic.NormNum

/-! # Regression tests for stochastic DP, HJB, viscosity, BSDEs, and FBSDEs -/

open MeasureTheory ProbabilityTheory Filter Set OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic
open scoped NNReal Topology

namespace StochasticDynamicProgrammingRegression

-- 16.12: Concrete stochastic HJB Hamiltonian is degenerate elliptic on compact control sets.
example :
    IsDegenerateElliptic (fun _ x _ p q ↦
      stochasticHJBHamiltonian (fun _ a ↦ a) (fun _ _ ↦ (1 : ℝ)) (fun x a ↦ x ^ 2 + a ^ 2)
        (Icc (-1 : ℝ) 1) x p q) :=
  stochasticHJBHamiltonian_degenerateElliptic _ _ _ ⟨0, by norm_num⟩ isCompact_Icc
    (fun _ ↦ continuous_id) (fun _ ↦ continuous_const)
    (fun _ ↦ continuous_const.add (continuous_pow 2))

-- 16.12: Classical-to-viscosity consistency and strict parabolic comparison on [0, 1] × [-1, 1].
example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, (0 : ℝ) ≤ 1 := by
  let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ r _ _ ↦ -r
  have hEll : IsDegenerateElliptic F := fun _ _ _ _ _ _ _ ↦ le_rfl
  have hProp : ∀ t x r₁ r₂ p q : ℝ, r₁ ≤ r₂ → F t x r₂ p q ≤ F t x r₁ p q :=
    fun _ _ _ _ _ _ hr ↦ neg_le_neg hr
  have hvisc := classical_isSecondOrderViscositySolution hEll (t₀ := 0) (t₁ := 1) (a := -1) (b := 1)
    (u := fun _ _ ↦ 0) (u_t := fun _ _ ↦ 0) (u_x := fun _ _ ↦ 0) (u_xx := fun _ _ ↦ 0)
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _)
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ _ _ ↦ by dsimp [F]; ring)
  have hsub : IsSecondOrderViscositySubsolution F (Icc 0 1 ×ˢ Icc (-1) 1) (Ico 0 1) (Ioo (-1) 1)
      (fun _ _ ↦ 0) := by
    intro φ φt φx φxx t c ht hc hφt hφx hφxx hct hcx hcxx hmax
    have hmax_int : IsMaxOn (fun q : ℝ × ℝ ↦ (0 : ℝ) - φ q.1 q.2)
        (Ioo 0 1 ×ˢ Ioo (-1) 1) (t, c) :=
      fun q hq ↦ hmax ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h_t_min : IsMaxOn (fun s ↦ (0 : ℝ) - φ s c) (Icc 0 1) 0 :=
        fun s hs ↦ hmax (show (s, c) ∈ Icc 0 1 ×ˢ Icc (-1) 1 from ⟨hs, ⟨hc.1.le, hc.2.le⟩⟩)
      have hderiv : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (0 + h) c - φ 0 c)) (𝓝[>] 0) (𝓝 (φt 0 c)) := by
        simpa [slope_def_field, div_eq_inv_mul] using (hφt 0 c).tendsto_slope_zero_right
      have h_ge0 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ h⁻¹ * (φ (0 + h) c - φ 0 c) := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh
        have hm : 0 - φ h c ≤ 0 - φ 0 c := h_t_min ⟨hh.1.le, hh.2.le⟩
        have hle : φ 0 c ≤ φ (0 + h) c := by simp only [zero_add]; linarith
        exact mul_nonneg (inv_nonneg.mpr hh.1.le) (sub_nonneg.mpr hle)
      have ht0 : 0 ≤ φt 0 c := ge_of_tendsto hderiv h_ge0
      have h_x_max : IsMaxOn (fun y ↦ (0 : ℝ) - φ 0 y) (Ioo (-1) 1) c :=
        fun y hy ↦ hmax (show ((0 : ℝ), y) ∈ Icc 0 1 ×ˢ Icc (-1) 1 from
          ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hy⟩)
      have h_x_loc : IsLocalMax (fun y ↦ (0 : ℝ) - φ 0 y) c :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun y hy ↦ h_x_max hy
      have hx0 : (0 : ℝ) - φx 0 c = 0 :=
        h_x_loc.hasDerivAt_eq_zero ((hasDerivAt_const c (0 : ℝ)).sub (hφx 0 c))
      dsimp only [F]
      linarith
    · exact hvisc.1 φ φt φx φxx t c ⟨ht_pos, ht.2⟩ hc hφt hφx hφxx hct hcx hcxx hmax_int
  exact secondOrderViscosity_strict_comparison hProp zero_lt_one (by norm_num) continuous_const hsub
    (v := fun _ _ ↦ 1) (v_t := fun _ _ ↦ 0) (v_x := fun _ _ ↦ 0) (v_xx := fun _ _ ↦ 0)
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _)
    (fun _ _ ↦ hasDerivAt_const _ _) continuous_const continuous_const continuous_const
    (fun _ _ _ _ ↦ by dsimp [F]; norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)

-- 16.13: Concrete stochastic verification theorem on a bounded-derivative sinusoidal problem.
example :
    let P : StochasticControlProblem (1 : ℝ≥0) (Icc (-1 : ℝ) 1) :=
      ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ a ↦ 1 + a ^ 2, Real.sin, 0⟩
    ∃ S_star : StrongControlledSystem P,
      S_star.cost = 1 ∧ ∀ S : StrongControlledSystem P, S_star.cost ≤ S.cost := by
  intro P
  let V : ℝ → ℝ → ℝ := fun t x ↦ (1 - t) + Real.sin x
  let V_t : ℝ → ℝ → ℝ := fun _ _ ↦ -1
  let V_x : ℝ → ℝ → ℝ := fun _ x ↦ Real.cos x
  let V_xx : ℝ → ℝ → ℝ := fun _ x ↦ -Real.sin x
  have hHJB : IsClassicalStochasticHJBSolution (1 : ℝ≥0) P.drift P.diffusion P.runningCost
      P.terminalCost (Icc (-1 : ℝ) 1) V V_t V_x V_xx := by
    refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, continuous_const,
      (Real.continuous_cos.comp continuous_snd), (Real.continuous_sin.comp continuous_snd).neg,
      fun x ↦ by simp [V, P], fun t _ x ↦ ?_⟩
    · simpa [V, V_t] using
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add_const (Real.sin x)
    · simpa [V, V_x] using (Real.hasDerivAt_sin x).const_add (1 - t)
    · simpa [V_x, V_xx] using Real.hasDerivAt_cos x
    · have hsInf : stochasticHJBHamiltonian P.drift P.diffusion P.runningCost (Icc (-1 : ℝ) 1) x
          (V_x t x) (V_xx t x) = 1 := by
        refine le_antisymm ?_
          (le_csInf ⟨1, ⟨0, ⟨by norm_num, by norm_num⟩, by simp [P, controlledGenerator]⟩⟩ ?_)
        · refine csInf_le ⟨1, ?_⟩ ⟨0, ⟨by norm_num, by norm_num⟩, by simp [P, controlledGenerator]⟩
          rintro _ ⟨a, _, rfl⟩
          simp only [P, controlledGenerator, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
          nlinarith [sq_nonneg a]
        · rintro _ ⟨a, _, rfl⟩
          simp only [P, controlledGenerator, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
          nlinarith [sq_nonneg a]
      rw [hsInf]; norm_num [V_t]
  let π : MarkovFeedback (Icc (-1 : ℝ) 1) :=
    ⟨fun _ ↦ 0, measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hπ : IsLipschitzMarkovFeedback P.drift P.diffusion π 0 0 1 := by
    refine ⟨by norm_num, LipschitzWith.const' 0, LipschitzWith.const' 0, fun x ↦ ?_⟩
    simp only [π, abs_zero]; linarith [abs_nonneg x]
  simpa [V, P] using stochastic_verification P isCompact_Icc continuous_const continuous_const
    (continuous_const.add (continuous_snd.pow 2)) (Lb := 0) (fun _ ↦ LipschitzWith.const' 0)
    (Cb := (0 : ℝ)) (Cℓ := (1 : ℝ))
    (fun a ↦ by simp only [P, abs_zero, zero_mul, le_refl])
    (fun x a ↦ by
      simp only [P]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg x])
    hHJB (C₀ := (1 : ℝ)) (C₁ := (1 : ℝ)) (C₂ := (1 : ℝ))
    (fun _ _ _ ↦ by norm_num [V_t]) (fun _ _ x ↦ by simpa [V_x] using Real.abs_cos_le_one x)
    (fun _ _ x ↦ by simpa [V_xx, abs_neg] using Real.abs_sin_le_one x)
    π hπ (fun t _ x ↦ by simp [P, π, V_t, controlledGenerator])

-- 16.15: Concrete Pardoux-Peng BSDE existence and Markovian BSDE from `V = 0` PDE solution.
example (hmrt : HasMartingaleRepresentation 1) :
    ∃ (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (Z β : PredictableL2 wienerMeasure wienerFiltration 1)
      (Y₀ : C(ℝ≥0, ℝ) → ℝ),
      IsWienerBSDESolution 1 (fun _ _ y z ↦ -y + z) (fun _ ↦ 0) Y Z β Y₀ := by
  obtain ⟨Y, Z, β, Y₀, hsol, _⟩ := (existsUnique_wiener_bsde_of_mrt hmrt
    (f := fun _ _ y z ↦ -y + z) (ξ := fun _ ↦ 0) (Ly := 1) (Lz := 1)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ y₁ y₂ z₁ z₂ ↦ by
      have h : (-y₁ + z₁) - (-y₂ + z₂) = -(y₁ - y₂) + (z₁ - z₂) := by ring
      rw [h, NNReal.coe_one, one_mul, one_mul]
      linarith [abs_add_le (-(y₁ - y₂)) (z₁ - z₂), abs_neg (y₁ - y₂)])
    (by simp) stronglyMeasurable_const (MemLp.zero)).1
  exact ⟨Y, Z, β, Y₀, hsol⟩

example (b_proc : PredictableL2 wienerMeasure wienerFiltration 1) :
    ∃ Z β : PredictableL2 wienerMeasure wienerFiltration 1,
      IsWienerBSDESolution 1 (fun _ _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) Z β (fun _ ↦ 0) ∧
      ⇑Z =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) 1 wienerFiltration]
        fun z ↦ 0 * (0 : PredictableL2 wienerMeasure wienerFiltration 1) z := by
  have hγ4 : MemLp (⇑(0 : PredictableL2 wienerMeasure wienerFiltration 1)) 4
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) 1 wienerFiltration) :=
    MemLp.zero.ae_eq ((Lp.coeFn_zero ℝ 2 _).symm)
  exact exists_markovian_bsde_from_pde 0 b_proc 0 hγ4 (fun _ _ _ _ ↦ 0)
    (V := fun _ _ ↦ 0) (V_t := fun _ _ ↦ 0) (V_x := fun _ _ ↦ 0) (V_xx := fun _ _ ↦ 0)
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _)
    (fun _ _ ↦ hasDerivAt_const _ _) continuous_const continuous_const continuous_const
    (C₀ := (0 : ℝ)) (C₁ := (0 : ℝ)) (C₂ := (0 : ℝ))
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (ae_of_all _ fun _ ↦ by ring)

-- 16.16: Concrete small-horizon existence & uniqueness for coupled Lipschitz FBSDEs.
example :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ ∀ (T : ℝ≥0), T ≤ T₀ → HasMartingaleRepresentation T →
      ∀ (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ),
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ b p.1 p.2 x y z)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ σ p.1 p.2 x y z)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 x y z)) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
          ((1 : ℝ≥0) : ℝ) * |x₁ - x₂| + ((1 : ℝ≥0) : ℝ) * |y₁ - y₂| +
            ((1 : ℝ≥0) : ℝ) * |z₁ - z₂|) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |σ t ω x₁ y₁ z₁ - σ t ω x₂ y₂ z₂| ≤
          ((1 : ℝ≥0) : ℝ) * |x₁ - x₂| + ((0 : ℝ≥0) : ℝ) * |y₁ - y₂| +
            ((0 : ℝ≥0) : ℝ) * |z₁ - z₂|) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
          ((1 : ℝ≥0) : ℝ) * |x₁ - x₂| + ((1 : ℝ≥0) : ℝ) * |y₁ - y₂| +
            ((1 : ℝ≥0) : ℝ) * |z₁ - z₂|) →
        (MemLp (fun p ↦ b p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration)) →
        (MemLp (fun p ↦ σ p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration)) →
        (MemLp (fun p ↦ f p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration)) →
        ∀ (g : C(ℝ≥0, ℝ) → ℝ → ℝ),
          (∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x)) →
          (∀ ω, LipschitzWith 1 (g ω)) →
          MemLp (fun ω ↦ g ω 0) 2 wienerMeasure →
          ∀ x₀ : ℝ,
            (∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b σ f g x₀ X H Y Z β Y₀) ∧
            ∀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀,
              IsCoupledWienerFBSDESolution T b σ f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ →
              IsCoupledWienerFBSDESolution T b σ f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ →
              (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
                H₁ = H₂ ∧ (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧
                Z₁ = Z₂ ∧ β₁ = β₂ ∧ (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) :=
  existsUnique_coupled_wiener_fbsde_small_horizon 1 1 1 1 0 0 1 1 1 1 (by norm_num)

#print axioms wienerItoProduct_expected_eq
#print axioms controlled_wiener_dynkin_at
#print axioms exists_measurable_hjb_feedback
#print axioms classical_isSecondOrderViscositySolution
#print axioms secondOrderViscosity_strict_comparison
#print axioms stochastic_dpp_implies_hjb
#print axioms stochastic_verification
#print axioms bsde_stability_le
#print axioms bsde_uniqueness_of_lipschitz
#print axioms existsUnique_wiener_bsde_of_mrt
#print axioms exists_markovian_bsde_from_pde
#print axioms existsUnique_decoupled_wiener_fbsde
#print axioms exists_markovian_coupled_fbsde
#print axioms coupled_wiener_fbsde_uniqueness_small_horizon
#print axioms existsUnique_coupled_wiener_fbsde_small_horizon

end StochasticDynamicProgrammingRegression
