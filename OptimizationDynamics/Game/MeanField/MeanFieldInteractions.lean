/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.McKeanVlasovStability
import OptimizationDynamics.Meta.Provenance

/-!
# Nonlinear mean-field interactions, weak Vlasov PDE and propagation of chaos (`20.01`–`20.03`)

Builds on `McKeanVlasovFlow` and `McKeanVlasovStability` to prove:

- **Lions chain rule & weak Vlasov continuity PDE (`20.01`, `20.02`)**: along any McKean–Vlasov
  flow `μ_t = mvFlow b μ₀ t` on an arbitrary separable real Hilbert space `H`, Lions-differentiable
  energies evolve by `d/dt U(μ_t) = ∫ ⟪∇_μ U(μ_t)(x), b(t, x, μ_t)⟫ dμ_t`
  (`mckeanVlasov_lions_chain_rule`), specializing to the weak nonlocal Vlasov continuity equation
  for all `C^{1,1}` test functions (`mckeanVlasov_vlasov_continuity_pde`).
- **Nonlinear non-additive interactions (`20.03`)**: constructs `LipschitzDrift E` instances for
  pairwise interaction kernels `∫ k(t, x, y) dμ(y)` and genuinely non-additive feature
  compositions `F(t, x, ∫ Φ(x, y) dμ(y))`, deriving global McKean–Vlasov well-posedness and `W₂`
  stability (`nonlinearInteraction_mckeanVlasov_existsUnique`).
- **Nonlinear `N`-particle system & `O(1/√N)` Sznitman propagation of chaos (`20.02`, `20.03`)**:
  constructs the empirical `W₂` coupling bound, global interacting `N`-particle solutions in
  `PiLp 2`, and the explicit `O(1/√N)` `L²` propagation-of-chaos rate for i.i.d. particle systems
  with nonlinear Hilbert-feature mean-field interactions (`sznitman_propagation_of_chaos_rate`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open ProbabilityTheory OptimizationDynamics.HilbertLions OptimizationDynamics.McKeanVlasovFlow

namespace OptimizationDynamics.McKeanVlasovFlow

section WeakVlasovPDE

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [StandardBorelSpace H]

/-- **Wasserstein–Lions chain rule along McKean–Vlasov flows (`20.01`, `20.02`, `[carmona2018]`).**
If `U : P₂(H) → ℝ` has a Hilbert Lions derivative `g` at `μ_t = mvFlow b μ₀ t`, then
`s ↦ U(mvFlow b μ₀ s)` is differentiable at `t` with derivative
`∫ x, ⟪g x, b(t, x, μ_t)⟫ ∂μ_t`.
This differs from `[carmona2018]` by pairing `HasHilbertLionsDerivativeAt` on arbitrary separable
Hilbert spaces `H` with the deterministic `L²` McKean–Vlasov trajectory. -/
@[main_result, cite carmona2018 "Theorem 5.102 (Chain rule along McKean–Vlasov flows)"
    (relation := adapted)]
theorem mckeanVlasov_lions_chain_rule (b : LipschitzDrift H)
    (μ₀ : WassersteinTwoProbability (0 : H)) (t : ℝ)
    {U : WassersteinTwoProbability (0 : H) → ℝ} {g : H → H}
    (hU : HasHilbertLionsDerivativeAt U (mvFlow b μ₀ t) g) :
    HasDerivAt (fun s ↦ U (mvFlow b μ₀ s))
      (∫ x : H, ⟪g x, b.toFun t x (mvFlow b μ₀ t)⟫ ∂((mvFlow b μ₀ t).toProbabilityMeasure :
        Measure H)) t := by
  let P := μ₀.toProbabilityMeasure
  let X := solution P b 0 continuous_const (identityVariable μ₀)
  have hXc : Continuous X := continuous_solution P b 0 continuous_const (identityVariable μ₀)
  have hXeq : ∀ r, X r = X 0 + ∫ τ in (0 : ℝ)..r, b.lift P τ (X τ) := fun r ↦ by
    have h1 := solution_eq P b 0 continuous_const (identityVariable μ₀) r
    have h2 := solution_eq P b 0 continuous_const (identityVariable μ₀) 0
    simp only [Pi.zero_apply, add_zero, intervalIntegral.integral_same] at h1 h2
    dsimp only [X]
    rw [h1, h2]
  have hX_deriv : HasDerivAt X (b.lift P t (X t)) t := by
    have hc := b.continuous_lift_comp P hXc
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (μ := volume) 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t))
      hc.continuousAt
    exact (hftc.const_add (X 0)).congr_of_eventuallyEq (Eventually.of_forall hXeq)
  obtain ⟨G, hG_ae, hlift⟩ := hU.lift P (X t) rfl
  have hcomp := hlift.comp_hasDerivAt t hX_deriv
  have hG_int : ⟪G, b.lift P t (X t)⟫ =
      ∫ x : H, ⟪g x, b.toFun t x (mvFlow b μ₀ t)⟫
        ∂((mvFlow b μ₀ t).toProbabilityMeasure : Measure H) := by
    have h1 : ⟪G, b.lift P t (X t)⟫ =
        ∫ ω, ⟪g (X t ω), b.toFun t (X t ω) (mvFlow b μ₀ t)⟫ ∂(P : Measure H) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hG_ae, b.lift_ae P t (X t)] with ω w1 w2
      rw [w1, w2]
      rfl
    have h2 : ∫ x : H, ⟪g x, b.toFun t x (mvFlow b μ₀ t)⟫
          ∂((mvFlow b μ₀ t).toProbabilityMeasure : Measure H) =
        ∫ ω, ⟪g (X t ω), b.toFun t (X t ω) (mvFlow b μ₀ t)⟫ ∂(P : Measure H) := by
      have hL : Integrable (fun ω ↦ ⟪G ω, (b.lift P t (X t)) ω⟫) (P : Measure H) :=
        L2.integrable_inner G (b.lift P t (X t))
      have hLae : (fun ω ↦ ⟪G ω, (b.lift P t (X t)) ω⟫) =ᵐ[(P : Measure H)]
          fun ω ↦ ⟪g (X t ω), b.toFun t (X t ω) (mvFlow b μ₀ t)⟫ := by
        filter_upwards [hG_ae, b.lift_ae P t (X t)] with ω w1 w2
        rw [w1, w2]
        rfl
      have hint_comp : Integrable (fun x : H ↦ ⟪g x, b.toFun t x (mvFlow b μ₀ t)⟫)
          ((P : Measure H).map (X t)) := by
        have haes : AEStronglyMeasurable (fun x : H ↦ ⟪g x, b.toFun t x (mvFlow b μ₀ t)⟫)
            ((P : Measure H).map (X t)) :=
          hU.memLp.aestronglyMeasurable.inner
            (b.lipschitzWith_state t (mvFlow b μ₀ t)).continuous.aestronglyMeasurable
        rw [integrable_map_measure haes (Lp.stronglyMeasurable (X t)).measurable.aemeasurable]
        exact hL.congr hLae
      change ∫ x, ⟪g x, b.toFun t x (mvFlow b μ₀ t)⟫ ∂((P : Measure H).map (X t)) = _
      exact integral_map (Lp.stronglyMeasurable (X t)).measurable.aemeasurable
        hint_comp.aestronglyMeasurable
    exact h1.trans h2.symm
  have hcomp' : HasDerivAt (fun s ↦ U (mvFlow b μ₀ s)) ⟪G, b.lift P t (X t)⟫ t := hcomp
  rwa [hG_int] at hcomp'

/-- **Weak nonlocal Vlasov / continuity PDE along `P₂(H)` McKean–Vlasov flows (`20.01`, `20.02`,
`[carmona2018]`).** For every `C^{1,1}` test function `V : H → ℝ` on an arbitrary separable real
Hilbert space `H`, `s ↦ ∫ V dμ_s` is differentiable everywhere with
`d/dt ∫ V(x) dμ_t(x) = ∫ ⟪∇V(x), b(t, x, μ_t)⟫ dμ_t(x)`.
This differs from `[carmona2018]` by covering all `C^{1,1}` test functions on infinite-dimensional
Hilbert spaces via `hasHilbertLionsDerivativeAt_potentialEnergy`. -/
@[main_result, cite carmona2018 "Section 5.7 (Weak forward Kolmogorov / Vlasov equation)"
    (relation := adapted)]
theorem mckeanVlasov_vlasov_continuity_pde (b : LipschitzDrift H)
    (μ₀ : WassersteinTwoProbability (0 : H)) (t : ℝ)
    {V : H → ℝ} {gradV : H → H} {L : NNReal}
    (hV : ∀ x : H, HasFDerivAt V (innerSL ℝ (gradV x)) x) (hgradV : LipschitzWith L gradV) :
    HasDerivAt (fun s ↦ ∫ x : H, V x ∂((mvFlow b μ₀ s).toProbabilityMeasure : Measure H))
      (∫ x : H, ⟪gradV x, b.toFun t x (mvFlow b μ₀ t)⟫ ∂((mvFlow b μ₀ t).toProbabilityMeasure :
        Measure H)) t :=
  mckeanVlasov_lions_chain_rule b μ₀ t (hasHilbertLionsDerivativeAt_potentialEnergy hV hgradV _)

end WeakVlasovPDE

section NonlinearInteractions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] [StandardBorelSpace E] in
/-- Any globally Lipschitz function `f : E → G` is integrable against every `μ ∈ P₂(E)`. -/
theorem integrable_of_lipschitzWith {G : Type*} [NormedAddCommGroup G]
    {f : E → G} {L : ℝ≥0} (hf : LipschitzWith L f) (μ : WassersteinTwoProbability (0 : E)) :
    Integrable f (μ.toProbabilityMeasure : Measure E) := by
  have hm : MemLp (fun y : E ↦ f y) 2 (μ.toProbabilityMeasure : Measure E) := by
    refine memLp_of_ae_le (a := (L : ℝ)) (c := ‖f 0‖) μ.toProbabilityMeasure
      hf.continuous.aestronglyMeasurable
      (identityVariable μ) ?_
    filter_upwards [identityVariable_ae μ] with y hy
    rw [hy, id_eq]
    have h1 := hf.dist_le_mul y 0
    rw [dist_eq_norm, dist_zero_right] at h1
    have h2 := norm_sub_norm_le (f y) (f 0)
    linarith
  exact hm.integrable one_le_two

/-- **Non-additive nonlinear interaction drift (`20.03`, `[carmona2018]`).**
Given a jointly Lipschitz interaction feature `Φ : E → E → G` (taking values in an arbitrary
real Banach space `G`) and a nonlinear response `F : ℝ → E → G → E` continuous in `t` and
jointly Lipschitz in `(x, z)`, the non-additive law-dependent vector field
`b(t, x, μ) := F t x (∫ y, Φ x y dμ(y))` is a genuine `LipschitzDrift E`. -/
def nonadditiveFeatureDrift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : E → E → G) (LΦ : ℝ≥0)
    (hΦ : ∀ x x' y y', ‖Φ x y - Φ x' y'‖ ≤ LΦ * (‖x - x'‖ + ‖y - y'‖))
    (F : ℝ → E → G → E) (LF : ℝ≥0)
    (hF : ∀ t x x' z z', ‖F t x z - F t x' z'‖ ≤ LF * (‖x - x'‖ + ‖z - z'‖))
    (hFt : ∀ x z, Continuous fun t ↦ F t x z) : LipschitzDrift E where
  toFun t x μ := F t x (∫ y : E, Φ x y ∂(μ.toProbabilityMeasure : Measure E))
  lip := LF * (1 + LΦ)
  norm_sub_le t x x' μ ν := by
    have hΦx : ∀ u, LipschitzWith LΦ (Φ u) := fun u ↦
      LipschitzWith.of_dist_le_mul fun y y' ↦ by
        simpa [dist_eq_norm] using hΦ u u y y'
    have hi1 : Integrable (Φ x) (μ.toProbabilityMeasure : Measure E) :=
      integrable_of_lipschitzWith (hΦx x) μ
    have hi2 : Integrable (Φ x') (μ.toProbabilityMeasure : Measure E) :=
      integrable_of_lipschitzWith (hΦx x') μ
    have hi3 : Integrable (Φ x') (ν.toProbabilityMeasure : Measure E) :=
      integrable_of_lipschitzWith (hΦx x') ν
    have h1 : ‖∫ y, Φ x y ∂(μ.toProbabilityMeasure : Measure E) -
        ∫ y, Φ x' y ∂(μ.toProbabilityMeasure : Measure E)‖ ≤ (LΦ : ℝ) * ‖x - x'‖ := by
      rw [← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ y, ‖Φ x y - Φ x' y‖ ∂(μ.toProbabilityMeasure : Measure E)
          ≤ ∫ _, (LΦ : ℝ) * ‖x - x'‖ ∂(μ.toProbabilityMeasure : Measure E) :=
            integral_mono (hi1.sub hi2).norm (integrable_const _) fun y ↦ by
              simpa [sub_self, norm_zero, add_zero] using hΦ x x' y y
        _ = (LΦ : ℝ) * ‖x - x'‖ := by simp
    have h2 : ‖∫ y, Φ x' y ∂(μ.toProbabilityMeasure : Measure E) -
        ∫ y, Φ x' y ∂(ν.toProbabilityMeasure : Measure E)‖ ≤ (LΦ : ℝ) * dist μ ν := by
      have hw1 : wassersteinOneEDist (μ.toProbabilityMeasure : Measure E)
          (ν.toProbabilityMeasure : Measure E) ≠ ∞ :=
        (wassersteinOneEDist_lt_top (0 : E) μ.firstMoment_lt_top ν.firstMoment_lt_top).ne
      have hkr := norm_integral_sub_le_mul_wassersteinOneDist (hΦx x') hi2 hi3 hw1
      have hw12 : wassersteinOneDist (μ.toProbabilityMeasure : Measure E)
            (ν.toProbabilityMeasure : Measure E) ≤ dist μ ν := by
        have hl :=
          (WassersteinTwoProbability.lipschitzWith_toWassersteinOneProbability (0 : E)).dist_le_mul
            μ ν
        simpa [WassersteinTwoProbability.dist_eq, WassersteinOneProbability.dist_eq,
          WassersteinTwoProbability.toWassersteinOneProbability_toProbabilityMeasure] using hl
      exact hkr.trans (mul_le_mul_of_nonneg_left hw12 LΦ.2)
    have hz := norm_sub_le_norm_sub_add_norm_sub
      (∫ y, Φ x y ∂(μ.toProbabilityMeasure : Measure E))
      (∫ y, Φ x' y ∂(μ.toProbabilityMeasure : Measure E))
      (∫ y, Φ x' y ∂(ν.toProbabilityMeasure : Measure E))
    have hF0 := hF t x x' (∫ y, Φ x y ∂(μ.toProbabilityMeasure : Measure E))
      (∫ y, Φ x' y ∂(ν.toProbabilityMeasure : Measure E))
    have hLF : (0 : ℝ) ≤ LF := LF.2
    have hLΦ : (0 : ℝ) ≤ LΦ := LΦ.2
    calc ‖F t x (∫ y, Φ x y ∂(μ.toProbabilityMeasure : Measure E)) -
          F t x' (∫ y, Φ x' y ∂(ν.toProbabilityMeasure : Measure E))‖
        ≤ LF * (‖x - x'‖ + ((LΦ : ℝ) * ‖x - x'‖ + LΦ * dist μ ν)) :=
          hF0.trans (mul_le_mul_of_nonneg_left (by linarith) hLF)
      _ ≤ ↑(LF * (1 + LΦ)) * (‖x - x'‖ + dist μ ν) := by
          simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
          nlinarith [dist_nonneg (x := μ) (y := ν)]
  continuous_time x μ := hFt x _

/-- **Pairwise nonlinear convolution drift (`20.03`).** Specializes `nonadditiveFeatureDrift`
to additive pairwise kernels `b(t, x, μ) = ∫ y, k(t, x, y) dμ(y)` (note time-dependent `k` is
directly verified as a `LipschitzDrift E`). -/
def pairwiseInteractionDrift (k : ℝ → E → E → E) (L : ℝ≥0)
    (hk : ∀ t x x' y y', ‖k t x y - k t x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖))
    (hkt : ∀ x y, Continuous fun t ↦ k t x y) : LipschitzDrift E where
  toFun t x μ := ∫ y : E, k t x y ∂(μ.toProbabilityMeasure : Measure E)
  lip := L
  norm_sub_le t x x' μ ν := by
    have hkx : ∀ s u, LipschitzWith L (k s u) := fun s u ↦
      LipschitzWith.of_dist_le_mul fun y y' ↦ by
        simpa [dist_eq_norm] using hk s u u y y'
    have hi1 : Integrable (k t x) (μ.toProbabilityMeasure : Measure E) :=
      integrable_of_lipschitzWith (hkx t x) μ
    have hi2 : Integrable (k t x') (μ.toProbabilityMeasure : Measure E) :=
      integrable_of_lipschitzWith (hkx t x') μ
    have hi3 : Integrable (k t x') (ν.toProbabilityMeasure : Measure E) :=
      integrable_of_lipschitzWith (hkx t x') ν
    have h1 : ‖∫ y, k t x y ∂(μ.toProbabilityMeasure : Measure E) -
        ∫ y, k t x' y ∂(μ.toProbabilityMeasure : Measure E)‖ ≤ (L : ℝ) * ‖x - x'‖ := by
      rw [← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ y, ‖k t x y - k t x' y‖ ∂(μ.toProbabilityMeasure : Measure E)
          ≤ ∫ _, (L : ℝ) * ‖x - x'‖ ∂(μ.toProbabilityMeasure : Measure E) :=
            integral_mono (hi1.sub hi2).norm (integrable_const _) fun y ↦ by
              simpa [sub_self, norm_zero, add_zero] using hk t x x' y y
        _ = (L : ℝ) * ‖x - x'‖ := by simp
    have h2 : ‖∫ y, k t x' y ∂(μ.toProbabilityMeasure : Measure E) -
        ∫ y, k t x' y ∂(ν.toProbabilityMeasure : Measure E)‖ ≤ (L : ℝ) * dist μ ν := by
      have hw1 : wassersteinOneEDist (μ.toProbabilityMeasure : Measure E)
          (ν.toProbabilityMeasure : Measure E) ≠ ∞ :=
        (wassersteinOneEDist_lt_top (0 : E) μ.firstMoment_lt_top ν.firstMoment_lt_top).ne
      have hkr := norm_integral_sub_le_mul_wassersteinOneDist (hkx t x') hi2 hi3 hw1
      have hw12 : wassersteinOneDist (μ.toProbabilityMeasure : Measure E)
            (ν.toProbabilityMeasure : Measure E) ≤ dist μ ν := by
        have hl :=
          (WassersteinTwoProbability.lipschitzWith_toWassersteinOneProbability (0 : E)).dist_le_mul
            μ ν
        simpa [WassersteinTwoProbability.dist_eq, WassersteinOneProbability.dist_eq,
          WassersteinTwoProbability.toWassersteinOneProbability_toProbabilityMeasure] using hl
      exact hkr.trans (mul_le_mul_of_nonneg_left hw12 L.2)
    have htr := norm_sub_le_norm_sub_add_norm_sub
      (∫ y, k t x y ∂(μ.toProbabilityMeasure : Measure E))
      (∫ y, k t x' y ∂(μ.toProbabilityMeasure : Measure E))
      (∫ y, k t x' y ∂(ν.toProbabilityMeasure : Measure E))
    linarith
  continuous_time x μ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hkx : ∀ s, LipschitzWith L (k s x) := fun s ↦
      LipschitzWith.of_dist_le_mul fun y y' ↦ by
        simpa [dist_eq_norm] using hk s x x y y'
    have hbound_0 : ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖k t x 0‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hkt x 0).continuousOn
      exact ⟨C, hC⟩
    obtain ⟨C, hC⟩ := hbound_0
    have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (t₀ - 1) (t₀ + 1) :=
      Icc_mem_nhds (by linarith) (by linarith)
    have hint_bound : Integrable (fun y : E ↦ (L : ℝ) * ‖y‖ + C)
        (μ.toProbabilityMeasure : Measure E) :=
      ((integrable_of_lipschitzWith LipschitzWith.id μ).norm.const_mul (L : ℝ)).add
        (integrable_const _)
    refine tendsto_integral_filter_of_dominated_convergence (F := fun t y ↦ k t x y)
      (fun y ↦ (L : ℝ) * ‖y‖ + C) ?_ ?_ hint_bound ?_
    · exact Eventually.of_forall fun t ↦ (hkx t).continuous.aestronglyMeasurable
    · filter_upwards [hnear] with t ht
      refine ae_of_all _ fun y ↦ ?_
      have h1 := hk t x x y 0
      simp only [sub_self, norm_zero, zero_add, sub_zero] at h1
      have h2 := norm_sub_norm_le (k t x y) (k t x 0)
      have h3 := hC t ht
      linarith
    · exact ae_of_all _ fun y ↦ (hkt x y).tendsto t₀

/-- **Well-posedness and `W₂` stability for non-additive nonlinear interactions (`20.02`, `20.03`,
`[sznitman1991]`).** Every non-additive mean-field drift `F(t, x, ∫ Φ(x, y) dμ(y))` generates a
unique global McKean–Vlasov `L²` trajectory (with arbitrary continuous `L²` forcing `N`) and a
`W₂`-Lipschitz initial-law flow `mvFlow`.
This differs from `[sznitman1991]` by allowing non-additive Lipschitz compositions `F` over
arbitrary Banach-valued features `Φ` on arbitrary separable real Banach spaces. -/
@[main_result, cite sznitman1991 "Theorem 1.1 (Non-additive nonlinear McKean–Vlasov interactions)"
    (relation := adapted)]
theorem nonlinearInteraction_mckeanVlasov_existsUnique {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Φ : E → E → G) (LΦ : ℝ≥0)
    (hΦ : ∀ x x' y y', ‖Φ x y - Φ x' y'‖ ≤ LΦ * (‖x - x'‖ + ‖y - y'‖))
    (F : ℝ → E → G → E) (LF : ℝ≥0)
    (hF : ∀ t x x' z z', ‖F t x z - F t x' z'‖ ≤ LF * (‖x - x'‖ + ‖z - z'‖))
    (hFt : ∀ x z, Continuous fun t ↦ F t x z)
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (N : ℝ → L2Variable Ω P E) (hN : Continuous N) (ξ : L2Variable Ω P E) :
    let b := nonadditiveFeatureDrift Φ LΦ hΦ F LF hF hFt
    (∃! X : ℝ → L2Variable Ω P E, Continuous X ∧
      ∀ t, X t = ξ + (∫ s in (0 : ℝ)..t, b.lift P s (X s)) + N t) ∧
      ∀ (μ₀ ν₀ : WassersteinTwoProbability (0 : E)) (t : ℝ),
        dist (mvFlow b μ₀ t) (mvFlow b ν₀ t) ≤ dist μ₀ ν₀ * Real.exp (2 * b.lip * |t|) := by
  intro b
  exact ⟨mckeanVlasov_existsUnique P b N hN ξ, mvFlow_dist_le b⟩

end NonlinearInteractions

section NonlinearParticleChaos

variable {E : Type*} [MeasurableSpace E]

/-- Raw empirical probability measure `(1/N) ∑_{i=1}^N δ_{x_i}` on `E`. -/
def empiricalMeasure (N : ℕ) (x : Fin N → E) : Measure E :=
  Measure.sum fun i : Fin N ↦ ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x i)

theorem isProbabilityMeasure_empiricalMeasure {N : ℕ} (hN : 0 < N) (x : Fin N → E) :
    IsProbabilityMeasure (empiricalMeasure N x) := by
  refine ⟨?_⟩
  rw [empiricalMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hN.ne') (ENNReal.natCast_ne_top N)

variable [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]

/-- Empirical measure in `P₂(E)` with finite second moment `(1/N) ∑ ‖x_i‖² < ∞`. -/
def empiricalW2 {N : ℕ} (hN : 0 < N) (x : Fin N → E) : WassersteinTwoProbability (0 : E) where
  toProbabilityMeasure := ⟨empiricalMeasure N x, isProbabilityMeasure_empiricalMeasure hN x⟩
  finiteMoment := by
    change (∫⁻ z : E, edist z 0 ^ 2 ∂empiricalMeasure N x) < ∞
    rw [empiricalMeasure, lintegral_sum_measure, tsum_fintype]
    simp_rw [lintegral_smul_measure, lintegral_dirac]
    exact ENNReal.sum_lt_top.2 fun i _ ↦
      ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hN.ne')).lt_top
        (ENNReal.pow_lt_top (edist_lt_top _ _))

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Expected value of any strongly measurable function against `empiricalW2 hN x`. -/
theorem integral_empiricalW2 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {N : ℕ} (hN : 0 < N) (x : Fin N → E) {f : E → G} (hf : StronglyMeasurable f) :
    ∫ y : E, f y ∂((empiricalW2 hN x).toProbabilityMeasure : Measure E) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, f (x i) := by
  change ∫ y, f y ∂(empiricalMeasure N x) = _
  have hmem : ∀ i : Fin N, Integrable f (((N : ℝ≥0∞)⁻¹) • Measure.dirac (x i)) := fun i ↦
    (integrable_dirac' hf enorm_lt_top).smul_measure
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hN.ne'))
  have hint : Integrable f (empiricalMeasure N x) :=
    integrable_sum_measure hmem (hasSum_fintype _).summable
  rw [empiricalMeasure, integral_sum_measure hint, tsum_fintype]
  simp_rw [integral_smul_measure, integral_dirac' f _ hf]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.smul_sum]

/-- **Diagonal empirical `W₂` bound**: `W₂(emp(x), emp(y))² ≤ (1/N) ∑ ‖x_i - y_i‖²`. -/
theorem dist_empiricalW2_sq_le {N : ℕ} (hN : 0 < N) (x y : Fin N → E) :
    dist (empiricalW2 hN x) (empiricalW2 hN y) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2 := by
  let π : Measure (E × E) :=
    Measure.sum fun i : Fin N ↦ ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x i, y i)
  have hπ : IsCoupling π ((empiricalW2 hN x).toProbabilityMeasure : Measure E)
      ((empiricalW2 hN y).toProbabilityMeasure : Measure E) := by
    constructor
    · ext s hs
      rw [Measure.map_apply measurable_fst hs]
      change π (Prod.fst ⁻¹' s) = empiricalMeasure N x s
      simp only [π, empiricalMeasure, Measure.sum_apply _ (measurable_fst hs),
        Measure.sum_apply _ hs, Measure.smul_apply, Measure.dirac_apply' _ (measurable_fst hs),
        Measure.dirac_apply' _ hs]
      rfl
    · ext s hs
      rw [Measure.map_apply measurable_snd hs]
      change π (Prod.snd ⁻¹' s) = empiricalMeasure N y s
      simp only [π, empiricalMeasure, Measure.sum_apply _ (measurable_snd hs),
        Measure.sum_apply _ hs, Measure.smul_apply, Measure.dirac_apply' _ (measurable_snd hs),
        Measure.dirac_apply' _ hs]
      rfl
  rw [WassersteinTwoProbability.dist_sq_eq_cost]
  have hle : (wassersteinTwoCost ((empiricalW2 hN x).toProbabilityMeasure : Measure E)
      ((empiricalW2 hN y).toProbabilityMeasure : Measure E)).toReal ≤
      (∫⁻ z : E × E, edist z.1 z.2 ^ 2 ∂π).toReal := by
    refine ENNReal.toReal_mono ?_ (wassersteinTwoCost_le_lintegral hπ)
    rw [lintegral_sum_measure, tsum_fintype]
    simp_rw [lintegral_smul_measure, lintegral_dirac]
    exact (ENNReal.sum_lt_top.2 fun i _ ↦
      ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hN.ne')).lt_top
        (ENNReal.pow_lt_top (edist_lt_top _ _))).ne
  refine hle.trans_eq ?_
  rw [lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ ↦ (ENNReal.mul_lt_top
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hN.ne')).lt_top
    (ENNReal.pow_lt_top (edist_lt_top _ _))).ne]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm, ← Finset.mul_sum]

/-- Continuity of the empirical measure map `(Fin N → E) → P₂(E)`. -/
theorem continuous_empiricalW2 {N : ℕ} (hN : 0 < N) :
    Continuous (empiricalW2 hN : (Fin N → E) → WassersteinTwoProbability (0 : E)) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ x : Fin N → E,
      dist (empiricalW2 hN x) (empiricalW2 hN y) ≤
        Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2) := fun x ↦
    Real.le_sqrt_of_sq_le (dist_empiricalW2_sq_le hN x y)
  refine squeeze_zero (fun _ ↦ dist_nonneg) hbound ?_
  have hc : Continuous fun x : Fin N → E ↦
      Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
    refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_))
    exact ((continuous_apply i).sub continuous_const).norm.pow 2
  simpa using hc.tendsto y

/-- `ℓ²`-normed space of `N` square-integrable interacting particles `Fin N → L²(P; E)`. -/
abbrev L2ParticleSpace (Ω : Type*) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (E : Type*) [NormedAddCommGroup E] (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ L2Variable Ω P E)

private noncomputable def particleNormSum {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {N : ℕ} (X : L2ParticleSpace Ω P E N) : L2Variable Ω P ℝ :=
  ∑ j : Fin N, ((Lp.memLp (X j)).norm).toLp (fun ω ↦ ‖X j ω‖)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] in
private theorem particleNormSum_ae {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {N : ℕ} (X : L2ParticleSpace Ω P E N) :
    ∀ᵐ ω ∂(P : Measure Ω), (particleNormSum P X) ω = ∑ j : Fin N, ‖X j ω‖ := by
  let f_norm : Fin N → L2Variable Ω P ℝ := fun j ↦
    ((Lp.memLp (X j)).norm).toLp (fun ω ↦ ‖X j ω‖)
  have hsum : ∀ s : Finset (Fin N),
      ((∑ j ∈ s, f_norm j : L2Variable Ω P ℝ) : Ω → ℝ) =ᵐ[(P : Measure Ω)]
        fun ω ↦ ∑ j ∈ s, ‖X j ω‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero ℝ 2 (P : Measure Ω)).mono fun _ h ↦ by simp at h ⊢
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f_norm a) (∑ j ∈ s, f_norm j),
        MemLp.coeFn_toLp ((Lp.memLp (X a)).norm), ih] with ω w1 w2 w3
      rw [w1, Pi.add_apply, w2, w3, Finset.sum_insert ha]
  exact hsum Finset.univ

theorem particle_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (t : ℝ) (X : L2ParticleSpace Ω P E N)
    (i : Fin N) :
    AEStronglyMeasurable
      (fun ω ↦ b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω)) (P : Measure Ω) := by
  have hpi : AEStronglyMeasurable (fun ω (j : Fin N) ↦ X j ω) (P : Measure Ω) :=
    (Measurable.of_eval fun j ↦
      (Lp.stronglyMeasurable (X j)).measurable).aestronglyMeasurable
  have hpair : AEStronglyMeasurable
      (fun ω ↦ (X i ω, empiricalW2 hN fun j ↦ X j ω)) (P : Measure Ω) :=
    (Lp.aestronglyMeasurable (X i)).prodMk
      ((continuous_empiricalW2 hN).comp_aestronglyMeasurable hpi)
  exact (b.continuous_uncurry.comp
    (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
    hpair

theorem particle_memLp {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (t : ℝ) (X : L2ParticleSpace Ω P E N)
    (i : Fin N) :
    MemLp (fun ω ↦ b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω)) 2 (P : Measure Ω) := by
  let G : L2Variable Ω P ℝ := particleNormSum P X
  refine memLp_of_ae_le P (particle_aestronglyMeasurable P b hN t X i) G
    (a := 2 * (b.lip : ℝ)) (c := ‖b.toFun t 0 (empiricalW2 hN 0)‖) ?_
  filter_upwards [particleNormSum_ae P X] with ω hωG
  have hsub := b.norm_sub_le t (X i ω) 0 (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN 0)
  rw [sub_zero] at hsub
  have hd : dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN 0) ≤
      ∑ j : Fin N, ‖X j ω‖ := by
    refine (Real.le_sqrt_of_sq_le (dist_empiricalW2_sq_le hN _ 0)).trans ?_
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    have hsum_le : ∑ j : Fin N, ‖X j ω - (0 : Fin N → E) j‖ ^ 2 ≤ (∑ j : Fin N, ‖X j ω‖) ^ 2 := by
      simp only [Pi.zero_apply, sub_zero]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ norm_nonneg _)
    calc (N : ℝ)⁻¹ * ∑ j : Fin N, ‖X j ω - (0 : Fin N → E) j‖ ^ 2
        ≤ 1 * (∑ j : Fin N, ‖X j ω‖) ^ 2 :=
          mul_le_mul hinv hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
      _ = (∑ j : Fin N, ‖X j ω‖) ^ 2 := one_mul _
  have hXi : ‖X i ω‖ ≤ ∑ j : Fin N, ‖X j ω‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j ω)) (Finset.mem_univ i)
  have h2 := norm_sub_norm_le (b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω))
    (b.toFun t 0 (empiricalW2 hN 0))
  have hnn : ∑ j : Fin N, ‖X j ω‖ ≤ ‖G ω‖ := by rw [hωG]; exact Real.le_norm_self _
  have hb0 : (0 : ℝ) ≤ b.lip := b.lip.2
  nlinarith

/-- The `N`-particle interacting drift operator on `L2ParticleSpace`:
`(t, X) ↦ (i ↦ b(t, X_i, emp(X)))`. -/
def particleField {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (t : ℝ) (X : L2ParticleSpace Ω P E N) :
    L2ParticleSpace Ω P E N :=
  WithLp.toLp 2 fun i : Fin N ↦
    (particle_memLp P b hN t X i).toLp (fun ω ↦ b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω))

theorem particleField_ae {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (t : ℝ) (X : L2ParticleSpace Ω P E N)
    (i : Fin N) :
    (particleField P b hN t X i : Ω → E) =ᵐ[(P : Measure Ω)]
      fun ω ↦ b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω) :=
  MemLp.coeFn_toLp (particle_memLp P b hN t X i)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] in
theorem l2_norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (Y : L2Variable Ω P E) : ‖Y‖ ^ 2 = ∫ ω, ‖Y ω‖ ^ 2 ∂(P : Measure Ω) := by
  have he := (Lp.memLp Y).eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat] at he
  have hnn : 0 ≤ ∫ ω, ‖Y ω‖ ^ (2 : ℝ) ∂(P : Measure Ω) := integral_nonneg fun _ ↦ by positivity
  rw [Lp.norm_def, he, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn]
  norm_num

/-- Uniform-in-`N` Lipschitz bound `2 b.lip` of the interacting `N`-particle field on
`L2ParticleSpace`. -/
theorem norm_particleField_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (t : ℝ) (X Y : L2ParticleSpace Ω P E N) :
    ‖particleField P b hN t X - particleField P b hN t Y‖ ≤ 2 * b.lip * ‖X - Y‖ := by
  have hsq : ‖particleField P b hN t X - particleField P b hN t Y‖ ^ 2 ≤
      (2 * b.lip * ‖X - Y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    have hcomp : ∀ i : Fin N,
        ‖particleField P b hN t X i - particleField P b hN t Y i‖ ^ 2 ≤
          2 * (b.lip : ℝ) ^ 2 * ‖X i - Y i‖ ^ 2 +
            2 * (b.lip : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖X j - Y j‖ ^ 2) := by
      intro i
      rw [l2_norm_sq_eq_integral, Finset.mul_sum]
      simp_rw [l2_norm_sq_eq_integral]
      have hint_L : Integrable (fun ω ↦ ‖(particleField P b hN t X i -
          particleField P b hN t Y i) ω‖ ^ 2) (P : Measure Ω) :=
        ((Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm).congr
          (ae_of_all _ fun _ ↦ (sq _).symm)
      have hint_comp : ∀ j : Fin N, Integrable (fun ω ↦ ‖(X j - Y j) ω‖ ^ 2) (P : Measure Ω) :=
        fun j ↦ ((Lp.memLp (X j - Y j)).norm.integrable_mul
          (Lp.memLp (X j - Y j)).norm).congr (ae_of_all _ fun _ ↦ (sq _).symm)
      have hae : ∀ᵐ ω ∂(P : Measure Ω),
          ‖(particleField P b hN t X i - particleField P b hN t Y i) ω‖ ^ 2 ≤
            2 * (b.lip : ℝ) ^ 2 * ‖(X i - Y i) ω‖ ^ 2 +
              2 * (b.lip : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2) := by
        have hsub_all : ∀ j : Fin N, ∀ᵐ ω ∂(P : Measure Ω),
            ((X j - Y j : L2Variable Ω P E) : Ω → E) ω = X j ω - Y j ω := fun j ↦ by
          filter_upwards [Lp.coeFn_sub (X j) (Y j)] with ω hω
          exact hω
        filter_upwards [Lp.coeFn_sub (particleField P b hN t X i) (particleField P b hN t Y i),
          particleField_ae P b hN t X i, particleField_ae P b hN t Y i,
          ae_all_iff.2 hsub_all] with ω w1 w2 w3 w4
        rw [w1, Pi.sub_apply, w2, w3]
        have hb := b.norm_sub_le t (X i ω) (Y i ω) (empiricalW2 hN fun j ↦ X j ω)
          (empiricalW2 hN fun j ↦ Y j ω)
        have hsq1 : ‖b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω) -
            b.toFun t (Y i ω) (empiricalW2 hN fun j ↦ Y j ω)‖ ^ 2 ≤
            ((b.lip : ℝ) * (‖X i ω - Y i ω‖ +
              dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        have hadd : (‖X i ω - Y i ω‖ +
            dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω)) ^ 2 ≤
            2 * ‖X i ω - Y i ω‖ ^ 2 +
              2 * dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω) ^ 2 :=
          (add_sq_le (a := ‖X i ω - Y i ω‖)
            (b := dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω))).trans
            (by rw [mul_add])
        have hemp := dist_empiricalW2_sq_le hN (fun j ↦ X j ω) (fun j ↦ Y j ω)
        have hsq2 : ((b.lip : ℝ) * (‖X i ω - Y i ω‖ +
            dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω))) ^ 2 ≤
            2 * (b.lip : ℝ) ^ 2 * ‖(X i - Y i) ω‖ ^ 2 +
              2 * (b.lip : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2) := by
          have hsum_w : ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2 = ∑ j : Fin N, ‖X j ω - Y j ω‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [w4 j]
          rw [mul_pow, w4 i, hsum_w]
          calc (b.lip : ℝ) ^ 2 * (‖X i ω - Y i ω‖ +
                dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω)) ^ 2
              ≤ (b.lip : ℝ) ^ 2 * (2 * ‖X i ω - Y i ω‖ ^ 2 +
                  2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖X j ω - Y j ω‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hadd.trans (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left hemp (by norm_num)))) (sq_nonneg _)
            _ = _ := by ring
        exact hsq1.trans hsq2
      have hint_R : Integrable (fun ω ↦ 2 * (b.lip : ℝ) ^ 2 * ‖(X i - Y i) ω‖ ^ 2 +
          2 * (b.lip : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2))
          (P : Measure Ω) :=
        ((hint_comp i).const_mul _).add
          (((integrable_finsetSum _ fun j _ ↦ hint_comp j).const_mul _).const_mul _)
      refine (integral_mono_ae hint_L hint_R hae).trans_eq ?_
      rw [integral_add ((hint_comp i).const_mul _)
          (((integrable_finsetSum _ fun j _ ↦ hint_comp j).const_mul _).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun j _ ↦ hint_comp j]
      simp_rw [Finset.mul_sum]
    calc ∑ i : Fin N, ‖(particleField P b hN t X - particleField P b hN t Y).ofLp i‖ ^ 2
        ≤ ∑ i : Fin N, (2 * (b.lip : ℝ) ^ 2 * ‖X i - Y i‖ ^ 2 +
            2 * (b.lip : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖X j - Y j‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = 2 * (b.lip : ℝ) ^ 2 * ∑ i : Fin N, ‖X i - Y i‖ ^ 2 +
            (N : ℝ) * (2 * (b.lip : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖X j - Y j‖ ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
      _ = (2 * (b.lip : ℝ)) ^ 2 * ∑ i : Fin N, ‖(X - Y).ofLp i‖ ^ 2 := by
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
          simp only [WithLp.ofLp_sub, Pi.sub_apply]; field_simp; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1 hsq

/-- Continuity in time of `t ↦ particleField P b hN t X` by `L²` dominated convergence. -/
theorem continuous_particleField_time {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (X : L2ParticleSpace Ω P E N) :
    Continuous fun t ↦ particleField P b hN t X := by
  have hcomp : ∀ i : Fin N, Continuous fun t ↦ particleField P b hN t X i := by
    intro i
    rw [continuous_iff_continuousAt]
    intro s
    let G : L2Variable Ω P ℝ := particleNormSum P X
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := s - 1) (b := s + 1)).exists_bound_of_continuousOn
      ((b.continuous_time 0 (empiricalW2 hN 0)).continuousOn)
    have hnear : ∀ᶠ t in 𝓝 s, t ∈ Icc (s - 1) (s + 1) := Icc_mem_nhds (by linarith) (by linarith)
    have hG := particleNormSum_ae P X
    have hconv := tendsto_eLpNorm_sub_of_dominated P (l := 𝓝 s)
      (g := fun t ω ↦ b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω))
      (g₀ := fun ω ↦ b.toFun s (X i ω) (empiricalW2 hN fun j ↦ X j ω))
      (bound := fun ω ↦ 4 * b.lip * ‖G ω‖ + 2 * C)
      (Eventually.of_forall fun t ↦ particle_aestronglyMeasurable P b hN t X i)
      (particle_aestronglyMeasurable P b hN s X i) ?_ ?_ ?_
    · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : ∀ t, ‖particleField P b hN t X i - particleField P b hN s X i‖ =
          (eLpNorm ((fun ω ↦ b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω)) -
            fun ω ↦ b.toFun s (X i ω) (empiricalW2 hN fun j ↦ X j ω)) 2
              (P : Measure Ω)).toReal := by
        intro t
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (particleField P b hN t X i) (particleField P b hN s X i),
          particleField_ae P b hN t X i, particleField_ae P b hN s X i] with ω w1 w2 w3
        rw [w1, Pi.sub_apply, w2, w3]; rfl
      simp_rw [hnorm]
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
      rwa [ENNReal.toReal_zero] at this
    · filter_upwards [hnear] with t ht
      filter_upwards [hG] with ω hωG
      have hd : dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN 0) ≤
          ∑ j : Fin N, ‖X j ω‖ := by
        refine (Real.le_sqrt_of_sq_le (dist_empiricalW2_sq_le hN _ 0)).trans ?_
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
        have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
        have hsum_le : ∑ j : Fin N, ‖X j ω - (0 : Fin N → E) j‖ ^ 2 ≤
            (∑ j : Fin N, ‖X j ω‖) ^ 2 := by
          simp only [Pi.zero_apply, sub_zero]
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ norm_nonneg _)
        calc (N : ℝ)⁻¹ * ∑ j : Fin N, ‖X j ω - (0 : Fin N → E) j‖ ^ 2
            ≤ 1 * (∑ j : Fin N, ‖X j ω‖) ^ 2 :=
              mul_le_mul hinv hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
          _ = (∑ j : Fin N, ‖X j ω‖) ^ 2 := one_mul _
      have hXi : ‖X i ω‖ ≤ ∑ j : Fin N, ‖X j ω‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j ω)) (Finset.mem_univ i)
      have ht1 := b.norm_sub_le t (X i ω) 0 (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN 0)
      have hs1 := b.norm_sub_le s 0 (X i ω) (empiricalW2 hN 0) (empiricalW2 hN fun j ↦ X j ω)
      simp only [sub_zero, zero_sub, norm_neg, dist_comm (empiricalW2 hN 0)] at ht1 hs1
      have hc1 := hC t ht
      have hc2 := hC s ⟨by linarith, by linarith⟩
      have h7 := norm_sub_le_norm_sub_add_norm_sub
        (b.toFun t (X i ω) (empiricalW2 hN fun j ↦ X j ω)) (b.toFun t 0 (empiricalW2 hN 0))
        (b.toFun s (X i ω) (empiricalW2 hN fun j ↦ X j ω))
      have h8 := norm_sub_le_norm_sub_add_norm_sub
        (b.toFun t 0 (empiricalW2 hN 0)) (b.toFun s 0 (empiricalW2 hN 0))
        (b.toFun s (X i ω) (empiricalW2 hN fun j ↦ X j ω))
      have h9 := _root_.norm_sub_le
        (b.toFun t 0 (empiricalW2 hN 0)) (b.toFun s 0 (empiricalW2 hN 0))
      have hnn : ∑ j : Fin N, ‖X j ω‖ ≤ ‖G ω‖ := by rw [hωG]; exact Real.le_norm_self _
      have hb0 : (0 : ℝ) ≤ b.lip := b.lip.2
      nlinarith
    · exact ((Lp.memLp G).norm.const_mul _).add (memLp_const _)
    · exact ae_of_all _ fun ω ↦ (b.continuous_time (X i ω) (empiricalW2 hN fun j ↦ X j ω)).tendsto s
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hcomp)

theorem continuous_particleField_comp {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) {X : ℝ → L2ParticleSpace Ω P E N}
    (hX : Continuous X) : Continuous fun t ↦ particleField P b hN t (X t) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ t, ‖particleField P b hN t (X t) - particleField P b hN s (X s)‖ ≤
      2 * b.lip * ‖X t - X s‖ + ‖particleField P b hN t (X s) - particleField P b hN s (X s)‖ :=
    fun t ↦ (norm_sub_le_norm_sub_add_norm_sub _ (particleField P b hN t (X s)) _).trans
      (add_le_add_left (norm_particleField_sub_le P b hN t (X t) (X s)) _)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hb ?_
  have h1 : Tendsto (fun t ↦ 2 * (b.lip : ℝ) * ‖X t - X s‖) (𝓝 s) (𝓝 0) := by
    have := ((hX.sub (continuous_const (y := X s))).norm.const_mul (2 * (b.lip : ℝ))).tendsto s
    simpa using this
  have h2 : Tendsto (fun t ↦ ‖particleField P b hN t (X s) - particleField P b hN s (X s)‖)
      (𝓝 s) (𝓝 0) := by
    have := (((continuous_particleField_time P b hN (X s)).sub
      (continuous_const (y := particleField P b hN s (X s)))).norm).tendsto s
    simpa using this
  simpa using h1.add h2

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Time-shifted interacting `N`-particle drift field used for Carathéodory ODE existence. -/
def shiftedParticleField {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (N_path : ℝ → L2ParticleSpace Ω P E N)
    (t : ℝ) (Z : L2ParticleSpace Ω P E N) : L2ParticleSpace Ω P E N :=
  particleField P b hN t (Z + N_path t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem isLocallyCaratheodoryLipschitz_shiftedParticleField {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N)
    (N_path : ℝ → L2ParticleSpace Ω P E N) (hNp : Continuous N_path) :
    ODE.IsLocallyCaratheodoryLipschitz (shiftedParticleField P b hN N_path)
      (fun _ ↦ 2 * (b.lip : ℝ)) := by
  have hc : ∀ Z, Continuous fun t ↦ shiftedParticleField P b hN N_path t Z := fun Z ↦
    continuous_particleField_comp P b hN (continuous_const.add hNp)
  refine ⟨locallyIntegrable_const _, ae_of_all _ fun _ ↦ by positivity,
    fun Z ↦ (hc Z).aestronglyMeasurable, (hc 0).locallyIntegrable, ae_of_all _ fun t Z Z' ↦ ?_⟩
  have := norm_particleField_sub_le P b hN t (Z + N_path t) (Z' + N_path t)
  rwa [add_sub_add_right_eq_sub] at this

/-- Constructed interacting `N`-particle solution on `L2ParticleSpace`. -/
def particleSolution {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (N_path : ℝ → L2ParticleSpace Ω P E N)
    (hNp : Continuous N_path) (ξ : L2ParticleSpace Ω P E N) (t : ℝ) :
    L2ParticleSpace Ω P E N :=
  (isLocallyCaratheodoryLipschitz_shiftedParticleField P b hN N_path hNp).evolution 0 ξ t +
    N_path t

/-- **Global well-posedness of the interacting `N`-particle system (`20.02`, `20.03`,
`[sznitman1991]`).** For any Lipschitz McKean–Vlasov drift `b`, any `N > 0`, any continuous `L²`
particle forcing `N_path`, and any `ξ ∈ L2ParticleSpace`, there is a unique continuous interacting
`N`-particle trajectory `X : ℝ → L2ParticleSpace` solving
`X_t = ξ + ∫₀ᵗ particleField(s, X_s) ds + N_path t`.
This differs from `[sznitman1991]` by allowing general `W₂`-Lipschitz law-dependent drifts on
arbitrary separable real Banach spaces under arbitrary continuous `L²` forcing. -/
@[main_result, cite sznitman1991 "Section I.1 (Interacting N-particle system)"
    (relation := adapted)]
theorem particleSystem_existsUnique {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (N_path : ℝ → L2ParticleSpace Ω P E N)
    (hNp : Continuous N_path) (ξ : L2ParticleSpace Ω P E N) :
    ∃! X : ℝ → L2ParticleSpace Ω P E N, Continuous X ∧
      ∀ t, X t = ξ + (∫ s in (0 : ℝ)..t, particleField P b hN s (X s)) + N_path t := by
  refine ⟨particleSolution P b hN N_path hNp ξ, ⟨?_, ?_⟩, ?_⟩
  · exact ((isLocallyCaratheodoryLipschitz_shiftedParticleField P b hN N_path
      hNp).continuous_evolution
      0 ξ).add hNp
  · intro t
    have h := (isLocallyCaratheodoryLipschitz_shiftedParticleField P b hN N_path
      hNp).evolution_eq_add_intervalIntegral 0 t ξ
    simp only [particleSolution]
    rw [h]
    rfl
  · rintro X ⟨hXc, hX⟩
    set hf := isLocallyCaratheodoryLipschitz_shiftedParticleField P b hN N_path hNp
    let Z : ℝ → L2ParticleSpace Ω P E N := fun t ↦ X t - N_path t
    have hZX : ∀ t, Z t + N_path t = X t := fun t ↦ sub_add_cancel _ _
    have hg : Continuous fun r ↦ shiftedParticleField P b hN N_path r (Z r) := by
      simp only [shiftedParticleField, hZX]
      exact continuous_particleField_comp P b hN hXc
    have hZeq : ∀ t, Z t = ξ + ∫ r in (0 : ℝ)..t, shiftedParticleField P b hN N_path r (Z r) := by
      intro t
      simp only [shiftedParticleField, hZX, Z]
      rw [hX t]
      abel
    have hZ0 : Z 0 = ξ := by simpa using hZeq 0
    have hint : ∀ a t,
        Z t = Z a + ∫ r in a..t, shiftedParticleField P b hN N_path r (Z r) := by
      intro a t
      rw [hZeq t, hZeq a, add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (μ := volume) 0 a) (hg.intervalIntegrable (μ := volume) a t)]
    have hac : ∀ u v, u ≤ v → AbsolutelyContinuousOnInterval Z u v ∧
        ∀ᵐ t ∂volume.restrict (Icc u v),
          HasDerivAt Z (shiftedParticleField P b hN N_path t (Z t)) t := by
      intro u v huv
      exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral huv
        (hg.integrableOn_Icc)).2 fun t _ ↦ hint u t
    have hZ : Z = hf.evolution 0 ξ := by
      refine hf.eq_evolution hZ0 (fun u v ↦ ?_) (fun u v ↦ ?_)
      · rcases le_total u v with huv | hvu
        · exact (hac u v huv).1
        · exact (hac v u hvu).1.symm
      · rcases le_or_gt u v with huv | hvu
        · exact (hac u v huv).2
        · rw [Icc_eq_empty (not_le.2 hvu), Measure.restrict_empty]
          simp
    funext t
    rw [← hZX t, hZ]
    rfl

end NonlinearParticleChaos

end OptimizationDynamics.McKeanVlasovFlow
