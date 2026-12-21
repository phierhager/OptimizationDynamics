/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Transport.MalaInvariance -- shake: keep

/-!
# Nonasymptotic `W₂` convergence of ULA for general `C¹` strongly convex Gibbs measures

We prove the Dalalyan / Durmus–Moulines nonasymptotic `W₂` bias and finite-iteration convergence
bounds for the Unadjusted Langevin Algorithm (ULA) targeting `gibbsMeasure U hU` on
`EuclideanSpace ℝ (Fin d)` for any `C¹` `m`-strongly convex `L`-smooth potential `U`:

1. Stationary score bound `∫ ‖∇U(x)‖² dπ_η ≤ 2 L d` for `0 < η ≤ 1 / L` by expanding
   `𝔼[‖X_{k+1} - x_*‖²]` at stationarity and applying `L⁻¹`-cocoercivity of `∇U`.
2. Step-halving synchronous noise coupling `(Z₁ + Z₂)/√2` between `K_η(π_η)` and `K_{η/2}²(π_η)`,
   giving `W₂(π_η, π_{η/2}) ≤ (L / m) √(d η)` and the dyadic geometric sum bound
   `W₂(π_η, π_{η / 2^N}) ≤ 4 (L / m) √(d η)`.
3. Identification of the `N → ∞` limit with `gibbsMeasure U hU` for `C^{2,1}` (`IsHessianLipschitz`)
   potentials using the one-step MALA comparison `ula_gibbsMeasure_oneStep_dist_le`.
4. Extension to arbitrary `C¹` `IsStronglyConvexSmooth` potentials `U` via Gaussian smoothing
   `smoothU U ε` as `ε → 0⁺`, yielding `W₂(π_h, π_U) ≤ 4 (L / m) √(d h)` and
   `W₂(Law(X_k), π_U) ≤ (1 - m h)^k W₂(μ₀, π_U) + 8 (L / m) √(d h)` [durmusmoulines2019].
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace OptimizationDynamics.Transport

variable {d : ℕ}

section UlaDefs

/-- The discrete-time ULA Markov transition kernel on `EuclideanSpace ℝ (Fin d)` with step size
`η > 0` and standard normal increments `stdNormalVec d`. -/
def ulaKernel (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.randomMap (stdNormalVec d)
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      langevinStep η gradU p.1 p.2)

lemma isMarkovKernel_ulaKernel
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (η : ℝ) :
    IsMarkovKernel (ulaKernel gradU η) :=
  Kernel.isMarkovKernel_randomMap (stdNormalVec d) (measurable_ulaMap hU η measurable_id)

lemma ulaKernel_apply_eq
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {η : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) :
    (ulaKernel gradU η x : Measure (EuclideanSpace ℝ (Fin d))) =
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ langevinStep η gradU x z) := by
  have hF : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      langevinStep η gradU p.1 p.2) := measurable_ulaMap hU η measurable_id
  rw [ulaKernel, Kernel.randomMap_apply (stdNormalVec d) hF]

/-- `n`-step ULA pushforward distribution in `WassersteinPProbability 2 0`. -/
def ulaIterate
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)) :=
  letI := isMarkovKernel_ulaKernel hU η
  ⟨(Kernel.probabilityPush (ulaKernel gradU η))^[n] μ₀.toProbabilityMeasure,
    ula_iterate_finiteMoment hU hη0 hηL (stdNormalVec d) id measurable_id
      (stdNormalVec_edist_sq_lt_top d) μ₀ n⟩

@[simp]
lemma ulaIterate_zero
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
    ulaIterate hU hη0 hηL μ₀ 0 = μ₀ := rfl

lemma ulaIterate_succ
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    ulaIterate hU hη0 hηL μ₀ (n + 1) =
      ulaIterate hU hη0 hηL (ulaIterate hU hη0 hηL μ₀ n) 1 := by
  apply WassersteinPProbability.ext
  let hsnd_i := isMarkovKernel_ulaKernel hU η
  have _ := hsnd_i
  change (Kernel.probabilityPush (ulaKernel gradU η))^[n + 1] μ₀.toProbabilityMeasure =
    Kernel.probabilityPush (ulaKernel gradU η)
      ((Kernel.probabilityPush (ulaKernel gradU η))^[n] μ₀.toProbabilityMeasure)
  rw [iterate_succ_apply']

/-- Unique invariant probability measure `π_η ∈ P₂(ℝ^d)` of the ULA kernel for `0 < η ≤ 1 / L`. -/
def ulaInvariant [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) :
    WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)) :=
  (hilbert_ula_contractive_convergence hU hη0 hηL (stdNormalVec d) id measurable_id
    (stdNormalVec_edist_sq_lt_top d)).choose

lemma ulaInvariant_invariant [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) :
    letI := isMarkovKernel_ulaKernel hU η
    Kernel.Invariant (ulaKernel gradU η)
      ((ulaInvariant hU hη0 hηL).toProbabilityMeasure : Measure _) :=
  (hilbert_ula_contractive_convergence hU hη0 hηL (stdNormalVec d) id measurable_id
    (stdNormalVec_edist_sq_lt_top d)).choose_spec.1

lemma ulaInvariant_congr_step [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η₁ η₂ : ℝ} (hη₁0 : 0 < η₁) (hη₁L : η₁ ≤ 1 / L)
    (hη₂0 : 0 < η₂) (hη₂L : η₂ ≤ 1 / L) (heq : η₁ = η₂) :
    ulaInvariant hU hη₁0 hη₁L = ulaInvariant hU hη₂0 hη₂L := by
  subst heq
  rfl

lemma ulaInvariant_iterate_eq [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) (n : ℕ) :
    ulaIterate hU hη0 hηL (ulaInvariant hU hη0 hηL) n = ulaInvariant hU hη0 hηL := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ulaIterate_succ, ih]
    apply WassersteinPProbability.ext
    apply Subtype.ext
    let _ := isMarkovKernel_ulaKernel hU η
    change ((ulaKernel gradU η) ∘ₘ
      ((ulaInvariant hU hη0 hηL).toProbabilityMeasure : Measure _)) = _
    exact ulaInvariant_invariant hU hη0 hηL

lemma ulaIterate_dist_le_invariant [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dist (ulaIterate hU hη0 hηL μ₀ n) (ulaInvariant hU hη0 hηL) ≤
      (1 - m * η) ^ n * dist μ₀ (ulaInvariant hU hη0 hηL) :=
  (hilbert_ula_contractive_convergence hU hη0 hηL (stdNormalVec d) id measurable_id
    (stdNormalVec_edist_sq_lt_top d)).choose_spec.2.2 μ₀ n

end UlaDefs

section IntegrabilityAndContraction

private lemma continuous_grad_of_sc'
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    Continuous gradU := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / L, div_pos hε hU.hL_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖gradU y - gradU x‖ ≤ L * ‖y - x‖ := hU.lip y x
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hU.hL_pos
    _ = ε := mul_div_cancel₀ ε hU.hL_pos.ne'

private lemma measure_prod_map_prodMap {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → C} {g : B → D} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  have hmf : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmg : IsProbabilityMeasure (ν.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (hf.prodMap hg) (MeasurableSet.prod hs ht),
    Measure.map_apply hf hs, Measure.map_apply hg ht,
    show Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) from rfl,
    Measure.prod_prod]

private lemma ulaKernel_prod_map
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (η : ℝ)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    letI := isMarkovKernel_ulaKernel hU η
    ((μ : Measure (EuclideanSpace ℝ (Fin d))).prod (stdNormalVec d).toMeasure).map
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        langevinStep η gradU q.1 q.2) =
      (Kernel.probabilityPush (ulaKernel gradU η) μ : Measure _) := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ langevinStep η gradU q.1 q.2
  have hK_meas : Measurable F := measurable_ulaMap hU η measurable_id
  ext s hs
  have hprod_m : Measurable ((F ⁻¹' s).indicator
      (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator (hs.preimage hK_meas)
  rw [Measure.map_apply hK_meas hs, ← lintegral_indicator_one (hs.preimage hK_meas),
    lintegral_prod _ hprod_m.aemeasurable]
  have hinner (x : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ z, (F ⁻¹' s).indicator 1 (x, z) ∂(stdNormalVec d).toMeasure) =
        (ulaKernel gradU η x) s := by
    let Fx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ F (x, z)
    have hxF : Measurable Fx := hK_meas.comp measurable_prodMk_left
    rw [ulaKernel_apply_eq hU x, Measure.map_apply hxF hs,
      ← lintegral_indicator_one (hs.preimage hxF)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : langevinStep η gradU x z ∈ s <;>
      simp [F, Fx, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  simp_rw [hinner]
  let _ := isMarkovKernel_ulaKernel hU η
  change (∫⁻ x, (ulaKernel gradU η x) s ∂(μ : Measure _)) =
    ((μ : Measure _).bind (ulaKernel gradU η)) s
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]

private lemma integrable_norm_sq_of_w2
    (μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      μ.toProbabilityMeasure.toMeasure := by
  refine ⟨by fun_prop, ?_⟩
  have hfin : (∫⁻ x, edist x (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ)
      ∂μ.toProbabilityMeasure.toMeasure) < ∞ := μ.finiteMoment
  have heq (x : EuclideanSpace ℝ (Fin d)) :
      ‖‖x‖ ^ 2‖ₑ = edist x (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ) := by
    rw [Real.enorm_of_nonneg (sq_nonneg _), edist_dist, dist_zero_right, ENNReal.rpow_two,
      ENNReal.ofReal_pow (norm_nonneg _)]
  have heq_int : (∫⁻ x, ‖‖x‖ ^ 2‖ₑ ∂μ.toProbabilityMeasure.toMeasure) =
      ∫⁻ x, edist x (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ)
        ∂μ.toProbabilityMeasure.toMeasure :=
    lintegral_congr_ae (Filter.Eventually.of_forall heq)
  change (∫⁻ x, ‖‖x‖ ^ 2‖ₑ ∂μ.toProbabilityMeasure.toMeasure) < ∞
  rw [heq_int]
  exact hfin

private lemma integrable_norm_sub_sq_of_w2
    (μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - v‖ ^ 2)
      (μ.toProbabilityMeasure : Measure _) := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * ‖x‖ ^ 2 + 2 * ‖v‖ ^ 2)
      (μ.toProbabilityMeasure : Measure _) :=
    ((integrable_norm_sq_of_w2 μ).const_mul 2).add (integrable_const _)
  refine hdom.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  have htri : ‖x - v‖ ≤ ‖x‖ + ‖v‖ := norm_sub_le x v
  calc ‖x - v‖ ^ 2 ≤ (‖x‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖v‖)]

private lemma integrable_grad_sq_of_w2
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradU x‖ ^ 2)
      (μ.toProbabilityMeasure : Measure _) := by
  have hc := continuous_grad_of_sc' hU
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      2 * ‖gradU 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2) (μ.toProbabilityMeasure : Measure _) :=
    (integrable_const _).add ((integrable_norm_sq_of_w2 μ).const_mul _)
  refine hdom.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hgx : ‖gradU x‖ ≤ ‖gradU 0‖ + L * ‖x‖ := by
    have h1 : ‖gradU x - gradU 0‖ ≤ L * ‖x‖ := by simpa [sub_zero] using hU.lip x 0
    linarith [norm_sub_norm_le (gradU x) (gradU 0)]
  calc ‖gradU x‖ ^ 2 ≤ (‖gradU 0‖ + L * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgx 2
    _ ≤ 2 * ‖gradU 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖gradU 0‖ - L * ‖x‖)]

/-- Synchronous coupling contraction of one ULA step on `P₂(ℝ^d)` for `0 < η ≤ 1 / L`. -/
lemma ulaPush_dist_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (μ ν : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
    dist (ulaIterate hU hη0 hηL μ 1) (ulaIterate hU hη0 hηL ν 1) ≤ (1 - m * η) * dist μ ν := by
  have hm0 := hU.hm_pos
  have h1mh : 0 ≤ 1 - m * η := by
    have : m * η ≤ L * (1 / L) := mul_le_mul hU.hm_le_L hηL hη0.le hU.hL_pos.le
    rw [mul_one_div_cancel hU.hL_pos.ne'] at this
    linarith
  obtain ⟨coup, hcoup, hcoup_opt⟩ := WassersteinPProbability.exists_optimal_wassersteinPCoupling 2
    (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
    (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
  have hcoup_prob : IsProbabilityMeasure coup := hcoup.isProbabilityMeasure
  let _ := hcoup_prob
  let coup₀ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    coup.prod (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d)))
  let φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (langevinStep η gradU p.1.1 p.2, langevinStep η gradU p.1.2 p.2)
  have hc_grad := continuous_grad_of_sc' hU
  have hφ_cont : Continuous φ := by
    unfold φ langevinStep gradientStep
    fun_prop
  have hφ_meas : Measurable φ := hφ_cont.measurable
  let coup' : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := coup₀.map φ
  have hK_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      langevinStep η gradU q.1 q.2) := measurable_ulaMap hU η measurable_id
  have hfst : Measure.map Prod.fst coup' =
      ((ulaIterate hU hη0 hηL μ 1).toProbabilityMeasure : Measure _) := by
    have hcomp : Prod.fst ∘ φ =
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep η gradU q.1 q.2) ∘ Prod.map Prod.fst id := rfl
    dsimp only [coup', coup₀]
    rw [Measure.map_map measurable_fst hφ_meas, hcomp,
      ← Measure.map_map hK_meas (measurable_fst.prodMap measurable_id),
      measure_prod_map_prodMap coup (stdNormalVec d).toMeasure measurable_fst measurable_id,
      Measure.map_id, hcoup.map_fst]
    exact ulaKernel_prod_map hU η μ.toProbabilityMeasure
  have hsnd : Measure.map Prod.snd coup' =
      ((ulaIterate hU hη0 hηL ν 1).toProbabilityMeasure : Measure _) := by
    have hcomp : Prod.snd ∘ φ =
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep η gradU q.1 q.2) ∘ Prod.map Prod.snd id := rfl
    dsimp only [coup', coup₀]
    rw [Measure.map_map measurable_snd hφ_meas, hcomp,
      ← Measure.map_map hK_meas (measurable_snd.prodMap measurable_id),
      measure_prod_map_prodMap coup (stdNormalVec d).toMeasure measurable_snd measurable_id,
      Measure.map_id, hcoup.map_snd]
    exact ulaKernel_prod_map hU η ν.toProbabilityMeasure
  have hcp : IsCoupling coup'
      ((ulaIterate hU hη0 hηL μ 1).toProbabilityMeasure : Measure _)
      ((ulaIterate hU hη0 hηL ν 1).toProbabilityMeasure : Measure _) := ⟨hfst, hsnd⟩
  have hpt (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin d)) :
      edist (langevinStep η gradU p.1 z) (langevinStep η gradU p.2 z) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((1 - m * η) ^ 2) * edist p.1 p.2 ^ (2 : ℝ) := by
    have hlip := hU.gradientStep_lipschitz hη0.le hηL p.1 p.2
    have hdiff : langevinStep η gradU p.1 z - langevinStep η gradU p.2 z =
        gradientStep η gradU p.1 - gradientStep η gradU p.2 := by
      dsimp [langevinStep]
      abel
    simp only [edist_dist, dist_eq_norm, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [hdiff]
    calc ‖gradientStep η gradU p.1 - gradientStep η gradU p.2‖ ^ 2
        ≤ ((1 - m * η) * ‖p.1 - p.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = (1 - m * η) ^ 2 * ‖p.1 - p.2‖ ^ 2 := by ring
  have hcost_le : wassersteinPCost 2
      ((ulaIterate hU hη0 hηL μ 1).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
      ((ulaIterate hU hη0 hηL ν 1).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal ((1 - m * η) ^ 2) *
        wassersteinPCost 2 μ.toProbabilityMeasure.toMeasure
          ν.toProbabilityMeasure.toMeasure := by
    calc wassersteinPCost 2 _ _
        ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂coup' := wassersteinPCost_le_lintegral hcp
      _ = ∫⁻ q, edist (φ q).1 (φ q).2 ^ (2 : ℝ) ∂coup₀ :=
          MeasureTheory.lintegral_map (by fun_prop) hφ_meas
      _ = ∫⁻ p, ∫⁻ z, edist (langevinStep η gradU p.1 z) (langevinStep η gradU p.2 z) ^ (2 : ℝ)
            ∂(stdNormalVec d : Measure _) ∂coup := lintegral_prod _ (by fun_prop)
      _ ≤ ∫⁻ p, ∫⁻ (_z : EuclideanSpace ℝ (Fin d)),
            ENNReal.ofReal ((1 - m * η) ^ 2) * edist p.1 p.2 ^ (2 : ℝ)
            ∂(stdNormalVec d).toMeasure ∂coup :=
          lintegral_mono fun p ↦ lintegral_mono fun z ↦ hpt p z
      _ = ∫⁻ p, ENNReal.ofReal ((1 - m * η) ^ 2) * edist p.1 p.2 ^ (2 : ℝ) ∂coup := by
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal ((1 - m * η) ^ 2) * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂coup :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal ((1 - m * η) ^ 2) * wassersteinPCost 2 _ _ := by rw [hcoup_opt]
  have hdist_sq : dist (ulaIterate hU hη0 hηL μ 1) (ulaIterate hU hη0 hηL ν 1) ^ (2 : ℝ) ≤
      ((1 - m * η) * dist μ ν) ^ (2 : ℝ) := by
    rw [WassersteinPProbability.dist_rpow_eq_cost, Real.mul_rpow h1mh dist_nonneg,
      WassersteinPProbability.dist_rpow_eq_cost]
    have hfin : wassersteinPCost 2
        (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
      (WassersteinPProbability.wassersteinPCost_lt_top (by norm_num)
        μ.finiteMoment ν.finiteMoment).ne
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hcost_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
    simpa [Real.rpow_two] using hreal
  have hsq' : dist (ulaIterate hU hη0 hηL μ 1) (ulaIterate hU hη0 hηL ν 1) ^ 2 ≤
      ((1 - m * η) * dist μ ν) ^ 2 := by
    simpa [Real.rpow_two] using hdist_sq
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg h1mh dist_nonneg)).mp hsq'

end IntegrabilityAndContraction

section ScoreAndHalving

private lemma inner_stdNormalVec_integral_zero
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫ ∂(stdNormalVec d : Measure _) = 0 := by
  have hint : Integrable id (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) :=
    stdNormalVec_integrable_id d
  have hmap := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint
  change ∫ z, (innerSL ℝ v) z ∂(stdNormalVec d : Measure _) = _
  dsimp only [id] at hmap
  rw [hmap, integral_stdNormalVec_eq_zero d, map_zero]

private lemma integrable_langevin_step_sq
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (η : ℝ) (μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖langevinStep η gradU p.1 p.2 - v‖ ^ 2)
      ((μ.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) := by
  have hcont_g := continuous_grad_of_sc' hU
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 - v‖ ^ 2)
      ((μ.toProbabilityMeasure : Measure _).prod (stdNormalVec d).toMeasure) :=
    (integrable_norm_sub_sq_of_w2 μ v).comp_fst (stdNormalVec d).toMeasure
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖gradU p.1‖ ^ 2)
      ((μ.toProbabilityMeasure : Measure _).prod (stdNormalVec d).toMeasure) :=
    (integrable_grad_sq_of_w2 hU μ).comp_fst (stdNormalVec d).toMeasure
  have hint3 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2)
      ((μ.toProbabilityMeasure : Measure _).prod (stdNormalVec d).toMeasure) :=
    (stdNormalVec_norm_pow_integrable d 2).comp_snd μ.toProbabilityMeasure.toMeasure
  have hdom := ((hint1.const_mul 3).add (hint2.const_mul (3 * η ^ 2))).add
    (hint3.const_mul (3 * (Real.sqrt (2 * η)) ^ 2))
  have haesm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖langevinStep η gradU p.1 p.2 - v‖ ^ 2)
      ((μ.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖langevinStep η gradU p.1 p.2 - v‖ ^ 2) := by
      unfold langevinStep gradientStep
      fun_prop
    exact hc.aestronglyMeasurable
  refine hdom.mono haesm (Filter.Eventually.of_forall fun p ↦ ?_)
  have hdom_nn : 0 ≤ 3 * ‖p.1 - v‖ ^ 2 + 3 * η ^ 2 * ‖gradU p.1‖ ^ 2 +
      3 * (Real.sqrt (2 * η)) ^ 2 * ‖p.2‖ ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hdom_nn]
  have hsplit : langevinStep η gradU p.1 p.2 - v =
      (p.1 - v) - η • gradU p.1 + Real.sqrt (2 * η) • p.2 := by
    dsimp [langevinStep, gradientStep]
    abel
  have htri : ‖langevinStep η gradU p.1 p.2 - v‖ ≤
      ‖p.1 - v‖ + |η| * ‖gradU p.1‖ + |Real.sqrt (2 * η)| * ‖p.2‖ := by
    rw [hsplit]
    calc ‖(p.1 - v) - η • gradU p.1 + Real.sqrt (2 * η) • p.2‖
        ≤ ‖(p.1 - v) - η • gradU p.1‖ + ‖Real.sqrt (2 * η) • p.2‖ := norm_add_le _ _
      _ ≤ ‖p.1 - v‖ + ‖η • gradU p.1‖ + ‖Real.sqrt (2 * η) • p.2‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖p.1 - v‖ + |η| * ‖gradU p.1‖ + |Real.sqrt (2 * η)| * ‖p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq_tri : ‖langevinStep η gradU p.1 p.2 - v‖ ^ 2 ≤
      (‖p.1 - v‖ + |η| * ‖gradU p.1‖ + |Real.sqrt (2 * η)| * ‖p.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hcalc := hsq_tri.trans (h3 _ _ _)
  rw [mul_pow, mul_pow, sq_abs, sq_abs] at hcalc
  calc ‖langevinStep η gradU p.1 p.2 - v‖ ^ 2
      ≤ 3 * ‖p.1 - v‖ ^ 2 + 3 * (η ^ 2 * ‖gradU p.1‖ ^ 2) +
          3 * ((Real.sqrt (2 * η)) ^ 2 * ‖p.2‖ ^ 2) := hcalc
    _ = 3 * ‖p.1 - v‖ ^ 2 + 3 * η ^ 2 * ‖gradU p.1‖ ^ 2 +
          3 * (Real.sqrt (2 * η)) ^ 2 * ‖p.2‖ ^ 2 := by ring

private lemma bregman_grad_sq_le_of_sc
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (a b : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * L)) * ‖gradU b - gradU a‖ ^ 2 ≤ U b - U a - ⟪gradU a, b - a⟫ := by
  have hL0 := hU.hL_pos
  have hm0 := hU.hm_pos
  let w := b - (1 / L) • (gradU b - gradU a)
  have hlow := hU.quad_lower a w
  have hup := hU.quad_upper b w
  have hquad_nn : 0 ≤ (m / 2) * ‖w - a‖ ^ 2 := mul_nonneg (half_pos hm0).le (sq_nonneg _)
  have hlow' : U a + ⟪gradU a, w - a⟫ ≤ U w := by linarith
  have hwa : w - a = (w - b) + (b - a) := by abel
  have hwb : w - b = -((1 / L) • (gradU b - gradU a)) := by dsimp [w]; abel
  have hcomb : ⟪gradU b - gradU a, w - b⟫ + (L / 2) * ‖w - b‖ ^ 2 =
      -(1 / (2 * L)) * ‖gradU b - gradU a‖ ^ 2 := by
    rw [hwb, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL0.le), mul_pow]
    field_simp [hL0.ne']
    ring
  rw [hwa, inner_add_right] at hlow'
  have hsub : ⟪gradU b - gradU a, w - b⟫ = ⟪gradU b, w - b⟫ - ⟪gradU a, w - b⟫ :=
    inner_sub_left _ _ _
  linarith

private lemma cocoercive_div_L
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (1 / L) * ‖gradU x - gradU y‖ ^ 2 ≤ ⟪gradU x - gradU y, x - y⟫ := by
  have h1 := bregman_grad_sq_le_of_sc hU y x
  have h2 := bregman_grad_sq_le_of_sc hU x y
  rw [norm_sub_rev (gradU y) (gradU x)] at h2
  have hin : ⟪gradU x - gradU y, x - y⟫ = -⟪gradU y, x - y⟫ - ⟪gradU x, y - x⟫ := by
    rw [show y - x = -(x - y) from by abel, inner_neg_right, inner_sub_left]
    ring
  have hsum : 1 / (2 * L) * ‖gradU x - gradU y‖ ^ 2 + 1 / (2 * L) * ‖gradU x - gradU y‖ ^ 2 =
      1 / L * ‖gradU x - gradU y‖ ^ 2 := by ring
  linarith [h1, h2, hin, hsum]

/-- **Stationary Fisher information / score bound:** at `π_η = ulaInvariant hU hη0 hηL` for
`0 < η ≤ 1 / L`, `∫ ‖∇U(x)‖² dπ_η ≤ 2 * L * d`. -/
lemma ulaInvariant_grad_sq_integral_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) :
    ∫ x, ‖gradU x‖ ^ 2 ∂((ulaInvariant hU hη0 hηL).toProbabilityMeasure : Measure _) ≤
      2 * L * d := by
  have hL0 := hU.hL_pos
  obtain ⟨xStar, hxStar⟩ := hU.exists_grad_eq_zero
  let piEta := ((ulaInvariant hU hη0 hηL).toProbabilityMeasure :
    Measure (EuclideanSpace ℝ (Fin d)))
  have hinv : ulaKernel gradU η ∘ₘ piEta = piEta := ulaInvariant_invariant hU hη0 hηL
  let _ := isMarkovKernel_ulaKernel hU η
  have hLHS : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖langevinStep η gradU p.1 p.2 - xStar‖ ^ 2 ∂(piEta.prod (stdNormalVec d : Measure _)) =
      ∫ x, ‖x - xStar‖ ^ 2 ∂piEta := by
    have hmap_pi : (piEta.prod (stdNormalVec d : Measure _)).map
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep η gradU q.1 q.2) = piEta := by
      rw [ulaKernel_prod_map hU η (ulaInvariant hU hη0 hηL).toProbabilityMeasure]
      exact hinv
    have hK_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        langevinStep η gradU q.1 q.2) := measurable_ulaMap hU η measurable_id
    have hint_y : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xStar‖ ^ 2)
        ((piEta.prod (stdNormalVec d : Measure _)).map
          (fun q ↦ langevinStep η gradU q.1 q.2)) := by
      fun_prop
    calc ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖langevinStep η gradU p.1 p.2 - xStar‖ ^ 2
            ∂(piEta.prod (stdNormalVec d : Measure _))
        = ∫ y, ‖y - xStar‖ ^ 2 ∂((piEta.prod (stdNormalVec d : Measure _)).map
            (fun q ↦ langevinStep η gradU q.1 q.2)) :=
          (integral_map hK_meas.aemeasurable hint_y).symm
      _ = ∫ x, ‖x - xStar‖ ^ 2 ∂piEta := by rw [hmap_pi]
  have hprod_int := integrable_langevin_step_sq hU η (ulaInvariant hU hη0 hηL) xStar
  have hx_int : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) piEta :=
    integrable_norm_sub_sq_of_w2 (ulaInvariant hU hη0 hηL) xStar
  have hg_int : Integrable (fun x ↦ ‖gradU x‖ ^ 2) piEta :=
    integrable_grad_sq_of_w2 hU (ulaInvariant hU hη0 hηL)
  have hc_g := continuous_grad_of_sc' hU
  have hgs_int : Integrable (fun x ↦ ‖gradientStep η gradU x - xStar‖ ^ 2) piEta := by
    have hdom := (hx_int.const_mul 2).add (hg_int.const_mul (2 * η ^ 2))
    refine hdom.mono (by unfold gradientStep; fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * η ^ 2 * ‖gradU x‖ ^ 2 :=
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn]
    have hd : gradientStep η gradU x - xStar = (x - xStar) - η • gradU x := by
      dsimp [gradientStep]; abel
    have htri : ‖gradientStep η gradU x - xStar‖ ≤ ‖x - xStar‖ + |η| * ‖gradU x‖ := by
      rw [hd]
      calc ‖(x - xStar) - η • gradU x‖ ≤ ‖x - xStar‖ + ‖η • gradU x‖ := norm_sub_le _ _
        _ = ‖x - xStar‖ + |η| * ‖gradU x‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (show (‖x - xStar‖ + |η| * ‖gradU x‖) ^ 2 ≤
        2 * ‖x - xStar‖ ^ 2 + 2 * (|η| * ‖gradU x‖) ^ 2 by
        nlinarith [sq_nonneg (‖x - xStar‖ - |η| * ‖gradU x‖)])
    rw [mul_pow, sq_abs] at hsq
    calc ‖gradientStep η gradU x - xStar‖ ^ 2
        ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * (η ^ 2 * ‖gradU x‖ ^ 2) := hsq
      _ = 2 * ‖x - xStar‖ ^ 2 + 2 * η ^ 2 * ‖gradU x‖ ^ 2 := by ring
  have hRHS : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖langevinStep η gradU p.1 p.2 - xStar‖ ^ 2 ∂(piEta.prod (stdNormalVec d : Measure _)) =
      ∫ x, ‖gradientStep η gradU x - xStar‖ ^ 2 ∂piEta + 2 * η * d := by
    rw [integral_prod _ hprod_int]
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        ∫ z, ‖langevinStep η gradU x z - xStar‖ ^ 2 ∂(stdNormalVec d : Measure _) =
          ‖gradientStep η gradU x - xStar‖ ^ 2 + 2 * η * d := by
      have hexp (z : EuclideanSpace ℝ (Fin d)) :
          ‖langevinStep η gradU x z - xStar‖ ^ 2 =
            ‖gradientStep η gradU x - xStar‖ ^ 2 +
              2 * Real.sqrt (2 * η) * ⟪gradientStep η gradU x - xStar, z⟫ +
              (2 * η) * ‖z‖ ^ 2 := by
        have hdiff : langevinStep η gradU x z - xStar =
            (gradientStep η gradU x - xStar) + Real.sqrt (2 * η) • z := by
          dsimp [langevinStep]
          abel
        rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
        ring
      simp_rw [hexp]
      have hz0 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦
          ‖gradientStep η gradU x - xStar‖ ^ 2) (stdNormalVec d : Measure _) := integrable_const _
      have hz1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          2 * Real.sqrt (2 * η) * ⟪gradientStep η gradU x - xStar, z⟫)
          (stdNormalVec d : Measure _) :=
        ((innerSL ℝ (gradientStep η gradU x - xStar)).integrable_comp
          (stdNormalVec_integrable_id d)).const_mul _
      have hz2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (2 * η) * ‖z‖ ^ 2)
          (stdNormalVec d : Measure _) :=
        (stdNormalVec_norm_pow_integrable d 2).const_mul _
      have hadd1 := integral_add (hz0.add hz1) hz2
      have hadd2 := integral_add hz0 hz1
      calc ∫ z : EuclideanSpace ℝ (Fin d),
              ‖gradientStep η gradU x - xStar‖ ^ 2 +
                2 * Real.sqrt (2 * η) * ⟪gradientStep η gradU x - xStar, z⟫ + (2 * η) * ‖z‖ ^ 2
              ∂(stdNormalVec d : Measure _)
          = (∫ z : EuclideanSpace ℝ (Fin d),
                ‖gradientStep η gradU x - xStar‖ ^ 2 +
                  2 * Real.sqrt (2 * η) * ⟪gradientStep η gradU x - xStar, z⟫
                ∂(stdNormalVec d : Measure _)) +
              ∫ z : EuclideanSpace ℝ (Fin d), (2 * η) * ‖z‖ ^ 2 ∂(stdNormalVec d : Measure _) :=
            hadd1
        _ = (∫ _z : EuclideanSpace ℝ (Fin d), ‖gradientStep η gradU x - xStar‖ ^ 2
                ∂(stdNormalVec d : Measure _)) +
              (∫ z : EuclideanSpace ℝ (Fin d),
                2 * Real.sqrt (2 * η) * ⟪gradientStep η gradU x - xStar, z⟫
                ∂(stdNormalVec d : Measure _)) +
              ∫ z : EuclideanSpace ℝ (Fin d), (2 * η) * ‖z‖ ^ 2 ∂(stdNormalVec d : Measure _) := by
            rw [hadd2]
        _ = ‖gradientStep η gradU x - xStar‖ ^ 2 + 2 * η * d := by
            rw [integral_const, integral_const_mul, inner_stdNormalVec_integral_zero, mul_zero,
              add_zero, integral_const_mul, integral_norm_sq_stdNormalVec]
            simp [smul_eq_mul]
    simp_rw [hinner]
    rw [integral_add hgs_int (integrable_const _), integral_const]
    simp [smul_eq_mul]
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      ‖gradientStep η gradU x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (η / L) * ‖gradU x‖ ^ 2 := by
    have hcoc := cocoercive_div_L hU x xStar
    simp only [hxStar, sub_zero] at hcoc
    have hd : gradientStep η gradU x - xStar = (x - xStar) - η • gradU x := by
      dsimp [gradientStep]; abel
    rw [hd, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη0.le, mul_pow]
    have hcross : 2 * (η / L) * ‖gradU x‖ ^ 2 ≤ 2 * (η * ⟪x - xStar, gradU x⟫) := by
      rw [real_inner_comm]
      calc 2 * (η / L) * ‖gradU x‖ ^ 2 = 2 * η * ((1 / L) * ‖gradU x‖ ^ 2) := by ring
        _ ≤ 2 * η * ⟪gradU x, x - xStar⟫ := by gcongr
        _ = 2 * (η * ⟪gradU x, x - xStar⟫) := by ring
    have hη_sq : η ^ 2 ≤ η / L := by
      calc η ^ 2 = η * η := by ring
        _ ≤ η * (1 / L) := by gcongr
        _ = η / L := by ring
    have hquad : η ^ 2 * ‖gradU x‖ ^ 2 ≤ (η / L) * ‖gradU x‖ ^ 2 := by gcongr
    linarith [hcross, hquad]
  have hint_diff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2 - (η / L) * ‖gradU x‖ ^ 2) piEta :=
    hx_int.sub (hg_int.const_mul _)
  have hineq : ∫ x, ‖gradientStep η gradU x - xStar‖ ^ 2 ∂piEta ≤
      (∫ x, ‖x - xStar‖ ^ 2 ∂piEta) - (η / L) * ∫ x, ‖gradU x‖ ^ 2 ∂piEta := by
    calc ∫ x, ‖gradientStep η gradU x - xStar‖ ^ 2 ∂piEta
        ≤ ∫ x, (‖x - xStar‖ ^ 2 - (η / L) * ‖gradU x‖ ^ 2) ∂piEta :=
          integral_mono hgs_int hint_diff hpoint
      _ = (∫ x, ‖x - xStar‖ ^ 2 ∂piEta) - (η / L) * ∫ x, ‖gradU x‖ ^ 2 ∂piEta := by
          rw [integral_sub hx_int (hg_int.const_mul _), integral_const_mul]
  have hcombined : (η / L) * ∫ x, ‖gradU x‖ ^ 2 ∂piEta ≤ 2 * η * d := by
    linarith [hLHS, hRHS]
  have hmul := mul_le_mul_of_nonneg_left hcombined (show 0 ≤ L / η by positivity)
  have hlhs_eq : (L / η) * ((η / L) * ∫ x, ‖gradU x‖ ^ 2 ∂piEta) =
      ∫ x, ‖gradU x‖ ^ 2 ∂piEta := by
    field_simp [hη0.ne', hL0.ne']
  have hrhs_eq : (L / η) * (2 * η * d) = 2 * L * d := by
    field_simp [hη0.ne']
  linarith

private lemma measure_prod_assoc_inv {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν₁ : Measure B) (ν₂ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    (μ.prod (ν₁.prod ν₂)).map (fun p : A × (B × C) ↦ ((p.1, p.2.1), p.2.2)) =
      (μ.prod ν₁).prod ν₂ := by
  let assocInv : A × (B × C) → (A × B) × C := fun p ↦ ((p.1, p.2.1), p.2.2)
  have hassoc : Measurable assocInv :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hassoc (MeasurableSet.prod hs ht),
    Measure.prod_apply (hassoc (MeasurableSet.prod hs ht))]
  have hpre (x : A) :
      Prod.mk x ⁻¹' (assocInv ⁻¹' (s ×ˢ t)) = (Prod.mk x ⁻¹' s) ×ˢ t := rfl
  simp_rw [hpre, Measure.prod_prod, lintegral_mul_const' _ _ (measure_lt_top ν₂ t).ne]
  rw [← Measure.prod_apply hs]

private lemma twoStep_ulaKernel_map_eq
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (δ : ℝ) (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    letI := isMarkovKernel_ulaKernel hU δ
    ((μ : Measure (EuclideanSpace ℝ (Fin d))).prod
      ((stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))).prod
        (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))))).map
      (fun p ↦ langevinStep δ gradU (langevinStep δ gradU p.1 p.2.1) p.2.2) =
      ((Kernel.probabilityPush (ulaKernel gradU δ))^[2] μ : Measure _) := by
  let step : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ langevinStep δ gradU q.1 q.2
  have hstep : Measurable step := measurable_ulaMap hU δ measurable_id
  let assocInv : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((p.1, p.2.1), p.2.2)
  have hassoc : Measurable assocInv :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hcomp :
      (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          langevinStep δ gradU (langevinStep δ gradU p.1 p.2.1) p.2.2) =
        step ∘ (Prod.map step id ∘ assocInv) := rfl
  rw [hcomp, ← Measure.map_map hstep ((hstep.prodMap measurable_id).comp hassoc),
    ← Measure.map_map (hstep.prodMap measurable_id) hassoc,
    measure_prod_assoc_inv, measure_prod_map_prodMap _ _ hstep measurable_id,
    Measure.map_id, ulaKernel_prod_map hU δ μ]
  let _ := isMarkovKernel_ulaKernel hU δ
  rw [ulaKernel_prod_map hU δ (Kernel.probabilityPush (ulaKernel gradU δ) μ)]
  rw [Function.iterate_succ_apply', Function.iterate_one]

/-- **Halving two-step synchronous noise coupling:** for `δ = η / 2` and `0 < η ≤ 1 / L`,
`W₂(π_η, K_δ²(π_η)) ≤ √(3 / 8) * L * √(d * η) * η`. -/
lemma ula_halving_twoStep_dist_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) :
    let δ := η / 2
    have hδ0 : 0 < δ := half_pos hη0
    have hδL : δ ≤ 1 / L := by dsimp [δ]; linarith
    dist (ulaInvariant hU hη0 hηL) (ulaIterate hU hδ0 hδL (ulaInvariant hU hη0 hηL) 2) ≤
      Real.sqrt (3 / 8) * L * Real.sqrt (d * η) * η := by
  intro δ hδ0 hδL
  have hL0 := hU.hL_pos
  let piEta := ulaInvariant hU hη0 hηL
  let pi₀ : Measure (EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    (piEta.toProbabilityMeasure : Measure _).prod
      ((stdNormalVec d : Measure _).prod (stdNormalVec d : Measure _))
  let φ : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (langevinStep η gradU p.1 ((1 / Real.sqrt 2) • (p.2.1 + p.2.2)),
      langevinStep δ gradU (langevinStep δ gradU p.1 p.2.1) p.2.2)
  have hc_grad := continuous_grad_of_sc' hU
  have hφ_cont : Continuous φ := by
    unfold φ langevinStep gradientStep
    fun_prop
  have hφ_meas : Measurable φ := hφ_cont.measurable
  let coup : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := pi₀.map φ
  have hfst : Measure.map Prod.fst coup = (piEta.toProbabilityMeasure : Measure _) := by
    have hcomp : Prod.fst ∘ φ =
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep η gradU q.1 q.2) ∘
        Prod.map id (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 / Real.sqrt 2) • (q.1 + q.2)) := rfl
    have hm_s : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / Real.sqrt 2) • (q.1 + q.2)) := by fun_prop
    have hK_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        langevinStep η gradU q.1 q.2) := measurable_ulaMap hU η measurable_id
    dsimp only [coup, pi₀]
    rw [Measure.map_map measurable_fst hφ_meas, hcomp,
      ← Measure.map_map hK_meas (measurable_id.prodMap hm_s),
      measure_prod_map_prodMap piEta.toProbabilityMeasure.toMeasure
        ((stdNormalVec d).toMeasure.prod (stdNormalVec d).toMeasure) measurable_id hm_s,
      Measure.map_id, stdNormalVec_sum_div_sqrt_two d,
      ulaKernel_prod_map hU η piEta.toProbabilityMeasure]
    let _ := isMarkovKernel_ulaKernel hU η
    exact ulaInvariant_invariant hU hη0 hηL
  have hsnd : Measure.map Prod.snd coup =
      ((ulaIterate hU hδ0 hδL piEta 2).toProbabilityMeasure : Measure _) := by
    have hcomp : Prod.snd ∘ φ =
        fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        langevinStep δ gradU (langevinStep δ gradU p.1 p.2.1) p.2.2 := rfl
    rw [Measure.map_map measurable_snd hφ_meas, hcomp]
    exact twoStep_ulaKernel_map_eq hU δ piEta.toProbabilityMeasure
  have hcp : IsCoupling coup (piEta.toProbabilityMeasure : Measure _)
      ((ulaIterate hU hδ0 hδL piEta 2).toProbabilityMeasure : Measure _) := ⟨hfst, hsnd⟩
  have hdiff_pt (x z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
      ‖langevinStep η gradU x ((1 / Real.sqrt 2) • (z₁ + z₂)) -
        langevinStep δ gradU (langevinStep δ gradU x z₁) z₂‖ ≤
        δ * L * ‖langevinStep δ gradU x z₁ - x‖ := by
    have hsqrt : Real.sqrt (2 * η) * (1 / Real.sqrt 2) = Real.sqrt (2 * δ) := by
      have h2η : 2 * η = 2 * (2 * δ) := by dsimp [δ]; ring
      rw [h2η, Real.sqrt_mul (by positivity) (2 * δ)]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    have hnoise : Real.sqrt (2 * η) • ((1 / Real.sqrt 2) • (z₁ + z₂)) =
        Real.sqrt (2 * δ) • z₁ + Real.sqrt (2 * δ) • z₂ := by
      rw [smul_smul, hsqrt, smul_add]
    have hvec : langevinStep η gradU x ((1 / Real.sqrt 2) • (z₁ + z₂)) -
        langevinStep δ gradU (langevinStep δ gradU x z₁) z₂ =
        δ • (gradU (langevinStep δ gradU x z₁) - gradU x) := by
      dsimp [langevinStep, gradientStep]
      rw [hnoise, show η = δ + δ from by dsimp [δ]; ring, add_smul, smul_sub]
      abel
    rw [hvec, norm_smul, Real.norm_of_nonneg hδ0.le]
    calc δ * ‖gradU (langevinStep δ gradU x z₁) - gradU x‖
        ≤ δ * (L * ‖langevinStep δ gradU x z₁ - x‖) := by gcongr; exact hU.lip _ _
      _ = δ * L * ‖langevinStep δ gradU x z₁ - x‖ := by ring
  have hint_jump : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2)
      (piEta.toProbabilityMeasure.toMeasure.prod (stdNormalVec d).toMeasure) := by
    have hg_int := (integrable_grad_sq_of_w2 hU piEta).comp_fst (stdNormalVec d).toMeasure
    have hz_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.2‖ ^ 2) (piEta.toProbabilityMeasure.toMeasure.prod (stdNormalVec d).toMeasure) :=
      (stdNormalVec_norm_pow_integrable d 2).comp_snd piEta.toProbabilityMeasure.toMeasure
    have hdom := (hg_int.const_mul (2 * δ ^ 2)).add (hz_int.const_mul (2 * (Real.sqrt (2 * δ)) ^ 2))
    have haesm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2)
        ((piEta.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) := by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2) := by
        unfold langevinStep gradientStep; fun_prop
      exact hc.aestronglyMeasurable
    refine hdom.mono haesm (Filter.Eventually.of_forall fun p ↦ ?_)
    have hnn : 0 ≤ 2 * δ ^ 2 * ‖gradU p.1‖ ^ 2 + 2 * (Real.sqrt (2 * δ)) ^ 2 * ‖p.2‖ ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn]
    have hsub : langevinStep δ gradU p.1 p.2 - p.1 =
        -(δ • gradU p.1) + Real.sqrt (2 * δ) • p.2 := by
      dsimp [langevinStep, gradientStep]; abel
    have htri : ‖langevinStep δ gradU p.1 p.2 - p.1‖ ≤
        δ * ‖gradU p.1‖ + Real.sqrt (2 * δ) * ‖p.2‖ := by
      rw [hsub]
      calc ‖-(δ • gradU p.1) + Real.sqrt (2 * δ) • p.2‖
          ≤ ‖-(δ • gradU p.1)‖ + ‖Real.sqrt (2 * δ) • p.2‖ := norm_add_le _ _
        _ = δ * ‖gradU p.1‖ + Real.sqrt (2 * δ) * ‖p.2‖ := by
            rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hδ0.le,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (show (δ * ‖gradU p.1‖ + Real.sqrt (2 * δ) * ‖p.2‖) ^ 2 ≤
        2 * (δ * ‖gradU p.1‖) ^ 2 + 2 * (Real.sqrt (2 * δ) * ‖p.2‖) ^ 2 by
        nlinarith [sq_nonneg (δ * ‖gradU p.1‖ - Real.sqrt (2 * δ) * ‖p.2‖)])
    rw [mul_pow, mul_pow] at hsq
    linarith
  have hL2_jump : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2
        ∂((piEta.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) ≤
      3 * δ * d := by
    rw [integral_prod _ hint_jump]
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        ∫ z, ‖langevinStep δ gradU x z - x‖ ^ 2 ∂(stdNormalVec d : Measure _) =
          δ ^ 2 * ‖gradU x‖ ^ 2 + 2 * δ * d := by
      have hexp (z : EuclideanSpace ℝ (Fin d)) :
          ‖langevinStep δ gradU x z - x‖ ^ 2 =
            δ ^ 2 * ‖gradU x‖ ^ 2 +
              2 * Real.sqrt (2 * δ) * ⟪-(δ • gradU x), z⟫ + (2 * δ) * ‖z‖ ^ 2 := by
        have hsub : langevinStep δ gradU x z - x = -(δ • gradU x) + Real.sqrt (2 * δ) • z := by
          dsimp [langevinStep, gradientStep]; abel
        rw [hsub, norm_add_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le, mul_pow,
          inner_smul_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity)]
        ring
      simp_rw [hexp]
      have hz0 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦
          δ ^ 2 * ‖gradU x‖ ^ 2) (stdNormalVec d : Measure _) := integrable_const _
      have hz1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          2 * Real.sqrt (2 * δ) * ⟪-(δ • gradU x), z⟫) (stdNormalVec d : Measure _) :=
        ((innerSL ℝ (-(δ • gradU x))).integrable_comp (stdNormalVec_integrable_id d)).const_mul _
      have hz2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (2 * δ) * ‖z‖ ^ 2)
          (stdNormalVec d : Measure _) :=
        (stdNormalVec_norm_pow_integrable d 2).const_mul _
      have hadd1 := integral_add (hz0.add hz1) hz2
      have hadd2 := integral_add hz0 hz1
      calc ∫ z : EuclideanSpace ℝ (Fin d),
              δ ^ 2 * ‖gradU x‖ ^ 2 + 2 * Real.sqrt (2 * δ) * ⟪-(δ • gradU x), z⟫ +
                (2 * δ) * ‖z‖ ^ 2 ∂(stdNormalVec d : Measure _)
          = (∫ z : EuclideanSpace ℝ (Fin d),
                δ ^ 2 * ‖gradU x‖ ^ 2 + 2 * Real.sqrt (2 * δ) * ⟪-(δ • gradU x), z⟫
                ∂(stdNormalVec d : Measure _)) +
              ∫ z : EuclideanSpace ℝ (Fin d), (2 * δ) * ‖z‖ ^ 2 ∂(stdNormalVec d : Measure _) :=
            hadd1
        _ = (∫ _z : EuclideanSpace ℝ (Fin d), δ ^ 2 * ‖gradU x‖ ^ 2 ∂(stdNormalVec d : Measure _)) +
              (∫ z : EuclideanSpace ℝ (Fin d), 2 * Real.sqrt (2 * δ) * ⟪-(δ • gradU x), z⟫
                ∂(stdNormalVec d : Measure _)) +
              ∫ z : EuclideanSpace ℝ (Fin d), (2 * δ) * ‖z‖ ^ 2 ∂(stdNormalVec d : Measure _) := by
            rw [hadd2]
        _ = δ ^ 2 * ‖gradU x‖ ^ 2 + 2 * δ * d := by
            rw [integral_const, integral_const_mul, inner_stdNormalVec_integral_zero, mul_zero,
              add_zero, integral_const_mul, integral_norm_sq_stdNormalVec]
            simp [smul_eq_mul]
    simp_rw [hinner]
    rw [integral_add ((integrable_grad_sq_of_w2 hU piEta).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    have hgrad := ulaInvariant_grad_sq_integral_le hU hη0 hηL
    have hδL2 : δ * (2 * L) ≤ 1 := by
      have : η * L ≤ 1 := by
        calc η * L ≤ (1 / L) * L := by gcongr
          _ = 1 := one_div_mul_cancel hL0.ne'
      dsimp [δ]; linarith
    calc δ ^ 2 * ∫ x, ‖gradU x‖ ^ 2 ∂(piEta.toProbabilityMeasure : Measure _) + 2 * δ * d
        ≤ δ ^ 2 * (2 * L * d) + 2 * δ * d := by gcongr
      _ = (δ * (2 * L)) * (δ * d) + 2 * δ * d := by ring
      _ ≤ 1 * (δ * d) + 2 * δ * d := by gcongr
      _ = 3 * δ * d := by ring
  have hcost_le : wassersteinPCost 2
      (piEta.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
      ((ulaIterate hU hδ0 hδL piEta 2).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal ((δ * L) ^ 2 * (3 * δ * d)) := by
    have hm_int : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((δ * L) ^ 2 * ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (δ * L) ^ 2 * ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2) := by
        unfold langevinStep gradientStep; fun_prop
      exact hc.measurable
    have hm_φ : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        edist (φ p).1 (φ p).2 ^ (2 : ℝ)) := by fun_prop
    have hm_φx (x : EuclideanSpace ℝ (Fin d)) :
        Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          edist (φ (x, q)).1 (φ (x, q)).2 ^ (2 : ℝ)) := by fun_prop
    calc wassersteinPCost 2 _ _
        ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂coup := wassersteinPCost_le_lintegral hcp
      _ = ∫⁻ p, edist (φ p).1 (φ p).2 ^ (2 : ℝ) ∂pi₀ :=
          MeasureTheory.lintegral_map (by fun_prop) hφ_meas
      _ = ∫⁻ x, ∫⁻ q, edist (φ (x, q)).1 (φ (x, q)).2 ^ (2 : ℝ)
            ∂((stdNormalVec d : Measure _).prod (stdNormalVec d : Measure _))
            ∂(piEta.toProbabilityMeasure : Measure _) := by
          dsimp only [pi₀]
          exact lintegral_prod _ hm_φ.aemeasurable
      _ = ∫⁻ x, ∫⁻ z₁, ∫⁻ z₂, edist (φ (x, (z₁, z₂))).1 (φ (x, (z₁, z₂))).2 ^ (2 : ℝ)
            ∂(stdNormalVec d : Measure _) ∂(stdNormalVec d : Measure _)
            ∂(piEta.toProbabilityMeasure : Measure _) := by
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          exact lintegral_prod _ (hm_φx x).aemeasurable
      _ ≤ ∫⁻ x, ∫⁻ z₁, ∫⁻ (_z₂ : EuclideanSpace ℝ (Fin d)),
            ENNReal.ofReal ((δ * L) ^ 2 * ‖langevinStep δ gradU x z₁ - x‖ ^ 2)
            ∂(stdNormalVec d).toMeasure ∂(stdNormalVec d).toMeasure
            ∂piEta.toProbabilityMeasure.toMeasure := by
          refine lintegral_mono fun x ↦ lintegral_mono fun z₁ ↦ lintegral_mono fun z₂ ↦ ?_
          simp only [edist_dist, dist_eq_norm, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdiff_pt x z₁ z₂) 2
          rwa [mul_pow] at h1
      _ = ∫⁻ x, ∫⁻ z₁,
            ENNReal.ofReal ((δ * L) ^ 2 * ‖langevinStep δ gradU x z₁ - x‖ ^ 2)
            ∂(stdNormalVec d).toMeasure ∂piEta.toProbabilityMeasure.toMeasure := by
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun z₁ ↦ ?_)
          dsimp only
          rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ p, ENNReal.ofReal ((δ * L) ^ 2 * ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2)
            ∂((piEta.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) :=
          (lintegral_prod _ hm_int.aemeasurable).symm
      _ = ENNReal.ofReal (∫ p, (δ * L) ^ 2 * ‖langevinStep δ gradU p.1 p.2 - p.1‖ ^ 2
            ∂((piEta.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _))) :=
          (ofReal_integral_eq_lintegral_ofReal (hint_jump.const_mul _)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
      _ ≤ ENNReal.ofReal ((δ * L) ^ 2 * (3 * δ * d)) := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL2_jump (sq_nonneg _))
  have hdist_sq : dist piEta (ulaIterate hU hδ0 hδL piEta 2) ^ 2 ≤
      (Real.sqrt (3 / 8) * L * Real.sqrt (d * η) * η) ^ 2 := by
    rw [show dist piEta (ulaIterate hU hδ0 hδL piEta 2) ^ 2 =
        dist piEta (ulaIterate hU hδ0 hδL piEta 2) ^ (2 : ℝ) from (Real.rpow_two _).symm,
      WassersteinPProbability.dist_rpow_eq_cost]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost_le
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hrhs_eq : (δ * L) ^ 2 * (3 * δ * d) =
        (Real.sqrt (3 / 8) * L * Real.sqrt (d * η) * η) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) hη0.le)]
      dsimp [δ]
      ring
    linarith
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hdist_sq

/-- **Dyadic step-halving invariant distance bound:** for `δ = η / 2` and `0 < η ≤ 1 / L`,
`W₂(π_η, π_{η/2}) ≤ (L / m) * √(d * η)`. -/
lemma ulaInvariant_halving_dist_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) :
    let δ := η / 2
    have hδ0 : 0 < δ := half_pos hη0
    have hδL : δ ≤ 1 / L := by dsimp [δ]; linarith
    dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL) ≤ (L / m) * Real.sqrt (d * η) := by
  intro δ hδ0 hδL
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  have hhalve := ula_halving_twoStep_dist_le hU hη0 hηL
  have hconv := ulaIterate_dist_le_invariant hU hδ0 hδL (ulaInvariant hU hη0 hηL) 2
  have htri : dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL) ≤
      dist (ulaInvariant hU hη0 hηL) (ulaIterate hU hδ0 hδL (ulaInvariant hU hη0 hηL) 2) +
        dist (ulaIterate hU hδ0 hδL (ulaInvariant hU hη0 hηL) 2) (ulaInvariant hU hδ0 hδL) :=
    dist_triangle _ _ _
  have hmδ : m * δ ≤ 1 / 2 := by
    have : m * η ≤ L * (1 / L) := mul_le_mul hU.hm_le_L hηL hη0.le hL0.le
    rw [mul_one_div_cancel hL0.ne'] at this
    dsimp [δ]; linarith
  have h1mδ : (1 - (1 - m * δ) ^ 2) ≥ (3 / 4) * (m * η) := by
    have hfac : 1 - (1 - m * δ) ^ 2 = m * δ * (2 - m * δ) := by ring
    have h2m : 3 / 2 ≤ 2 - m * δ := by linarith
    have hmδ_nn : 0 ≤ m * δ := mul_nonneg hm0.le hδ0.le
    calc 1 - (1 - m * δ) ^ 2 = m * δ * (2 - m * δ) := hfac
      _ ≥ m * δ * (3 / 2) := by gcongr
      _ = (3 / 4) * (m * η) := by dsimp [δ]; ring
  have hdiff_le : (3 / 4) * (m * η) * dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL) ≤
      Real.sqrt (3 / 8) * L * Real.sqrt (d * η) * η := by
    calc (3 / 4) * (m * η) * dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL)
        ≤ (1 - (1 - m * δ) ^ 2) * dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL) := by
          gcongr
      _ = dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL) -
            (1 - m * δ) ^ 2 * dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL) := by ring
      _ ≤ dist (ulaInvariant hU hη0 hηL) (ulaIterate hU hδ0 hδL (ulaInvariant hU hη0 hηL) 2) := by
          linarith
      _ ≤ Real.sqrt (3 / 8) * L * Real.sqrt (d * η) * η := hhalve
  have hmη_pos : 0 < (3 / 4) * (m * η) := by positivity
  have hconst : Real.sqrt (3 / 8) / (3 / 4) ≤ 1 := by
    rw [div_le_one (by norm_num)]
    have hsq : (3 / 8 : ℝ) ≤ (3 / 4) ^ 2 := by norm_num
    calc Real.sqrt (3 / 8) ≤ Real.sqrt ((3 / 4) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 / 4 := Real.sqrt_sq (by norm_num)
  have hdiv := (le_div_iff₀' hmη_pos).mpr hdiff_le
  calc dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hδ0 hδL)
      ≤ (Real.sqrt (3 / 8) * L * Real.sqrt (d * η) * η) / ((3 / 4) * (m * η)) := hdiv
    _ = (Real.sqrt (3 / 8) / (3 / 4)) * ((L / m) * Real.sqrt (d * η)) := by
        field_simp [hm0.ne', hη0.ne']
    _ ≤ 1 * ((L / m) * Real.sqrt (d * η)) := by gcongr
    _ = (L / m) * Real.sqrt (d * η) := one_mul _

private lemma sqrt_two_pow (M : ℕ) : Real.sqrt ((2 : ℝ) ^ M) = (Real.sqrt 2) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

/-- **Dyadic telescoping ULA invariant bound:** for all `N : ℕ`,
`W₂(π_η, π_{η / 2^N}) ≤ 4 * (L / m) * √(d * η)`. -/
lemma ulaInvariant_dyadic_dist_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) (N : ℕ) :
    let ηN := η / (2 : ℝ) ^ N
    have hηN0 : 0 < ηN := div_pos hη0 (by positivity)
    have hηNL : ηN ≤ 1 / L := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      calc η / (2 : ℝ) ^ N ≤ η / 1 := div_le_div_of_nonneg_left hη0.le zero_lt_one h1
        _ = η := div_one η
        _ ≤ 1 / L := hηL
    dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU hηN0 hηNL) ≤
      4 * (L / m) * Real.sqrt (d * η) := by
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  let ηk : ℕ → ℝ := fun k ↦ η / (2 : ℝ) ^ k
  have hηk0 (k : ℕ) : 0 < ηk k := div_pos hη0 (by positivity)
  have hηkL (k : ℕ) : ηk k ≤ 1 / L := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc η / (2 : ℝ) ^ k ≤ η / 1 := div_le_div_of_nonneg_left hη0.le zero_lt_one h1
      _ = η := div_one η
      _ ≤ 1 / L := hηL
  have hsum_step (M : ℕ) :
      dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU (hηk0 M) (hηkL M)) ≤
        (L / m) * Real.sqrt (d * η) * ∑ k ∈ Finset.range M, (1 / Real.sqrt 2) ^ k := by
    induction M with
    | zero =>
      simp [ηk]
    | succ M ih =>
      have hstep : dist (ulaInvariant hU (hηk0 M) (hηkL M))
          (ulaInvariant hU (hηk0 (M + 1)) (hηkL (M + 1))) ≤
          (L / m) * Real.sqrt (d * ηk M) := by
        have hM_eq : ηk (M + 1) = ηk M / 2 := by
          dsimp [ηk]; rw [pow_succ]; ring
        have hδ0 : 0 < ηk M / 2 := half_pos (hηk0 M)
        have hδL : ηk M / 2 ≤ 1 / L := by linarith [hηkL M]
        have hcongr := ulaInvariant_congr_step hU (hηk0 (M + 1)) (hηkL (M + 1)) hδ0 hδL hM_eq
        rw [hcongr]
        exact ulaInvariant_halving_dist_le hU (hηk0 M) (hηkL M)
      have hsqrt_k : Real.sqrt (d * ηk M) = Real.sqrt (d * η) * (1 / Real.sqrt 2) ^ M := by
        dsimp [ηk]
        rw [mul_div_assoc', Real.sqrt_div (by positivity), sqrt_two_pow,
          one_div_pow, mul_one_div]
      have htri := dist_triangle (ulaInvariant hU hη0 hηL)
        (ulaInvariant hU (hηk0 M) (hηkL M)) (ulaInvariant hU (hηk0 (M + 1)) (hηkL (M + 1)))
      rw [Finset.sum_range_succ, mul_add]
      calc dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU (hηk0 (M + 1)) (hηkL (M + 1)))
          ≤ dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU (hηk0 M) (hηkL M)) +
              dist (ulaInvariant hU (hηk0 M) (hηkL M))
                (ulaInvariant hU (hηk0 (M + 1)) (hηkL (M + 1))) := htri
        _ ≤ (L / m) * Real.sqrt (d * η) * ∑ k ∈ Finset.range M, (1 / Real.sqrt 2) ^ k +
              (L / m) * (Real.sqrt (d * η) * (1 / Real.sqrt 2) ^ M) := by
            gcongr; rwa [← hsqrt_k]
        _ = (L / m) * Real.sqrt (d * η) * ∑ k ∈ Finset.range M, (1 / Real.sqrt 2) ^ k +
              (L / m) * Real.sqrt (d * η) * (1 / Real.sqrt 2) ^ M := by ring
  have hgeom : ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ k ≤ 4 := by
    let r : ℝ := 1 / Real.sqrt 2
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < 1 := by
      dsimp [r]
      rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h1mr : 1 / 4 ≤ 1 - r := by
      have h2s : 2 * Real.sqrt 2 ≤ 3 := by
        have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
      have h4r : 4 * r = 2 * Real.sqrt 2 := by
        dsimp [r]
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hmul_le : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) ≤ 1 := by
      rw [geom_sum_mul_neg r N]
      linarith [pow_nonneg hr_nn N]
    calc ∑ k ∈ Finset.range N, r ^ k
        ≤ 1 / (1 - r) := (le_div_iff₀ (sub_pos.mpr hr_lt)).mpr hmul_le
      _ ≤ 1 / (1 / 4) := one_div_le_one_div_of_le (by norm_num) h1mr
      _ = 4 := by norm_num
  have hN_spec := hsum_step N
  have hcoeff : 0 ≤ (L / m) * Real.sqrt (d * η) := by positivity
  calc dist (ulaInvariant hU hη0 hηL) (ulaInvariant hU (hηk0 N) (hηkL N))
      ≤ (L / m) * Real.sqrt (d * η) * ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ k := hN_spec
    _ ≤ (L / m) * Real.sqrt (d * η) * 4 := by gcongr
    _ = 4 * (L / m) * Real.sqrt (d * η) := by ring

end ScoreAndHalving

section GeneralBiasAndConvergence

/-- **ULA bias bound under `C^{2,1}` Hessian Lipschitzness:**
`W₂(π_η, gibbsMeasure U hU) ≤ 4 * (L / m) * √(d * η)`. -/
lemma ulaInvariant_bias_hessianLip_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessU : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {m L M_H : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (hH : IsHessianLipschitz gradU hessU M_H)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) :
    dist (ulaInvariant hU hη0 hηL) (gibbsMeasure U hU) ≤
      4 * (L / m) * Real.sqrt (d * η) := by
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  obtain ⟨C, hC0, hC⟩ := ula_gibbsMeasure_oneStep_dist_le hU hH
  have hstep_bias (δ : ℝ) (hδ0 : 0 < δ) (hδL : δ ≤ 1 / L) :
      dist (ulaInvariant hU hδ0 hδL) (gibbsMeasure U hU) ≤
        (C / m) * Real.sqrt (Real.sqrt δ) := by
    have hinv_step : ulaIterate hU hδ0 hδL (ulaInvariant hU hδ0 hδL) 1 =
        ulaInvariant hU hδ0 hδL := ulaInvariant_iterate_eq hU hδ0 hδL 1
    have hcon := ulaPush_dist_le hU hδ0 hδL (ulaInvariant hU hδ0 hδL) (gibbsMeasure U hU)
    rw [hinv_step] at hcon
    have h1 : dist (ulaIterate hU hδ0 hδL (gibbsMeasure U hU) 1) (gibbsMeasure U hU) ≤
        C * δ * Real.sqrt (Real.sqrt δ) := hC hδ0 hδL
    have htri := dist_triangle (ulaInvariant hU hδ0 hδL)
      (ulaIterate hU hδ0 hδL (gibbsMeasure U hU) 1) (gibbsMeasure U hU)
    have hmδ_le : m * δ * dist (ulaInvariant hU hδ0 hδL) (gibbsMeasure U hU) ≤
        C * δ * Real.sqrt (Real.sqrt δ) := by linarith
    have hmδ_pos : 0 < m * δ := mul_pos hm0 hδ0
    calc dist (ulaInvariant hU hδ0 hδL) (gibbsMeasure U hU)
        ≤ (C * δ * Real.sqrt (Real.sqrt δ)) / (m * δ) := (le_div_iff₀' hmδ_pos).mpr hmδ_le
      _ = (C / m) * Real.sqrt (Real.sqrt δ) := by field_simp [hm0.ne', hδ0.ne']
  have hbound_N (N : ℕ) :
      dist (ulaInvariant hU hη0 hηL) (gibbsMeasure U hU) ≤
        4 * (L / m) * Real.sqrt (d * η) + (C / m) * Real.sqrt (Real.sqrt (η / (2 : ℝ) ^ N)) := by
    let ηN := η / (2 : ℝ) ^ N
    have hηN0 : 0 < ηN := div_pos hη0 (by positivity)
    have hηNL : ηN ≤ 1 / L := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      calc η / (2 : ℝ) ^ N ≤ η / 1 := div_le_div_of_nonneg_left hη0.le zero_lt_one h1
        _ = η := div_one η
        _ ≤ 1 / L := hηL
    have hdy := ulaInvariant_dyadic_dist_le hU hη0 hηL N
    have hbi := hstep_bias ηN hηN0 hηNL
    linarith [dist_triangle (ulaInvariant hU hη0 hηL)
      (ulaInvariant hU hηN0 hηNL) (gibbsMeasure U hU)]
  have hlim : Tendsto
      (fun N : ℕ ↦ 4 * (L / m) * Real.sqrt (d * η) +
        (C / m) * Real.sqrt (Real.sqrt (η / (2 : ℝ) ^ N)))
      atTop (𝓝 (4 * (L / m) * Real.sqrt (d * η))) := by
    have hhalf : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hηN_lim : Tendsto (fun N : ℕ ↦ η / (2 : ℝ) ^ N) atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦ η / (2 : ℝ) ^ N) = fun N ↦ η * (1 / 2 : ℝ) ^ N := by
        ext N; rw [div_eq_mul_inv, one_div, inv_pow]
      rw [heq]
      simpa using tendsto_const_nhds.mul hhalf
    have hsqrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hηN_lim)
    simp only [Function.comp_def, Real.sqrt_zero] at hsqrt_lim
    have htail : Tendsto (fun N : ℕ ↦ (C / m) * Real.sqrt (Real.sqrt (η / (2 : ℝ) ^ N)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C / m)).mul hsqrt_lim
    simpa using tendsto_const_nhds.add htail
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hbound_N)

/-- **Sensitivity of ULA invariant laws under Gaussian smoothing:** for any `ε ≥ 0`,
`W₂(π_h, π_{h, ε}) ≤ (L / m) * √(ε * d)`. -/
lemma ulaInvariant_smooth_diff_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {h : ℝ} (hh0 : 0 < h) (hhL : h ≤ 1 / L) {ε : ℝ} (hε : 0 ≤ ε) :
    let hUε := smoothU_stronglyConvexSmooth hU ε
    dist (ulaInvariant hU hh0 hhL) (ulaInvariant hUε hh0 hhL) ≤ (L / m) * Real.sqrt (ε * d) := by
  intro hUε
  have hm0 := hU.hm_pos
  let piEta := ulaInvariant hU hh0 hhL
  let piEps := ulaInvariant hUε hh0 hhL
  let ν := ulaIterate hU hh0 hhL piEps 1
  have hcon : dist piEta ν ≤ (1 - m * h) * dist piEta piEps := by
    have h1 := ulaPush_dist_le hU hh0 hhL piEta piEps
    rwa [ulaInvariant_iterate_eq hU hh0 hhL 1] at h1
  have hstep_eps : dist ν piEps ≤ h * (L * Real.sqrt (ε * d)) := by
    let pi₀ := (piEps.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))).prod
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d)))
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun p ↦ (langevinStep h gradU p.1 p.2,
        langevinStep h (smoothGradU gradU ε) p.1 p.2)
    have hc1 := continuous_grad_of_sc' hU
    have hc2 := continuous_grad_of_sc' hUε
    have hφ_cont : Continuous φ := by
      unfold φ langevinStep gradientStep
      fun_prop
    have hφ_meas : Measurable φ := hφ_cont.measurable
    let coup := pi₀.map φ
    have hfst : Measure.map Prod.fst coup = (ν.toProbabilityMeasure : Measure _) := by
      have hcomp : Prod.fst ∘ φ =
          fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep h gradU p.1 p.2 := rfl
      rw [Measure.map_map measurable_fst hφ_meas, hcomp]
      exact ulaKernel_prod_map hU h piEps.toProbabilityMeasure
    have hsnd : Measure.map Prod.snd coup = (piEps.toProbabilityMeasure : Measure _) := by
      have hcomp : Prod.snd ∘ φ =
          fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep h (smoothGradU gradU ε) p.1 p.2 := rfl
      rw [Measure.map_map measurable_snd hφ_meas, hcomp,
        ulaKernel_prod_map hUε h piEps.toProbabilityMeasure]
      let _ := isMarkovKernel_ulaKernel hUε h
      exact ulaInvariant_invariant hUε hh0 hhL
    have hcp : IsCoupling coup (ν.toProbabilityMeasure : Measure _)
        (piEps.toProbabilityMeasure : Measure _) := ⟨hfst, hsnd⟩
    have hpt (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        edist (φ p).1 (φ p).2 ^ (2 : ℝ) ≤
          ENNReal.ofReal ((h * (L * Real.sqrt (ε * d))) ^ 2) := by
      have hvec : (φ p).1 - (φ p).2 = h • (smoothGradU gradU ε p.1 - gradU p.1) := by
        dsimp [φ, langevinStep, gradientStep]
        rw [smul_sub]
        abel
      have hnorm : ‖(φ p).1 - (φ p).2‖ ≤ h * (L * Real.sqrt (ε * d)) := by
        rw [hvec, norm_smul, Real.norm_of_nonneg hh0.le]
        exact mul_le_mul_of_nonneg_left (smoothGradU_sub_le hU hε p.1) hh0.le
      simp only [edist_dist, dist_eq_norm, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    have hcost_le : wassersteinPCost 2
        (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        (piEps.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal ((h * (L * Real.sqrt (ε * d))) ^ 2) := by
      calc wassersteinPCost 2 _ _
          ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂coup := wassersteinPCost_le_lintegral hcp
        _ = ∫⁻ p, edist (φ p).1 (φ p).2 ^ (2 : ℝ) ∂pi₀ :=
            MeasureTheory.lintegral_map (by fun_prop) hφ_meas
        _ ≤ ∫⁻ _p, ENNReal.ofReal ((h * (L * Real.sqrt (ε * d))) ^ 2) ∂pi₀ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal ((h * (L * Real.sqrt (ε * d))) ^ 2) := by
            have _ : IsProbabilityMeasure pi₀ := Measure.prod.instIsProbabilityMeasure _ _
            simp [MeasureTheory.lintegral_const, measure_univ]
    have hdist_sq : dist ν piEps ^ 2 ≤ (h * (L * Real.sqrt (ε * d))) ^ 2 := by
      rw [show dist ν piEps ^ 2 = dist ν piEps ^ (2 : ℝ) from (Real.rpow_two _).symm,
        WassersteinPProbability.dist_rpow_eq_cost]
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost_le
      rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
    have hrhs_nn : 0 ≤ h * (L * Real.sqrt (ε * d)) :=
      mul_nonneg hh0.le (mul_nonneg hU.hL_pos.le (Real.sqrt_nonneg _))
    exact (sq_le_sq₀ dist_nonneg hrhs_nn).mp hdist_sq
  have htri := dist_triangle piEta ν piEps
  have hm_h : m * h * dist piEta piEps ≤ h * (L * Real.sqrt (ε * d)) := by linarith
  calc dist piEta piEps ≤ (h * (L * Real.sqrt (ε * d))) / (m * h) :=
        (le_div_iff₀' (mul_pos hm0 hh0)).mpr hm_h
    _ = (L / m) * Real.sqrt (ε * d) := by field_simp [hm0.ne', hh0.ne']

/-- **Nonasymptotic ULA invariant-measure `W₂` bias bound for general `C¹` Gibbs targets
(23.20).** For any `C¹` `m`-strongly convex `L`-smooth potential `U` on `ℝ^d` and step size
`0 < h ≤ 1 / L`, the invariant measure `π_h` of ULA satisfies
`W₂(π_h, gibbsMeasure U hU) ≤ 4 * (L / m) * √(d * h)` [durmusmoulines2019].

Adaptation: differs from Theorem 5 of Durmus–Moulines (2019) by establishing an explicit
`4 (L / m) √(d h)` constant via dyadic step-halving and Gaussian smoothing without assuming
Hessian Lipschitz regularity. -/
@[main_result, cite durmusmoulines2019 "Theorem 5" (relation := adapted)]
theorem gibbsMeasure_ula_bias_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {h : ℝ} (hh0 : 0 < h) (hhL : h ≤ 1 / L) :
    dist (ulaInvariant hU hh0 hhL) (gibbsMeasure U hU) ≤ 4 * (L / m) * Real.sqrt (d * h) := by
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  let M₂ : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2
    ∂((gibbsMeasure U hU).toProbabilityMeasure : Measure _)
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hbound (ε : ℝ) (hε : 0 < ε) :
      dist (ulaInvariant hU hh0 hhL) (gibbsMeasure U hU) ≤
        (L / m) * Real.sqrt (ε * d) + 4 * (L / m) * Real.sqrt (d * h) +
          Real.sqrt (4 * (Real.exp (L * ε * d) - 1) * M₂) := by
    let hUε := smoothU_stronglyConvexSmooth hU ε
    have hH := smoothU_hessianLipschitz hU hε
    have h1 := ulaInvariant_smooth_diff_le hU hh0 hhL hε.le
    have h2 := ulaInvariant_bias_hessianLip_le hUε hH hh0 hhL
    have h3_sq := gibbsMeasure_dist_sq_le hUε hU (show 0 ≤ (L / 2) * ε * d by positivity)
      (smoothU_sub_le hU hε.le)
    have h3 : dist (gibbsMeasure (smoothU U ε) hUε) (gibbsMeasure U hU) ≤
        Real.sqrt (4 * (Real.exp (L * ε * d) - 1) * M₂) := by
      have harg_eq : 2 * ((L / 2) * ε * d) = L * ε * d := by ring
      rw [harg_eq] at h3_sq
      have hrhs_nn : 0 ≤ 4 * (Real.exp (L * ε * d) - 1) * M₂ := by
        have hexp : 1 ≤ Real.exp (L * ε * d) := Real.one_le_exp (by positivity)
        exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hexp)) hM₂_nn
      calc dist (gibbsMeasure (smoothU U ε) hUε) (gibbsMeasure U hU)
          = Real.sqrt (dist (gibbsMeasure (smoothU U ε) hUε) (gibbsMeasure U hU) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (4 * (Real.exp (L * ε * d) - 1) * M₂) := Real.sqrt_le_sqrt h3_sq
    have htri1 := dist_triangle (ulaInvariant hU hh0 hhL) (ulaInvariant hUε hh0 hhL)
      (gibbsMeasure U hU)
    have htri2 := dist_triangle (ulaInvariant hUε hh0 hhL) (gibbsMeasure (smoothU U ε) hUε)
      (gibbsMeasure U hU)
    linarith
  have hlim : Tendsto
      (fun ε : ℝ ↦ (L / m) * Real.sqrt (ε * d) + 4 * (L / m) * Real.sqrt (d * h) +
        Real.sqrt (4 * (Real.exp (L * ε * d) - 1) * M₂))
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * (L / m) * Real.sqrt (d * h))) := by
    have hcont : Continuous
        (fun ε : ℝ ↦ (L / m) * Real.sqrt (ε * d) + 4 * (L / m) * Real.sqrt (d * h) +
          Real.sqrt (4 * (Real.exp (L * ε * d) - 1) * M₂)) := by fun_prop
    have hval : (L / m) * Real.sqrt ((0 : ℝ) * d) + 4 * (L / m) * Real.sqrt (d * h) +
        Real.sqrt (4 * (Real.exp (L * 0 * d) - 1) * M₂) =
        4 * (L / m) * Real.sqrt (d * h) := by
      simp
    simpa [hval] using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε hε)

/-- **Durmus–Moulines / Dalalyan nonasymptotic ULA `W₂` convergence for general `C¹` Gibbs
measures (23.20).** For any `C¹` `m`-strongly convex `L`-smooth potential `U` on `ℝ^d`, any
step size `0 < h ≤ 1 / L`, any initial law `μ₀ ∈ P₂(ℝ^d)`, and every iteration `k : ℕ`:
`W₂(ulaIterate hU hh0 hhL μ₀ k, gibbsMeasure U hU) ≤
  (1 - m * h)^k * W₂(μ₀, gibbsMeasure U hU) + 8 * (L / m) * √(d * h)` [durmusmoulines2019].

Adaptation: differs from Corollary 1 of Durmus–Moulines (2019) by pairing the synchronous
`W₂` contraction rate `(1 - m * h)^k` with the `4 (L / m) √(d h)` smoothed dyadic bias
bound for arbitrary `C¹` strongly convex smooth potentials. -/
@[main_result, cite durmusmoulines2019 "Corollary 1" (relation := adapted)]
theorem nonasymptotic_ula_gibbs_wassersteinTwo_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {h : ℝ} (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    dist (ulaIterate hU hh0 hhL μ₀ k) (gibbsMeasure U hU) ≤
      (1 - m * h) ^ k * dist μ₀ (gibbsMeasure U hU) +
        8 * (L / m) * Real.sqrt (d * h) := by
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  have h1mh_nn : 0 ≤ 1 - m * h := by
    have : m * h ≤ L * (1 / L) := mul_le_mul hU.hm_le_L hhL hh0.le hL0.le
    rw [mul_one_div_cancel hL0.ne'] at this
    linarith
  have h1mh_le : 1 - m * h ≤ 1 := by linarith [mul_pos hm0 hh0]
  have hpow_le : (1 - m * h) ^ k ≤ 1 := pow_le_one₀ h1mh_nn h1mh_le
  have hconv := ulaIterate_dist_le_invariant hU hh0 hhL μ₀ k
  have hbias := gibbsMeasure_ula_bias_le hU hh0 hhL
  have htri1 := dist_triangle (ulaIterate hU hh0 hhL μ₀ k)
    (ulaInvariant hU hh0 hhL) (gibbsMeasure U hU)
  have htri2 := dist_triangle μ₀ (gibbsMeasure U hU) (ulaInvariant hU hh0 hhL)
  rw [dist_comm (gibbsMeasure U hU) (ulaInvariant hU hh0 hhL)] at htri2
  have hpow_nn : 0 ≤ (1 - m * h) ^ k := pow_nonneg h1mh_nn k
  calc dist (ulaIterate hU hh0 hhL μ₀ k) (gibbsMeasure U hU)
      ≤ dist (ulaIterate hU hh0 hhL μ₀ k) (ulaInvariant hU hh0 hhL) +
          dist (ulaInvariant hU hh0 hhL) (gibbsMeasure U hU) := htri1
    _ ≤ (1 - m * h) ^ k * dist μ₀ (ulaInvariant hU hh0 hhL) +
          4 * (L / m) * Real.sqrt (d * h) := add_le_add hconv hbias
    _ ≤ (1 - m * h) ^ k * (dist μ₀ (gibbsMeasure U hU) +
            dist (ulaInvariant hU hh0 hhL) (gibbsMeasure U hU)) +
          4 * (L / m) * Real.sqrt (d * h) := by gcongr
    _ ≤ (1 - m * h) ^ k * (dist μ₀ (gibbsMeasure U hU) +
            4 * (L / m) * Real.sqrt (d * h)) +
          4 * (L / m) * Real.sqrt (d * h) := by gcongr
    _ = (1 - m * h) ^ k * dist μ₀ (gibbsMeasure U hU) +
          (1 - m * h) ^ k * (4 * (L / m) * Real.sqrt (d * h)) +
          4 * (L / m) * Real.sqrt (d * h) := by ring
    _ ≤ (1 - m * h) ^ k * dist μ₀ (gibbsMeasure U hU) +
          1 * (4 * (L / m) * Real.sqrt (d * h)) +
          4 * (L / m) * Real.sqrt (d * h) := by gcongr
    _ = (1 - m * h) ^ k * dist μ₀ (gibbsMeasure U hU) + 8 * (L / m) * Real.sqrt (d * h) := by ring

end GeneralBiasAndConvergence

end OptimizationDynamics.Transport
