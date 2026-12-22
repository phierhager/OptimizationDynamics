/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.AdmissibleControl
public import OptimizationDynamics.Probability.WienerMoments
import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessModification
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonRiemann
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
import OptimizationDynamics.Foundations.Probability.Ito.SDE.VolterraPicard
import OptimizationDynamics.Foundations.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.WienerEulerIntegrals

/-! # Controlled Wiener SDEs, strong vs. weak formulations, and Markovian feedback

This module formalizes controlled stochastic differential equations (`16.04`), strong and
weak stochastic control formulations (`16.05`), and Markovian feedback controls (`16.08`):

* **Random-coefficient / controlled Picard–Volterra engine:** generalizes the library's
  arbitrary-horizon Picard solver to predictable random coefficients `b, σ : ℝ≥0 → Ω → ℝ → ℝ`
  uniformly Lipschitz in the state with `b · · 0, σ · · 0 ∈ PredictableL2` on any filtered
  continuous Brownian space `(Ω, μ, B)`.
* `16.04` **Controlled SDEs:** for any predictable square-integrable admissible control `u`,
  `dX_t = b(X_t, u_t) dt + σ(X_t, u_t) dW_t`, `X₀ = x₀` has a pathwise unique continuous
  predictable strong solution on `[0, T]`. For linear-in-`(X, u)` dynamics, the
  control-to-state and control-to-terminal-state maps are proved affine and continuous in
  `PredictableL2` via iterated Volterra contraction bounds.
* `16.05` **Strong and weak control formulations:** defines both the fixed-Wiener strong
  formulation and the arbitrary-probability-space weak formulation, and proves that every
  strong admissible control embeds into the weak formulation with identical cost
  (`weakValue_le_strongValue`).
* `16.08` **Markovian feedback controls:** every closed-loop Lipschitz Markovian feedback
  `π : ℝ → ℝ` generates a pathwise unique state trajectory `X^π` and induces an open-loop
  predictable admissible control `u^π(t, ω) = π(X^π_t(ω))` solving the controlled SDE with
  identical trajectory and cost.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open MathFin.ItoIntegralL2 (natFiltration timeMeasure)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.FilteredIto.CommonContinuous (itoContinuousMod itoContinuousMod_continuousOn
    itoContinuousMod_isStronglyPredictable itoContinuousMod_modification)
open MathFin.SDEExistence (bandEnergy bandEnergy_nonneg bandEnergy_le_norm_sq
    norm_sq_eq_bandEnergy bandEnergy_add_le integrable_bandEnergy
    bandEnergy_driftProcessAssembled_le bandEnergy_itoProcessAssembled)
open MathFin.FilteredIto (driftContinuousMod_continuousOn driftContinuousMod_ae_eq_integral)
open MathFin.FilteredIto.CommonRiemann (ae_trim_of_forall_ae)

/-! ### Random-coefficient predictable SDE solver on arbitrary Brownian spaces -/

section RandomPicard

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem randLipComp_memLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (f : ℝ≥0 → Ω → ℝ → ℝ) {L : ℝ≥0}
    (hf_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ f z.1 z.2 x))
    (hf_lip : ∀ t ω, LipschitzWith L (f t ω))
    (hf0 : MemLp (fun z : ℝ≥0 × Ω ↦ f z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (X : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    MemLp (fun z : ℝ≥0 × Ω ↦ f z.1 z.2 (X z)) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
  let mpred := (natFiltration (mΩ := mΩ) hBmeas).predictable
  let ν := trimMeasureT (μ := μ) T (natFiltration hBmeas)
  have hX_ae := Lp.aestronglyMeasurable X
  have hf_ae := fun x : ℝ ↦ (hf_meas x).aestronglyMeasurable (μ := ν)
  have hc_ae : ∀ᵐ z ∂ν, ContinuousAt (fun x ↦ f z.1 z.2 x) (X z) :=
    ae_of_all ν fun z ↦ (hf_lip z.1 z.2).continuous.continuousAt
  have hcomp_ae :=
    MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt hX_ae hf_ae hc_ae
  have hdom : MemLp (fun z : ℝ≥0 × Ω ↦ ‖f z.1 z.2 0‖ + (L : ℝ) * ‖X z‖) 2 ν :=
    hf0.norm.add ((Lp.memLp X).norm.const_mul (L : ℝ))
  refine hdom.mono hcomp_ae (ae_of_all ν fun z ↦ ?_)
  have hdist : |f z.1 z.2 (X z) - f z.1 z.2 0| ≤ (L : ℝ) * |X z - 0| := by
    simpa only [Real.dist_eq] using (hf_lip z.1 z.2).dist_le_mul (X z) 0
  have htri : |f z.1 z.2 (X z)| ≤ |f z.1 z.2 0| + (L : ℝ) * |X z| := by
    have := abs_sub_abs_le_abs_sub (f z.1 z.2 (X z)) (f z.1 z.2 0)
    simp only [sub_zero] at hdist
    linarith
  calc
    ‖f z.1 z.2 (X z)‖ = |f z.1 z.2 (X z)| := Real.norm_eq_abs _
    _ ≤ |f z.1 z.2 0| + (L : ℝ) * |X z| := htri
    _ = ‖f z.1 z.2 0‖ + (L : ℝ) * ‖X z‖ := by simp only [Real.norm_eq_abs]
    _ ≤ |‖f z.1 z.2 0‖ + (L : ℝ) * ‖X z‖| := le_abs_self _
    _ = ‖‖f z.1 z.2 0‖ + (L : ℝ) * ‖X z‖‖ := (Real.norm_eq_abs _).symm

/-- Random predictable coefficient composition `z ↦ f z.1 z.2 (X z)` in `PredictableL2`. -/
noncomputable def randLipComp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (f : ℝ≥0 → Ω → ℝ → ℝ) {L : ℝ≥0}
    (hf_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ f z.1 z.2 x))
    (hf_lip : ∀ t ω, LipschitzWith L (f t ω))
    (hf0 : MemLp (fun z : ℝ≥0 × Ω ↦ f z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (X : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  (randLipComp_memLp T hBmeas f hf_meas hf_lip hf0 X).toLp _

omit [IsProbabilityMeasure μ] in
theorem randLipComp_coeFn (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (f : ℝ≥0 → Ω → ℝ → ℝ) {L : ℝ≥0}
    (hf_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ f z.1 z.2 x))
    (hf_lip : ∀ t ω, LipschitzWith L (f t ω))
    (hf0 : MemLp (fun z : ℝ≥0 × Ω ↦ f z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (X : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ⇑(randLipComp T hBmeas f hf_meas hf_lip hf0 X)
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z ↦ f z.1 z.2 (X z) := by
  rw [randLipComp]
  exact (randLipComp_memLp T hBmeas f hf_meas hf_lip hf0 X).coeFn_toLp

omit [IsProbabilityMeasure μ] in
theorem bandEnergy_randLipComp_sub_le (T s : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (f : ℝ≥0 → Ω → ℝ → ℝ) {L : ℝ≥0}
    (hf_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ f z.1 z.2 x))
    (hf_lip : ∀ t ω, LipschitzWith L (f t ω))
    (hf0 : MemLp (fun z : ℝ≥0 × Ω ↦ f z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (X Y : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    bandEnergy T s hBmeas
        (randLipComp T hBmeas f hf_meas hf_lip hf0 X -
          randLipComp T hBmeas f hf_meas hf_lip hf0 Y) ≤
      (L : ℝ) ^ 2 * bandEnergy T s hBmeas (X - Y) := by
  have hint := (Lp.memLp (X - Y)).integrable_sq.integrableOn
    (s := Set.Ioc 0 s ×ˢ (Set.univ : Set Ω))
  unfold bandEnergy
  rw [← integral_const_mul]
  refine integral_mono_ae (Lp.memLp _).integrable_sq.integrableOn (hint.const_mul _) ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [Lp.coeFn_sub
      (randLipComp T hBmeas f hf_meas hf_lip hf0 X)
      (randLipComp T hBmeas f hf_meas hf_lip hf0 Y),
    randLipComp_coeFn T hBmeas f hf_meas hf_lip hf0 X,
    randLipComp_coeFn T hBmeas f hf_meas hf_lip hf0 Y,
    Lp.coeFn_sub X Y] with z hsub hX hY hXY
  simp only [hsub, Pi.sub_apply, hX, hY, hXY]
  have hd : |f z.1 z.2 (X z) - f z.1 z.2 (Y z)| ≤ (L : ℝ) * |X z - Y z| := by
    simpa only [Real.dist_eq] using (hf_lip z.1 z.2).dist_le_mul (X z) (Y z)
  calc
    (f z.1 z.2 (X z) - f z.1 z.2 (Y z)) ^ 2 = |f z.1 z.2 (X z) - f z.1 z.2 (Y z)| ^ 2 :=
      (sq_abs _).symm
    _ ≤ ((L : ℝ) * |X z - Y z|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = (L : ℝ) ^ 2 * (X z - Y z) ^ 2 := by rw [mul_pow, sq_abs]

/-- Picard iterate map for random predictable Lipschitz coefficients `b, σ`. -/
noncomputable def randPicardMap (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) {Lb Lσ : ℝ≥0}
    (hb_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ b z.1 z.2 x))
    (hσ_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ σ z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hσ_lip : ∀ t ω, LipschitzWith Lσ (σ t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × Ω ↦ b z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hσ0 : MemLp (fun z : ℝ≥0 × Ω ↦ σ z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (η_E X : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  η_E + driftProcessAssembled T hBmeas (randLipComp T hBmeas b hb_meas hb_lip hb0 X) +
    itoProcessAssembled hB T hBmeas hBcont (randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 X)

theorem bandEnergy_randPicardMap_sub_le (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) {Lb Lσ : ℝ≥0}
    (hb_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ b z.1 z.2 x))
    (hσ_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ σ z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hσ_lip : ∀ t ω, LipschitzWith Lσ (σ t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × Ω ↦ b z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hσ0 : MemLp (fun z : ℝ≥0 × Ω ↦ σ z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (η_E X Y : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    {s : ℝ≥0} (hsT : s ≤ T) :
    bandEnergy T s hBmeas
        (randPicardMap hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 η_E X -
          randPicardMap hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 η_E Y) ≤
      MathFin.SDEExistence.picardRate T Lb Lσ *
        ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas (X - Y) ∂timeMeasure := by
  have hsub :
      randPicardMap hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 η_E X -
        randPicardMap hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 η_E Y =
      driftProcessAssembled (μ := μ) T hBmeas
        (randLipComp T hBmeas b hb_meas hb_lip hb0 X -
          randLipComp T hBmeas b hb_meas hb_lip hb0 Y) +
      itoProcessAssembled hB T hBmeas hBcont
        (randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 X -
          randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Y) := by
    rw [randPicardMap, randPicardMap, map_sub (driftProcessAssembled (μ := μ) T hBmeas),
      itoProcessAssembled_sub hB T hBmeas hBcont]
    abel
  have hI0 : 0 ≤ ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas (X - Y) ∂timeMeasure :=
    integral_nonneg fun u ↦ bandEnergy_nonneg T u hBmeas _
  have hlip : ∀ {f : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ≥0}
      (hf_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
        (fun z ↦ f z.1 z.2 x))
      (hf_lip : ∀ t ω, LipschitzWith L (f t ω))
      (hf0 : MemLp (fun z : ℝ≥0 × Ω ↦ f z.1 z.2 0) 2
        (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      ∫ u in Set.Ioc (0 : ℝ≥0) s,
          bandEnergy T u hBmeas
            (randLipComp T hBmeas f hf_meas hf_lip hf0 X -
              randLipComp T hBmeas f hf_meas hf_lip hf0 Y) ∂timeMeasure ≤
        (L : ℝ) ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas (X - Y) ∂timeMeasure := by
    intro f L hf_meas hf_lip hf0
    rw [← integral_const_mul]
    exact integral_mono (integrable_bandEnergy T hBmeas _ s)
      ((integrable_bandEnergy T hBmeas _ s).const_mul _)
      fun u ↦ bandEnergy_randLipComp_sub_le T u hBmeas f hf_meas hf_lip hf0 X Y
  have hito : bandEnergy T s hBmeas (itoProcessAssembled hB T hBmeas hBcont
      (randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 X -
        randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Y)) ≤
      (Lσ : ℝ) ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas (X - Y) ∂timeMeasure := by
    rw [bandEnergy_itoProcessAssembled hB T hBmeas hBcont _ hsT]
    exact hlip hσ_meas hσ_lip hσ0
  have hdrift : bandEnergy T s hBmeas (driftProcessAssembled T hBmeas
      (randLipComp T hBmeas b hb_meas hb_lip hb0 X -
        randLipComp T hBmeas b hb_meas hb_lip hb0 Y)) ≤
      (T : ℝ) * ((Lb : ℝ) ^ 2 *
        ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas (X - Y) ∂timeMeasure) := by
    refine (bandEnergy_driftProcessAssembled_le hB T hBmeas hBcont hsT _).trans ?_
    rw [bandEnergy_itoProcessAssembled hB T hBmeas hBcont _ hsT]
    exact (mul_le_mul_of_nonneg_left (hlip hb_meas hb_lip hb0) s.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT) (mul_nonneg (sq_nonneg _) hI0))
  rw [hsub]
  refine (bandEnergy_add_le T s hBmeas _ _).trans ?_
  unfold MathFin.SDEExistence.picardRate
  nlinarith [hito, hdrift]

/-- Strong solution of a random-coefficient SDE `dX_t = b(t, ω, X_t) dt + σ(t, ω, X_t) dB_t`
on `[0, T]` with initial value `x₀`. -/
structure IsRandomSDESolution (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) : Prop where
  /-- `X` is predictable. -/
  predictable : IsStronglyPredictable (natFiltration hBmeas) X
  /-- `X` is square-integrable on `(0, T] × Ω`. -/
  memLp : MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))
  /-- `H` represents `σ(t, ω, X_t(ω))` on `trimMeasureT`. -/
  diffusion : ⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z ↦ σ z.1 z.2 (X z.1 z.2)
  /-- The stochastic integral equation holds simultaneously for all `t ≤ T` almost surely. -/
  equation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    X t ω = x₀ + (∫ s in Set.Ioc 0 t, b s ω (X s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas H t ω

private theorem randPicardMap_coeFn_ae (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) {Lb Lσ : ℝ≥0}
    (hb_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ b z.1 z.2 x))
    (hσ_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ σ z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hσ_lip : ∀ t ω, LipschitzWith Lσ (σ t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × Ω ↦ b z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hσ0 : MemLp (fun z : ℝ≥0 × Ω ↦ σ z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (η_E Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ⇑(randPicardMap hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 η_E Z)
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      fun z ↦ ⇑η_E z +
        Function.uncurry (driftContinuousMod T hBmeas
          (randLipComp T hBmeas b hb_meas hb_lip hb0 Z)) z +
        Function.uncurry (itoContinuousMod T hBmeas
          (randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Z)) z := by
  have hdrift := driftProcessAssembled_coeFn (μ := μ) T hBmeas
    (randLipComp T hBmeas b hb_meas hb_lip hb0 Z)
  have hito : ⇑(itoProcessAssembled hB T hBmeas hBcont
      (randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Z))
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
        Function.uncurry (itoContinuousMod T hBmeas
          (randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Z)) :=
    (memLp_itoContinuousMod hB T hBmeas hBcont _).coeFn_toLp
  filter_upwards [Lp.coeFn_add
      (η_E + driftProcessAssembled (μ := μ) T hBmeas
        (randLipComp T hBmeas b hb_meas hb_lip hb0 Z))
      (itoProcessAssembled hB T hBmeas hBcont
        (randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Z)),
    Lp.coeFn_add η_E (driftProcessAssembled (μ := μ) T hBmeas
      (randLipComp T hBmeas b hb_meas hb_lip hb0 Z)),
    hdrift, hito] with z h1 h2 hd hi
  simp only [randPicardMap, h1, h2, hd, hi, Pi.add_apply]

theorem IsRandomSDESolution.picardMap_eq
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) {Lb Lσ : ℝ≥0}
    (hb_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ b z.1 z.2 x))
    (hσ_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ σ z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hσ_lip : ∀ t ω, LipschitzWith Lσ (σ t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × Ω ↦ b z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hσ0 : MemLp (fun z : ℝ≥0 × Ω ↦ σ z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (h : IsRandomSDESolution T hBmeas b σ x₀ X H) :
    randPicardMap hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0
        (Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀) (h.memLp.toLp _)
      = h.memLp.toLp _ := by
  let Z := h.memLp.toLp (Function.uncurry X)
  have hZ : ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X :=
    h.memLp.coeFn_toLp
  have hG : ⇑(randLipComp T hBmeas b hb_meas hb_lip hb0 Z)
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
        Function.uncurry fun s ω ↦ b s ω (X s ω) := by
    filter_upwards [randLipComp_coeFn T hBmeas b hb_meas hb_lip hb0 Z, hZ] with z hg hz
    exact hg.trans (congrArg (b z.1 z.2) hz)
  have hHeq : randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Z = H := by
    refine Lp.ext ?_
    filter_upwards [randLipComp_coeFn T hBmeas σ hσ_meas hσ_lip hσ0 Z, hZ, h.diffusion]
      with z hg hz hd
    exact hg.trans ((congrArg (σ z.1 z.2) hz).trans hd.symm)
  have hmain := randPicardMap_coeFn_ae hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip
    hb0 hσ0 (Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀) Z
  rw [hHeq] at hmain
  have hRs : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z : ℝ≥0 × Ω ↦ x₀ + Function.uncurry (driftContinuousMod T hBmeas
        (randLipComp T hBmeas b hb_meas hb_lip hb0 Z)) z +
        Function.uncurry (itoContinuousMod T hBmeas H) z) :=
    (stronglyMeasurable_const.add (driftContinuousMod_isStronglyPredictable T hBmeas _)).add
      (itoContinuousMod_isStronglyPredictable (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont H)
  have hXs : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (Function.uncurry X) := h.predictable
  have hX : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      Function.uncurry X z = x₀ + Function.uncurry (driftContinuousMod T hBmeas
        (randLipComp T hBmeas b hb_meas hb_lip hb0 Z)) z +
        Function.uncurry (itoContinuousMod T hBmeas H) z := by
    refine ae_trim_of_forall_ae (measurableSet_eq_fun hXs.measurable hRs.measurable) fun s hs ↦ ?_
    filter_upwards [h.equation, driftContinuousMod_ae_eq_integral T hBmeas hG] with ω he hd
    simp only [Function.uncurry_apply_pair, hd s hs.2]
    exact he s hs.2
  refine Lp.ext ?_
  filter_upwards [hmain, Lp.coeFn_const (p := 2)
    (μ := trimMeasureT (μ := μ) T (natFiltration hBmeas)) (c := x₀), hX, hZ] with z h1 hη hx hz
  have hη' : (Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀) z = x₀ := hη
  rw [h1, hη', ← hx, hz]

/-- **Existence and pathwise uniqueness of random-coefficient Lipschitz SDEs on any horizon.**
Supports arbitrary predictable coefficients `b(t, ω, x)` and `σ(t, ω, x)` uniformly Lipschitz
in `x` on any filtered continuous Brownian space `(Ω, μ, B)`. -/
theorem exists_unique_random_lipschitz_sde
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) {Lb Lσ : ℝ≥0}
    (hb_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ b z.1 z.2 x))
    (hσ_meas : ∀ x, StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z ↦ σ z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hσ_lip : ∀ t ω, LipschitzWith Lσ (σ t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × Ω ↦ b z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hσ0 : MemLp (fun z : ℝ≥0 × Ω ↦ σ z.1 z.2 0) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      IsRandomSDESolution T hBmeas b σ x₀ X H ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      ∀ (Y : ℝ≥0 → Ω → ℝ) (K : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
        IsRandomSDESolution T hBmeas b σ x₀ Y K →
          ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω = X t ω := by
  let η := Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀
  obtain ⟨Z, hZfix, hZuniq⟩ := MathFin.Volterra.existsUnique_fixedPoint_of_volterra
    (randPicardMap hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 η)
    (bandEnergy T · hBmeas) T (MathFin.SDEExistence.picardRate T Lb Lσ)
    (MathFin.SDEExistence.picardRate_nonneg T Lb Lσ)
    (fun s z _ ↦ bandEnergy_le_norm_sq T s hBmeas z)
    (fun z ↦ (norm_sq_eq_bandEnergy T hBmeas z).le)
    (fun z s ↦ integrable_bandEnergy T hBmeas z s)
    (fun X Y _s hsT ↦ bandEnergy_randPicardMap_sub_le hB T hBmeas hBcont b σ
      hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 η X Y hsT)
  let G := randLipComp T hBmeas b hb_meas hb_lip hb0 Z
  let H := randLipComp T hBmeas σ hσ_meas hσ_lip hσ0 Z
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
    x₀ + driftContinuousMod T hBmeas G t ω + itoContinuousMod T hBmeas H t ω
  have hZ : ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X := by
    have hcoe := randPicardMap_coeFn_ae hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip
      hb0 hσ0 η Z
    rw [hZfix] at hcoe
    filter_upwards [hcoe, Lp.coeFn_const (p := 2)
      (μ := trimMeasureT (μ := μ) T (natFiltration hBmeas)) (c := x₀)] with z hz hη
    have hη' : η z = x₀ := hη
    rw [hη'] at hz
    exact hz
  have hG : ⇑G =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      fun z ↦ b z.1 z.2 (X z.1 z.2) := by
    filter_upwards [randLipComp_coeFn T hBmeas b hb_meas hb_lip hb0 Z, hZ] with z hg hz
    exact hg.trans (congrArg (b z.1 z.2) hz)
  have hH : ⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      fun z ↦ σ z.1 z.2 (X z.1 z.2) := by
    filter_upwards [randLipComp_coeFn T hBmeas σ hσ_meas hσ_lip hσ0 Z, hZ] with z hh hz
    exact hh.trans (congrArg (σ z.1 z.2) hz)
  have hPred : IsStronglyPredictable (natFiltration hBmeas) X :=
    (stronglyMeasurable_const.add (driftContinuousMod_isStronglyPredictable T hBmeas G)).add
      (itoContinuousMod_isStronglyPredictable (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont H)
  have hCont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
    filter_upwards [driftContinuousMod_continuousOn T hBmeas G,
      itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont H]
      with ω hd hi
    exact (continuousOn_const.add hd).add hi
  have hEq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      X t ω = x₀ + (∫ s in Set.Ioc 0 t, b s ω (X s ω) ∂timeMeasure) +
        itoContinuousMod T hBmeas H t ω := by
    filter_upwards [driftContinuousMod_ae_eq_integral T hBmeas
      (f := fun s ω ↦ b s ω (X s ω)) hG] with ω hdrift t ht
    change x₀ + driftContinuousMod T hBmeas G t ω + itoContinuousMod T hBmeas H t ω = _
    rw [hdrift t ht]
  have hSol : IsRandomSDESolution T hBmeas b σ x₀ X H :=
    ⟨hPred, (Lp.memLp Z).ae_eq hZ, hH, hEq⟩
  refine ⟨X, H, hSol, hCont, fun Y K hY ↦ ?_⟩
  have hZY : hY.memLp.toLp _ = Z :=
    hZuniq _ (hY.picardMap_eq hB T hBmeas hBcont b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0)
  have hXY : Function.uncurry Y =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry X := by
    filter_upwards [hY.memLp.coeFn_toLp, hZ] with z h1 h2
    rw [← h1, hZY, h2]
  have hKH : K = H := by
    refine Lp.ext ?_
    filter_upwards [hY.diffusion, hH, hXY] with z h1 h2 h3
    have h3' : Y z.1 z.2 = X z.1 z.2 := h3
    rw [h1, h2, h3']
  subst hKH
  have hGY : ⇑G =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry fun s ω ↦ b s ω (Y s ω) := by
    filter_upwards [hG, hXY] with z hg hz
    exact hg.trans (congrArg (b z.1 z.2) hz.symm)
  filter_upwards [hY.equation, hEq, driftContinuousMod_ae_eq_integral T hBmeas
      (f := fun s ω ↦ b s ω (Y s ω)) hGY,
    driftContinuousMod_ae_eq_integral T hBmeas (f := fun s ω ↦ b s ω (X s ω)) hG]
    with ω hy hx hdy hdx t ht
  rw [hy t ht, hx t ht, ← hdy t ht, ← hdx t ht]

end RandomPicard

/-! ### 16.04 Controlled Wiener SDEs -/

/-- A strong solution of a controlled Wiener SDE
`dX_t = b(X_t, u_t) dt + σ(X_t, u_t) dW_t`, `X₀ = x₀` on `[0, T]` on the original Wiener
probability space. -/
def IsControlledWienerSDESolution (T : ℝ≥0) (b σ : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (u : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (H : PredictableL2 wienerMeasure wienerFiltration T) : Prop :=
  IsRandomSDESolution T ContinuousMap.measurable_eval
    (fun t ω x ↦ b x (u t ω)) (fun t ω x ↦ σ x (u t ω)) x₀ X H

private theorem controlled_coeff_predictable (b : ℝ → ℝ → ℝ)
    (hb_meas : Measurable (Function.uncurry b))
    (u : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (hu_pred : IsStronglyPredictable wienerFiltration u) (x : ℝ) :
    StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b x (u z.1 z.2)) := by
  let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
  exact (hb_meas.comp (measurable_const.prodMk hu_pred.measurable)).stronglyMeasurable

private theorem controlled_coeff_memLp_zero (b : ℝ → ℝ → ℝ) {Cb : ℝ} (_hCb : 0 ≤ Cb)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    {T : ℝ≥0} {U_set : Set ℝ} (u : WienerAdmissibleControl T U_set) :
    MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b 0 (u.process z.1 z.2)) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
  have hsm := controlled_coeff_predictable b hb_meas u.process u.predictable 0
  have hdom : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Cb * (1 + ‖u.process z.1 z.2‖)) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) :=
    ((memLp_const (1 : ℝ)).add u.memLp.norm).const_mul Cb
  refine hdom.mono hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have h1 : ‖b 0 (u.process z.1 z.2)‖ ≤ Cb * (1 + ‖u.process z.1 z.2‖) := by
    simpa only [Real.norm_eq_abs] using hb_growth (u.process z.1 z.2)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_abs_self _)

/-- **16.04 Existence and pathwise uniqueness of controlled Wiener SDEs.**
Given state-Lipschitz, jointly measurable controlled drift and diffusion `(b, σ)` with linear
control growth at the origin and any finite-horizon predictable `L²` admissible control `u`, the
controlled SDE `dX_t = b(X_t, u_t) dt + σ(X_t, u_t) dW_t`, `X₀ = x₀` admits a pathwise unique
continuous predictable strong solution `(X, H)` on `[0, T]`. This adapts Chapter 1, Theorem 6.16
of [yongzhou1999] to the original continuous-path Wiener space. -/
@[main_result, cite yongzhou1999 "Chapter 1, Theorem 6.16" (relation := specializes)]
theorem exists_unique_controlled_wiener_sde (T : ℝ≥0)
    {b σ : ℝ → ℝ → ℝ} {Lb Lσ : ℝ≥0} {Cb Cσ : ℝ} (hCb : 0 ≤ Cb) (hCσ : 0 ≤ Cσ)
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    (hσ_lip : ∀ a, LipschitzWith Lσ (fun x ↦ σ x a))
    (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (hσ_growth : ∀ a, |σ 0 a| ≤ Cσ * (1 + |a|))
    (x₀ : ℝ) {U_set : Set ℝ} (u : WienerAdmissibleControl T U_set) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsControlledWienerSDESolution T b σ x₀ u.process X H ∧
      (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      ∀ (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (K : PredictableL2 wienerMeasure wienerFiltration T),
        IsControlledWienerSDESolution T b σ x₀ u.process Y K →
          ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y t ω = X t ω :=
  exists_unique_random_lipschitz_sde isBrownianReal_wienerMeasure.toIsPreBrownianReal T
    ContinuousMap.measurable_eval (fun ω ↦ ω.continuous)
    (fun t ω x ↦ b x (u.process t ω)) (fun t ω x ↦ σ x (u.process t ω))
    (controlled_coeff_predictable b hb_meas u.process u.predictable)
    (controlled_coeff_predictable σ hσ_meas u.process u.predictable)
    (fun t ω ↦ hb_lip (u.process t ω))
    (fun t ω ↦ hσ_lip (u.process t ω))
    (controlled_coeff_memLp_zero b hCb hb_meas hb_growth u)
    (controlled_coeff_memLp_zero σ hCσ hσ_meas hσ_growth u)
    x₀

/-! ### Linear-in-(state, control) controlled SDEs and affine continuous state maps -/

section LinearControlled

theorem wiener_itoProcessAssembled_smul (T : ℝ≥0) (c : ℝ)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    itoProcessAssembled isBrownianReal_wienerMeasure.toIsPreBrownianReal T
        ContinuousMap.measurable_eval (fun ω ↦ ω.continuous) (c • φ) =
      c • itoProcessAssembled isBrownianReal_wienerMeasure.toIsPreBrownianReal T
        ContinuousMap.measurable_eval (fun ω ↦ ω.continuous) φ := by
  have hB := isBrownianReal_wienerMeasure.toIsPreBrownianReal
  let hBmeas : ∀ t : ℝ≥0, Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ω t) := ContinuousMap.measurable_eval
  have hBcont : ∀ ω : C(ℝ≥0, ℝ), Continuous fun t : ℝ≥0 ↦ ω t := fun ω ↦ ω.continuous
  have hpredφ : IsStronglyPredictable (natFiltration hBmeas) (itoContinuousMod T hBmeas φ) :=
    itoContinuousMod_isStronglyPredictable (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont φ
  have hpredS : StronglyMeasurable[(natFiltration hBmeas).predictable]
      (Function.uncurry (itoContinuousMod T hBmeas (c • φ))) :=
    itoContinuousMod_isStronglyPredictable (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont
      (c • φ)
  have hgSM : StronglyMeasurable[(natFiltration hBmeas).predictable]
      (c • Function.uncurry (itoContinuousMod T hBmeas φ)) :=
    hpredφ.const_smul c
  have hkey : Function.uncurry (itoContinuousMod T hBmeas (c • φ))
      =ᵐ[trimMeasureT (μ := wienerMeasure) T (natFiltration hBmeas)]
        (c • Function.uncurry (itoContinuousMod T hBmeas φ)) := by
    refine hpredS.ae_eq_trim_of_stronglyMeasurable
      (natFiltration hBmeas).predictable_le_prod hgSM ?_
    have hset : MeasurableSet {z : ℝ≥0 × C(ℝ≥0, ℝ) |
        Function.uncurry (itoContinuousMod T hBmeas (c • φ)) z =
          (c • Function.uncurry (itoContinuousMod T hBmeas φ)) z} :=
      measurableSet_eq_fun (hpredS.mono (natFiltration hBmeas).predictable_le_prod).measurable
        (hgSM.mono (natFiltration hBmeas).predictable_le_prod).measurable
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae hset]
    have hsub : ∀ᵐ t ∂(timeMeasureT T), t ≤ T := by
      rw [timeMeasureT]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.2
    filter_upwards [hsub] with t htT
    let φ' : Lp ℝ 2 (trimMeasureT (μ := wienerMeasure) T (natFiltration hBmeas)) := φ
    let L := MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM
      (hB.isFilteredPreBrownian hBmeas) T t hBmeas
    filter_upwards [itoContinuousMod_modification (hB.isFilteredPreBrownian hBmeas) T hBmeas
        hBcont (c • φ) htT,
      itoContinuousMod_modification (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont φ htT,
      Lp.coeFn_smul c (L φ')] with ω hωS hωφ hωsm
    have hclm : (L (c • φ') : C(ℝ≥0, ℝ) → ℝ) ω =
        ((c • L φ' : Lp ℝ 2 wienerMeasure) : C(ℝ≥0, ℝ) → ℝ) ω :=
      congrArg (fun g : Lp ℝ 2 wienerMeasure ↦ (g : C(ℝ≥0, ℝ) → ℝ) ω) (map_smul L c φ')
    have hrhs : c * itoContinuousMod T hBmeas φ t ω = (c • (L φ' : C(ℝ≥0, ℝ) → ℝ)) ω := by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact congrArg (c * ·) hωφ
    exact hωS.trans (hclm.trans (hωsm.trans hrhs.symm))
  have hcoeS : ⇑(itoProcessAssembled hB T hBmeas hBcont (c • φ))
      =ᵐ[trimMeasureT (μ := wienerMeasure) T (natFiltration hBmeas)]
        Function.uncurry (itoContinuousMod T hBmeas (c • φ)) :=
    (memLp_itoContinuousMod hB T hBmeas hBcont (c • φ)).coeFn_toLp
  have hcoeφ : ⇑(itoProcessAssembled hB T hBmeas hBcont φ)
      =ᵐ[trimMeasureT (μ := wienerMeasure) T (natFiltration hBmeas)]
        Function.uncurry (itoContinuousMod T hBmeas φ) :=
    (memLp_itoContinuousMod hB T hBmeas hBcont φ).coeFn_toLp
  refine Lp.ext ?_
  filter_upwards [hcoeS, hkey, hcoeφ,
    Lp.coeFn_smul c (itoProcessAssembled hB T hBmeas hBcont φ)] with z hzS hzk hzφ hzs
  rw [hzS, hzk, hzs]
  simp only [Pi.smul_apply, hzφ, smul_eq_mul]

/-- The assembled Itô process operator as a continuous linear map on `PredictableL2`. -/
noncomputable def wienerItoAssembledCLM (T : ℝ≥0) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      PredictableL2 wienerMeasure wienerFiltration T :=
  LinearMap.mkContinuous
    { toFun := itoProcessAssembled isBrownianReal_wienerMeasure.toIsPreBrownianReal T
        ContinuousMap.measurable_eval (fun ω ↦ ω.continuous)
      map_add' := itoProcessAssembled_add isBrownianReal_wienerMeasure.toIsPreBrownianReal T
        ContinuousMap.measurable_eval (fun ω ↦ ω.continuous)
      map_smul' := wiener_itoProcessAssembled_smul T }
    (Real.sqrt (T : ℝ))
    fun φ ↦ itoProcessAssembled_norm_le isBrownianReal_wienerMeasure.toIsPreBrownianReal T
      ContinuousMap.measurable_eval (fun ω ↦ ω.continuous) φ

/-- The assembled drift process operator as a continuous linear map on `PredictableL2`. -/
noncomputable def wienerDriftAssembledCLM (T : ℝ≥0) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      PredictableL2 wienerMeasure wienerFiltration T :=
  driftProcessAssembled (μ := wienerMeasure) T ContinuousMap.measurable_eval

/-- Homogeneous linear SDE Picard operator `K(Z) = a • ∫ Z ds + p • ∫ Z dW_s`. -/
noncomputable def linearHomogeneousPicardCLM (T : ℝ≥0) (a p : ℝ) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      PredictableL2 wienerMeasure wienerFiltration T :=
  a • wienerDriftAssembledCLM T + p • wienerItoAssembledCLM T

private theorem bandEnergy_linearHomogeneousPicardCLM_le (T : ℝ≥0) (a p : ℝ)
    (Z : PredictableL2 wienerMeasure wienerFiltration T) {s : ℝ≥0} (hsT : s ≤ T) :
    bandEnergy T s ContinuousMap.measurable_eval (linearHomogeneousPicardCLM T a p Z) ≤
      MathFin.SDEExistence.picardRate T ‖a‖₊ ‖p‖₊ *
        ∫ u in Set.Ioc (0 : ℝ≥0) s,
          bandEnergy T u ContinuousMap.measurable_eval Z ∂timeMeasure := by
  have hB := isBrownianReal_wienerMeasure.toIsPreBrownianReal
  let hBmeas : ∀ t : ℝ≥0, Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ω t) := ContinuousMap.measurable_eval
  have hBcont : ∀ ω : C(ℝ≥0, ℝ), Continuous fun t : ℝ≥0 ↦ ω t := fun ω ↦ ω.continuous
  let Z' : Lp ℝ 2 (trimMeasureT (μ := wienerMeasure) T (natFiltration hBmeas)) := Z
  change bandEnergy T s hBmeas (linearHomogeneousPicardCLM T a p Z) ≤
    MathFin.SDEExistence.picardRate T ‖a‖₊ ‖p‖₊ *
      ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas Z' ∂timeMeasure
  have heq : linearHomogeneousPicardCLM T a p Z =
      driftProcessAssembled (μ := wienerMeasure) T hBmeas (a • Z') +
      itoProcessAssembled hB T hBmeas hBcont (p • Z') := by
    change a • driftProcessAssembled (μ := wienerMeasure) T hBmeas Z' +
      p • itoProcessAssembled hB T hBmeas hBcont Z' = _
    congr 1
    · exact (map_smul (driftProcessAssembled (μ := wienerMeasure) T hBmeas) a Z').symm
    · exact (wiener_itoProcessAssembled_smul T p Z).symm
  have hI0 : 0 ≤ ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas Z' ∂timeMeasure :=
    integral_nonneg fun u ↦ bandEnergy_nonneg T u hBmeas Z'
  have hsmul (c : ℝ) (u : ℝ≥0) :
      bandEnergy T u hBmeas (c • Z') = c ^ 2 * bandEnergy T u hBmeas Z' := by
    unfold bandEnergy
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Lp.coeFn_smul c Z'] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hito : bandEnergy T s hBmeas (itoProcessAssembled hB T hBmeas hBcont (p • Z')) ≤
      (‖p‖₊ : ℝ) ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas Z' ∂timeMeasure := by
    rw [bandEnergy_itoProcessAssembled hB T hBmeas hBcont _ hsT]
    simp_rw [hsmul p, integral_const_mul, coe_nnnorm, Real.norm_eq_abs, sq_abs, le_refl]
  have hdrift : bandEnergy T s hBmeas (driftProcessAssembled T hBmeas (a • Z')) ≤
      (T : ℝ) * ((‖a‖₊ : ℝ) ^ 2 *
        ∫ u in Set.Ioc (0 : ℝ≥0) s, bandEnergy T u hBmeas Z' ∂timeMeasure) := by
    refine (bandEnergy_driftProcessAssembled_le hB T hBmeas hBcont hsT _).trans ?_
    rw [bandEnergy_itoProcessAssembled hB T hBmeas hBcont _ hsT]
    simp_rw [hsmul a, integral_const_mul, coe_nnnorm, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsT)
      (mul_nonneg (sq_nonneg _) hI0)
  rw [heq]
  refine (bandEnergy_add_le T s hBmeas _ _).trans ?_
  unfold MathFin.SDEExistence.picardRate
  nlinarith [hito, hdrift]

/-- Solve `Z = η + linearHomogeneousPicardCLM T a p Z` uniquely in `PredictableL2` and
return the resolvent value with a uniform linear operator bound. -/
theorem existsUnique_linear_resolvent (T : ℝ≥0) (a p : ℝ) :
    ∃ (R : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
        PredictableL2 wienerMeasure wienerFiltration T),
      ∀ η Z : PredictableL2 wienerMeasure wienerFiltration T,
        Z = η + linearHomogeneousPicardCLM T a p Z ↔ Z = R η := by
  let K := linearHomogeneousPicardCLM T a p
  let rate := MathFin.SDEExistence.picardRate T ‖a‖₊ ‖p‖₊
  have hrate : 0 ≤ rate := MathFin.SDEExistence.picardRate_nonneg T ‖a‖₊ ‖p‖₊
  have hvol (X Y : PredictableL2 wienerMeasure wienerFiltration T) (s : ℝ≥0) (hsT : s ≤ T) :
      bandEnergy T s ContinuousMap.measurable_eval (K X - K Y) ≤
        rate * ∫ u in Set.Ioc (0 : ℝ≥0) s,
          bandEnergy T u ContinuousMap.measurable_eval (X - Y) ∂timeMeasure := by
    rw [← map_sub K X Y]
    exact bandEnergy_linearHomogeneousPicardCLM_le T a p (X - Y) hsT
  have hiter_norm (n : ℕ) (Z : PredictableL2 wienerMeasure wienerFiltration T) :
      ‖K^[n] Z‖ ^ 2 ≤ (rate * (T : ℝ)) ^ n / (n.factorial : ℝ) * ‖Z‖ ^ 2 := by
    have hv := MathFin.Volterra.volterra_iterate_le K
      (bandEnergy T · ContinuousMap.measurable_eval) T rate hrate
      (fun s z _ ↦ bandEnergy_le_norm_sq T s ContinuousMap.measurable_eval z)
      (fun z s ↦ integrable_bandEnergy T ContinuousMap.measurable_eval z s)
      (fun X Y s hsT ↦ hvol X Y s hsT) Z 0 n T le_rfl
    have hK0 : ∀ k : ℕ, K^[k] 0 = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hK0 n, sub_zero, sub_zero] at hv
    exact (norm_sq_eq_bandEnergy T ContinuousMap.measurable_eval _).le.trans hv
  have hsol (η : PredictableL2 wienerMeasure wienerFiltration T) :
      ∃! Z : PredictableL2 wienerMeasure wienerFiltration T, η + K Z = Z :=
    MathFin.Volterra.existsUnique_fixedPoint_of_volterra (fun Z ↦ η + K Z)
      (bandEnergy T · ContinuousMap.measurable_eval) T rate hrate
      (fun s z _ ↦ bandEnergy_le_norm_sq T s ContinuousMap.measurable_eval z)
      (fun z ↦ (norm_sq_eq_bandEnergy T ContinuousMap.measurable_eval z).le)
      (fun z s ↦ integrable_bandEnergy T ContinuousMap.measurable_eval z s)
      (fun X Y s hsT ↦ by
        have : (η + K X) - (η + K Y) = K X - K Y := by abel
        rw [this]
        exact hvol X Y s hsT)
  let R₀ : PredictableL2 wienerMeasure wienerFiltration T →
      PredictableL2 wienerMeasure wienerFiltration T := fun η ↦ (hsol η).choose
  have hR₀_fix (η) : η + K (R₀ η) = R₀ η := (hsol η).choose_spec.1
  have hR₀_uniq (η Z) (hZ : η + K Z = Z) : Z = R₀ η := (hsol η).choose_spec.2 Z hZ
  have hR₀_add (η₁ η₂) : R₀ (η₁ + η₂) = R₀ η₁ + R₀ η₂ := by
    symm
    apply hR₀_uniq
    rw [map_add K, ← add_assoc, add_assoc η₁ η₂ (K (R₀ η₁)), add_comm η₂ (K (R₀ η₁)),
      ← add_assoc η₁ (K (R₀ η₁)) η₂, hR₀_fix, add_assoc, hR₀_fix]
  have hR₀_smul (α : ℝ) (η) : R₀ (α • η) = α • R₀ η := by
    symm
    apply hR₀_uniq
    rw [map_smul K, ← smul_add, hR₀_fix]
  -- Obtain a finite-step contraction index `m` where `(rate * T)^m / m! ≤ 1/4`
  have htend : Tendsto (fun n : ℕ ↦ (rate * (T : ℝ)) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (rate * (T : ℝ))
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hKm (Z : PredictableL2 wienerMeasure wienerFiltration T) : ‖K^[m] Z‖ ≤ (1 / 2) * ‖Z‖ := by
    have hsq := (hiter_norm m Z).trans
      (mul_le_mul_of_nonneg_right hm.le (sq_nonneg ‖Z‖))
    have hsq' : ‖K^[m] Z‖ ^ 2 ≤ ((1 / 2) * ‖Z‖) ^ 2 := by linarith
    have hs := Real.sqrt_le_sqrt hsq'
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
  have hiter_id (η : PredictableL2 wienerMeasure wienerFiltration T) (k : ℕ) :
      R₀ η = (∑ i ∈ Finset.range k, K^[i] η) + K^[k] (R₀ η) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      conv_lhs => rw [ih]
      congr 1
      have hfix : R₀ η = η + K (R₀ η) := (hR₀_fix η).symm
      have hstep : K^[k] (R₀ η) = K^[k] η + K^[k + 1] (R₀ η) := by
        calc
          K^[k] (R₀ η) = K^[k] (η + K (R₀ η)) := by rw [← hfix]
          _ = K^[k] η + K^[k] (K (R₀ η)) := by
            clear ih hfix
            induction k with
            | zero => simp
            | succ j ihj =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                Function.iterate_succ_apply', ihj, map_add]
          _ = K^[k] η + K^[k + 1] (R₀ η) := by rw [Function.iterate_succ_apply]
      exact hstep
  have hiter_op (η : PredictableL2 wienerMeasure wienerFiltration T) (k : ℕ) :
      ‖K^[k] η‖ ≤ ‖K‖ ^ k * ‖η‖ := by
    induction k with
    | zero => simp
    | succ j ihj =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (K.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ihj (norm_nonneg K)) |>.trans_eq (by ring)
  let C : ℝ := 2 * ∑ i ∈ Finset.range m, ‖K‖ ^ i
  have hC : ∀ η, ‖R₀ η‖ ≤ C * ‖η‖ := by
    intro η
    have hid := hiter_id η m
    have hsum_le : ‖∑ i ∈ Finset.range m, K^[i] η‖ ≤
        (∑ i ∈ Finset.range m, ‖K‖ ^ i) * ‖η‖ := by
      calc
        ‖∑ i ∈ Finset.range m, K^[i] η‖ ≤ ∑ i ∈ Finset.range m, ‖K^[i] η‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range m, ‖K‖ ^ i * ‖η‖ :=
          Finset.sum_le_sum fun i _ ↦ hiter_op η i
        _ = (∑ i ∈ Finset.range m, ‖K‖ ^ i) * ‖η‖ := (Finset.sum_mul _ _ _).symm
    have hnorm : ‖R₀ η‖ ≤ ‖∑ i ∈ Finset.range m, K^[i] η‖ + ‖K^[m] (R₀ η)‖ := by
      conv_lhs => rw [hid]
      exact norm_add_le _ _
    have hm' := hKm (R₀ η)
    dsimp only [C]
    linarith
  let R : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      PredictableL2 wienerMeasure wienerFiltration T :=
    LinearMap.mkContinuous
      { toFun := R₀
        map_add' := hR₀_add
        map_smul' := hR₀_smul } C hC
  refine ⟨R, fun η Z ↦ ⟨fun hZ ↦ hR₀_uniq η Z hZ.symm, fun hZ ↦ ?_⟩⟩
  rw [hZ]
  exact (hR₀_fix η).symm

/-- Control-to-state continuous linear operator for the homogeneous linear controlled SDE
`dY_t = (a Y_t + c u_t) dt + (p Y_t + q u_t) dW_t`, `Y₀ = 0` in `PredictableL2`. -/
noncomputable def linearControlledStateCLM (T : ℝ≥0) (a c p q : ℝ) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      PredictableL2 wienerMeasure wienerFiltration T :=
  (existsUnique_linear_resolvent T a p).choose.comp
    (c • wienerDriftAssembledCLM T + q • wienerItoAssembledCLM T)

/-- Homogeneous terminal slice continuous linear map `u ↦ Y^u(T) ∈ Lp ℝ 2 wienerMeasure`. -/
noncomputable def wienerDriftTerminalCLM (T : ℝ≥0) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] Lp ℝ 2 wienerMeasure :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (wienerDriftProcess_memLp T φ le_rfl).toLp (wienerDriftProcess T φ T)
      map_add' := fun φ ψ ↦ by
        apply Lp.ext
        filter_upwards [(wienerDriftProcess_memLp T (φ + ψ) le_rfl).coeFn_toLp,
          Lp.coeFn_add ((wienerDriftProcess_memLp T φ le_rfl).toLp _)
            ((wienerDriftProcess_memLp T ψ le_rfl).toLp _),
          (wienerDriftProcess_memLp T φ le_rfl).coeFn_toLp,
          (wienerDriftProcess_memLp T ψ le_rfl).coeFn_toLp,
          wienerDriftProcess_add_ae T φ ψ T le_rfl] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun α φ ↦ by
        apply Lp.ext
        have hsmul : wienerDriftProcess T (α • φ) T =ᵐ[wienerMeasure]
            fun ω ↦ α * wienerDriftProcess T φ T ω := by
          have hraw : ⇑(α • φ) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
              Function.uncurry (fun s ω ↦ α * φ (s, ω)) := by
            filter_upwards [Lp.coeFn_smul α φ] with z hz
            simpa [Function.uncurry] using hz
          have hd := driftContinuousMod_ae_eq_integral T ContinuousMap.measurable_eval hraw
          have hφ := driftContinuousMod_ae_eq_integral T ContinuousMap.measurable_eval
            (G := φ) (f := fun s ω ↦ φ (s, ω)) (EventuallyEq.refl _ _)
          have hmem : ∀ᵐ ω ∂wienerMeasure, Integrable (fun s ↦ φ (s, ω)) (timeMeasureT T) :=
            ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
              (Lp.memLp φ)).integrable (by norm_num)).prod_left_ae
          filter_upwards [hd, hφ, hmem] with ω hd hφ hφi
          change driftContinuousMod T ContinuousMap.measurable_eval (α • φ) T ω = _
          rw [hd T le_rfl]
          rw [integral_const_mul]
          exact congrArg (α * ·) (hφ T le_rfl).symm
        filter_upwards [(wienerDriftProcess_memLp T (α • φ) le_rfl).coeFn_toLp,
          Lp.coeFn_smul α ((wienerDriftProcess_memLp T φ le_rfl).toLp _),
          (wienerDriftProcess_memLp T φ le_rfl).coeFn_toLp, hsmul] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4] }
    (Real.sqrt (T : ℝ))
    fun φ ↦ by
      have hsq : ‖(wienerDriftProcess_memLp T φ le_rfl).toLp (wienerDriftProcess T φ T)‖ ^ 2 ≤
          (T : ℝ) * ‖φ‖ ^ 2 := by
        rw [MathFin.lp_two_norm_sq]
        have heq : (∫ ω, ((wienerDriftProcess_memLp T φ le_rfl).toLp
            (wienerDriftProcess T φ T) ω) ^ 2 ∂wienerMeasure) =
            ∫ ω, wienerDriftProcess T φ T ω ^ 2 ∂wienerMeasure := by
          apply integral_congr_ae
          filter_upwards [(wienerDriftProcess_memLp T φ le_rfl).coeFn_toLp] with ω hω
          rw [hω]
        rw [heq]
        exact wienerDriftProcess_second_moment_le T φ le_rfl
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul T.coe_nonneg,
        Real.sqrt_sq (norm_nonneg _)] at hs

/-- Control-to-terminal-state continuous linear operator `u ↦ Y^u(T) ∈ Lp ℝ 2 wienerMeasure`
for the homogeneous linear controlled SDE. -/
noncomputable def linearControlledTerminalCLM (T : ℝ≥0) (a c p q : ℝ) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] Lp ℝ 2 wienerMeasure :=
  (wienerDriftTerminalCLM T).comp
      (a • linearControlledStateCLM T a c p q + c • ContinuousLinearMap.id ℝ _) +
    (wienerItoIntegral T).comp
      (p • linearControlledStateCLM T a c p q + q • ContinuousLinearMap.id ℝ _)

/-- Fixed-point characterization of `linearControlledStateCLM`: `Y = linearControlledStateCLM u`
is the unique solution of the homogeneous linear SDE Picard equation in `PredictableL2`. -/
theorem linearControlledStateCLM_eq (T : ℝ≥0) (a c p q : ℝ)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    linearControlledStateCLM T a c p q u =
      (c • wienerDriftAssembledCLM T u + q • wienerItoAssembledCLM T u) +
        linearHomogeneousPicardCLM T a p (linearControlledStateCLM T a c p q u) := by
  have hspec := (existsUnique_linear_resolvent T a p).choose_spec
    (c • wienerDriftAssembledCLM T u + q • wienerItoAssembledCLM T u)
    (linearControlledStateCLM T a c p q u)
  dsimp only [linearControlledStateCLM, ContinuousLinearMap.comp_apply] at hspec ⊢
  exact hspec.mpr rfl

end LinearControlled

/-! ### 16.05 Strong and weak control formulations -/

/-- A finite-horizon scalar stochastic optimal control problem (`16.05`). -/
structure StochasticControlProblem (T : ℝ≥0) (U_set : Set ℝ) where
  /-- Controlled drift `b(x, u)`. -/
  drift : ℝ → ℝ → ℝ
  /-- Controlled diffusion `σ(x, u)`. -/
  diffusion : ℝ → ℝ → ℝ
  /-- Running cost `ℓ(x, u)`. -/
  runningCost : ℝ → ℝ → ℝ
  /-- Terminal cost `g(x)`. -/
  terminalCost : ℝ → ℝ
  /-- Deterministic initial state `x₀`. -/
  x₀ : ℝ

/-- Expected finite-horizon objective `E[ ∫₀ᵀ ℓ(X_t, u_t) dt + g(X_T) ]` along a state
trajectory `X` and control `u` under probability `μ`. -/
noncomputable def expectedHorizonCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℝ≥0) (ℓ : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (X u : ℝ≥0 → Ω → ℝ) : ℝ :=
  (∫ ω, (∫ t in Set.Ioc 0 T, ℓ (X t ω) (u t ω) ∂timeMeasure) ∂μ) + ∫ ω, g (X T ω) ∂μ

/-- **16.05 Strong admissible control system.** An admissible control `u` on the fixed
original Wiener space together with a strong controlled SDE solution `(X, H)`. -/
structure StrongControlledSystem {T : ℝ≥0} {U_set : Set ℝ}
    (P : StochasticControlProblem T U_set) where
  /-- Admissible predictable `L²` control on `wienerFiltration`. -/
  control : WienerAdmissibleControl T U_set
  /-- Strong state trajectory on `wienerMeasure`. -/
  state : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ
  /-- Diffusion integrand class in `PredictableL2`. -/
  diffusionIntegrand : PredictableL2 wienerMeasure wienerFiltration T
  /-- Strong solution certificate. -/
  isSolution : IsControlledWienerSDESolution T P.drift P.diffusion P.x₀
    control.process state diffusionIntegrand

/-- **16.05 Weak admissible control system.** A tuple `(Ω, mΩ, μ, B, u, X, H)` consisting
of an arbitrary probability space carrying a continuous Brownian motion `B`, an admissible
control `u` in `B`'s natural filtration taking values in `U_set`, and a solution `(X, H)` of
the controlled SDE driven by `B` under `μ`. -/
structure WeakControlledSystem {T : ℝ≥0} {U_set : Set ℝ}
    (P : StochasticControlProblem T U_set) where
  /-- Underlying sample space. -/
  Ω : Type
  /-- Measurable structure on `Ω`. -/
  mΩ : MeasurableSpace Ω
  /-- Probability measure on `Ω`. -/
  μ : Measure Ω
  /-- Probability measure instance. -/
  isProbability : IsProbabilityMeasure μ
  /-- Driving Brownian motion on `Ω`. -/
  B : ℝ≥0 → Ω → ℝ
  /-- Brownian law property. -/
  isPreBrownian : IsPreBrownianReal B μ
  /-- Slice measurability of `B`. -/
  measurable_B : ∀ t, Measurable (B t)
  /-- Path continuity of `B`. -/
  continuous_B : ∀ ω, Continuous (fun t ↦ B t ω)
  /-- Predictable control process taking values in `U_set`. -/
  control : ℝ≥0 → Ω → ℝ
  control_predictable : IsStronglyPredictable (natFiltration measurable_B) control
  control_mem : ∀ t ω, control t ω ∈ U_set
  /-- Controlled state trajectory. -/
  state : ℝ≥0 → Ω → ℝ
  /-- Diffusion integrand class in `PredictableL2`. -/
  diffusionIntegrand : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration measurable_B))
  /-- Controlled SDE solution driven by `B`. -/
  isSolution : IsRandomSDESolution T measurable_B
    (fun t ω x ↦ P.drift x (control t ω)) (fun t ω x ↦ P.diffusion x (control t ω))
    P.x₀ state diffusionIntegrand

/-- Cost of a strong controlled system on `wienerMeasure`. -/
noncomputable def StrongControlledSystem.cost {T : ℝ≥0} {U_set : Set ℝ}
    {P : StochasticControlProblem T U_set} (S : StrongControlledSystem P) : ℝ :=
  expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost S.state S.control.process

/-- Cost of a weak controlled system under its probability measure `S.μ`. -/
noncomputable def WeakControlledSystem.cost {T : ℝ≥0} {U_set : Set ℝ}
    {P : StochasticControlProblem T U_set} (S : WeakControlledSystem P) : ℝ :=
  @expectedHorizonCost S.Ω S.mΩ S.μ T P.runningCost P.terminalCost S.state S.control

/-- Embed any strong controlled system on the original Wiener space into the weak control
formulation, preserving the trajectory, control, and objective cost. -/
noncomputable def StrongControlledSystem.toWeak {T : ℝ≥0} {U_set : Set ℝ}
    {P : StochasticControlProblem T U_set} (S : StrongControlledSystem P) :
    WeakControlledSystem P where
  Ω := C(ℝ≥0, ℝ)
  mΩ := inferInstance
  μ := wienerMeasure
  isProbability := inferInstance
  B := fun t ω ↦ ω t
  isPreBrownian := isBrownianReal_wienerMeasure.toIsPreBrownianReal
  measurable_B := ContinuousMap.measurable_eval
  continuous_B := fun ω ↦ ω.continuous
  control := S.control.process
  control_predictable := S.control.predictable
  control_mem := S.control.mem_constraint
  state := S.state
  diffusionIntegrand := S.diffusionIntegrand
  isSolution := S.isSolution

theorem StrongControlledSystem.toWeak_cost {T : ℝ≥0} {U_set : Set ℝ}
    {P : StochasticControlProblem T U_set} (S : StrongControlledSystem P) :
    S.toWeak.cost = S.cost := by
  unfold WeakControlledSystem.cost StrongControlledSystem.cost
  rfl

/-- **16.05 Strong formulation embeds into the weak formulation.**
Every strong admissible control cost is attained by a weak controlled system, so whenever
the weak cost set is bounded below, the weak infimum value is at most the strong infimum
value (`V_weak ≤ V_strong`). This differs from [yongzhou1999] (Chapter 2, Section 4) by proving the
canonical embedding directly on the continuous-path Wiener space via
`StrongControlledSystem.toWeak`. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 4, Strong vs. weak formulations"
  (relation := adapted)]
theorem weakValue_le_strongValue {T : ℝ≥0} {U_set : Set ℝ}
    (P : StochasticControlProblem T U_set)
    (hstrong_ne : Nonempty (StrongControlledSystem P))
    (hweak_bdd : BddBelow (Set.range (WeakControlledSystem.cost (P := P)))) :
    ⨅ S : WeakControlledSystem P, S.cost ≤ ⨅ S : StrongControlledSystem P, S.cost := by
  have := hstrong_ne
  refine le_ciInf fun S ↦ ?_
  calc
    ⨅ W : WeakControlledSystem P, W.cost ≤ S.toWeak.cost :=
      ciInf_le hweak_bdd S.toWeak
    _ = S.cost := S.toWeak_cost

/-! ### 16.08 Markovian feedback controls -/

/-- **16.08 Markovian feedback policy.** A Borel-measurable state-feedback map `π : ℝ → ℝ`
taking values in `U_set`. -/
structure MarkovFeedback (U_set : Set ℝ) where
  /-- Feedback map `x ↦ π(x)`. -/
  policy : ℝ → ℝ
  /-- Borel measurability of `π`. -/
  measurable : Measurable policy
  /-- Pointwise admissibility `π(x) ∈ U_set`. -/
  mem_constraint : ∀ x, policy x ∈ U_set

/-- Closed-loop Lipschitz feedback regularity: `x ↦ b(x, π(x))` and `x ↦ σ(x, π(x))` are
globally Lipschitz, and `π` has linear growth `|π(x)| ≤ C * (1 + |x|)`. -/
structure IsLipschitzMarkovFeedback (b σ : ℝ → ℝ → ℝ) {U_set : Set ℝ}
    (π : MarkovFeedback U_set) (Lb Lσ : ℝ≥0) (Cπ : ℝ) : Prop where
  /-- Nonnegative growth constant for `π`. -/
  Cπ_nonneg : 0 ≤ Cπ
  /-- Closed-loop drift Lipschitz bound. -/
  drift_lipschitz : LipschitzWith Lb (fun x ↦ b x (π.policy x))
  /-- Closed-loop diffusion Lipschitz bound. -/
  diffusion_lipschitz : LipschitzWith Lσ (fun x ↦ σ x (π.policy x))
  /-- Linear growth of the feedback policy. -/
  policy_growth : ∀ x, |π.policy x| ≤ Cπ * (1 + |x|)

/-- **16.08 Existence, uniqueness, and open-loop realization of Markovian feedback controls.**
Any closed-loop Lipschitz Markovian feedback policy `π` generates a pathwise unique
predictable continuous state trajectory `X^π` on `[0, T]` solving the closed-loop SDE, and
induces an open-loop predictable square-integrable admissible control `u^π(t, ω) = π(X^π_t(ω))`
such that `(X^π, u^π)` solves the open-loop controlled SDE. This differs from Chapter V of
[flemingrishel1975] by constructing the closed-loop trajectory directly on the original
continuous-path Wiener space. -/
@[main_result,
  cite flemingrishel1975 "Chapter V, Markovian feedback controls" (relation := adapted)]
theorem exists_unique_markov_feedback_wiener_sde (T : ℝ≥0)
    {b σ : ℝ → ℝ → ℝ} {U_set : Set ℝ} (π : MarkovFeedback U_set) {Lb Lσ : ℝ≥0} {Cπ : ℝ}
    (hπ : IsLipschitzMarkovFeedback b σ π Lb Lσ Cπ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T)
      (u : WienerAdmissibleControl T U_set),
      (∀ t ω, u.process t ω = π.policy (X t ω)) ∧
      IsWienerSDESolution T (fun x ↦ b x (π.policy x)) (fun x ↦ σ x (π.policy x)) x₀ X H ∧
      IsControlledWienerSDESolution T b σ x₀ u.process X H ∧
      (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) := by
  obtain ⟨X, H, hX, hcont, _⟩ :=
    exists_unique_wiener_lipschitz_sde T hπ.drift_lipschitz hπ.diffusion_lipschitz x₀
  let u_proc : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ π.policy (X t ω)
  have hu_pred : IsStronglyPredictable wienerFiltration u_proc := by
    let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
    exact (π.measurable.comp hX.predictable.measurable).stronglyMeasurable
  have hu_memLp : MemLp (Function.uncurry u_proc) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
    have hdom : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Cπ * (1 + ‖X z.1 z.2‖)) 2
        (trimMeasureT (μ := wienerMeasure) T wienerFiltration) :=
      ((memLp_const (1 : ℝ)).add hX.memLp.norm).const_mul Cπ
    refine hdom.mono hu_pred.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have h1 : ‖u_proc z.1 z.2‖ ≤ Cπ * (1 + ‖X z.1 z.2‖) := by
      simpa only [u_proc, Real.norm_eq_abs] using hπ.policy_growth (X z.1 z.2)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_abs_self _)
  let u : WienerAdmissibleControl T U_set :=
    ⟨u_proc, hu_pred, hu_memLp, fun t ω ↦ π.mem_constraint _⟩
  refine ⟨X, H, u, fun _ _ ↦ rfl, hX,
    ⟨hX.predictable, hX.memLp, hX.diffusion, hX.integral_equation⟩, hcont⟩

end OptimizationDynamics.OptimalControl.Stochastic
