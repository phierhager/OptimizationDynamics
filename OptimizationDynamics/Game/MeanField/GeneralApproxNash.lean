/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import Mathlib.Topology.MetricSpace.Contracting
public import OptimizationDynamics.Transport.PropagationOfChaos
import OptimizationDynamics.Game.MeanField.GeneralEmpiricalConvergence
import OptimizationDynamics.Meta.Provenance

/-!
# Dynamic Finite-Horizon Hilbert Mean-Field Games and Approximate Nash Equilibria (`20.19`)

This module formalizes dynamic finite-horizon controlled mean-field games on non-compact
separable Hilbert state spaces `H` and second-countable metric control spaces `A`:

* `mfe_exists_of_contraction`: Banach fixed-point existence of a finite-horizon mean-field
  equilibrium flow in `Fin (T + 1) → P₂(H)` for any contractive best-response operator.
* `DynamicHilbertMFG`, `DynamicHilbertMFG.mfgGame`, `DynamicHilbertMFG.IsMFE`: dynamic
  controlled `N`-player symmetric mean-field game and mean-field equilibrium consistency +
  single-agent optimality over `L²`-bounded non-anticipative open-loop controls.
* `hilbert_mfg_approx_nash` (`20.19`): proves that any MFE `(αStar, μStar)` yields an explicit
  `ε_N`-Nash equilibrium (`Game.IsApproxNashEquilibrium`) with `ε_N → 0` as `N → ∞`, via an
  asymmetric one-player Sznitman coupling (`empiricalW2_update_dist_sq_le`) and general `W₂`
  empirical measure convergence.
-/

public section

open scoped Topology NNReal MeasureTheory ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace OptimizationDynamics.Game.MeanField

section DynamicHilbertMFG

universe u

/-- Single-particle canonical noise space `H × Ξ^k` up to discrete horizon `k`. -/
abbrev SingleNoise (H Ξ : Type u) : ℕ → Type u
  | 0 => H
  | k + 1 => SingleNoise H Ξ k × Ξ

instance instMeasurableSpaceSingleNoise (H Ξ : Type u)
    [instH : MeasurableSpace H] [instΞ : MeasurableSpace Ξ] (k : ℕ) :
    MeasurableSpace (SingleNoise H Ξ k) :=
  match k with
  | 0 => instH
  | k + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceSingleNoise H Ξ k) instΞ

/-- Canonical single-particle probability measure on `SingleNoise H Ξ k`. -/
noncomputable def singleNoiseMeas {H Ξ : Type u} [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ξ]
    (ν : Measure Ξ) (μ₀ : WassersteinPProbability 2 (0 : H)) :
    ∀ k : ℕ, Measure (SingleNoise H Ξ k)
  | 0 => (μ₀.toProbabilityMeasure : Measure H)
  | k + 1 => (singleNoiseMeas ν μ₀ k).prod ν

instance instIsProbabilityMeasureSingleNoise {H Ξ : Type u}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (μ₀ : WassersteinPProbability 2 (0 : H)) :
    ∀ k : ℕ, IsProbabilityMeasure (singleNoiseMeas ν μ₀ k)
  | 0 => inferInstanceAs (IsProbabilityMeasure (μ₀.toProbabilityMeasure : Measure H))
  | k + 1 => @Measure.prod.instIsProbabilityMeasure _ _
      (instMeasurableSpaceSingleNoise H Ξ k) inferInstance
      (singleNoiseMeas ν μ₀ k) ν (instIsProbabilityMeasureSingleNoise ν μ₀ k) inferInstance

/-- Coordinate projection of the `i`-th particle's idiosyncratic noise history from
`NoiseSpace H Ξ N k` to `SingleNoise H Ξ k`. -/
def projNoise (H Ξ : Type u) {N : ℕ} (i : Fin N) :
    ∀ k : ℕ, OptimizationDynamics.Transport.NoiseSpace H Ξ N k → SingleNoise H Ξ k
  | 0, x => x i
  | k + 1, p => (projNoise H Ξ i k p.1, p.2 i)

lemma measurable_projNoise (H Ξ : Type u) [MeasurableSpace H] [MeasurableSpace Ξ]
    {N : ℕ} (i : Fin N) :
    ∀ k : ℕ, Measurable (projNoise H Ξ i k)
  | 0 => measurable_pi_apply i
  | k + 1 => (measurable_projNoise H Ξ i k |>.comp measurable_fst).prodMk
      (measurable_pi_apply i |>.comp measurable_snd)

lemma map_projNoise_pi {H Ξ : Type u}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (μ₀ : WassersteinPProbability 2 (0 : H)) (N : ℕ) :
    ∀ k : ℕ,
      (OptimizationDynamics.Transport.noiseMeasure ν μ₀ N k).map
          (fun ω (j : Fin N) ↦ projNoise H Ξ j k ω) =
        Measure.pi fun _ : Fin N ↦ singleNoiseMeas ν μ₀ k
  | 0 => Measure.map_id
  | k + 1 => by
      have ih := map_projNoise_pi ν μ₀ N k
      let Pμ : Measure (Fin N → SingleNoise H Ξ k) :=
        Measure.pi fun _ : Fin N ↦ singleNoiseMeas ν μ₀ k
      let Pν : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ ν
      let pairMap : OptimizationDynamics.Transport.NoiseSpace H Ξ N k × (Fin N → Ξ) →
          (Fin N → SingleNoise H Ξ k) × (Fin N → Ξ) :=
        Prod.map (fun ω j ↦ projNoise H Ξ j k ω) id
      have hm_proj : Measurable (fun ω (j : Fin N) ↦ projNoise H Ξ j k ω) :=
        measurable_pi_iff.mpr fun j ↦ measurable_projNoise H Ξ j k
      have hpair_meas : Measurable pairMap := hm_proj.prodMap measurable_id
      have hpair_law :
          (OptimizationDynamics.Transport.noiseMeasure ν μ₀ N (k + 1)).map pairMap =
            Pμ.prod Pν := by
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        rw [Measure.map_apply hpair_meas (MeasurableSet.prod hs ht)]
        change ((OptimizationDynamics.Transport.noiseMeasure ν μ₀ N k).prod Pν)
          (((fun ω (j : Fin N) ↦ projNoise H Ξ j k ω) ⁻¹' s) ×ˢ t) = Pμ s * Pν t
        rw [Measure.prod_prod, ← Measure.map_apply hm_proj hs, ih]
      let e := MeasurableEquiv.arrowProdEquivProdArrow (SingleNoise H Ξ k) Ξ (Fin N)
      have he_law :
          (Measure.pi fun _ : Fin N ↦ ((singleNoiseMeas ν μ₀ k).prod ν)).map e = Pμ.prod Pν :=
        (measurePreserving_arrowProdEquivProdArrow (SingleNoise H Ξ k) Ξ (Fin N)
          (fun _ ↦ singleNoiseMeas ν μ₀ k) (fun _ ↦ ν)).map_eq
      have hcomp : (fun ω (j : Fin N) ↦ projNoise H Ξ j (k + 1) ω) = e.symm ∘ pairMap := rfl
      have hid : (⇑e.symm ∘ ⇑e) = id := funext fun x ↦ e.symm_apply_apply x
      rw [hcomp, ← Measure.map_map e.symm.measurable hpair_meas, hpair_law, ← he_law,
        Measure.map_map e.symm.measurable e.measurable, hid, Measure.map_id]
      rfl

lemma map_projNoise_eval {H Ξ : Type u}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (μ₀ : WassersteinPProbability 2 (0 : H)) {N : ℕ} (i : Fin N) (k : ℕ) :
    (OptimizationDynamics.Transport.noiseMeasure ν μ₀ N k).map (projNoise H Ξ i k) =
      singleNoiseMeas ν μ₀ k := by
  have hev := (measurePreserving_eval
    (fun _ : Fin N ↦ singleNoiseMeas ν μ₀ k) i).map_eq
  have hcomp : projNoise H Ξ i k =
      Function.eval i ∘ (fun ω (j : Fin N) ↦ projNoise H Ξ j k ω) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i)
      (measurable_pi_iff.mpr fun j ↦ measurable_projNoise H Ξ j k),
    map_projNoise_pi ν μ₀ N k, hev]

/-- **Mean-field equilibrium fixed-point existence via Banach contraction (`20.19`)**:
for any finite horizon `T : ℕ` and any `K`-contractive law-trajectory map `Φ` on
`Fin (T + 1) → WassersteinPProbability 2 o` (`K < 1`), there exists a unique fixed-point flow
`μStar` to which fixed-point iteration `Φ^[m] μInit` converges.

This formalization differs from [carmonadelarue2018] by expressing the finite-horizon
mean-field consistency fixed-point directly via `ContractingWith` on the complete metric space
`Fin (T + 1) → WassersteinPProbability 2 o` from `LpMetric.lean`. -/
@[main_result, cite carmonadelarue2018
  "Vol. I, Chapter 3 (Contractive mean-field equilibrium existence)"
  (relation := adapted)]
theorem mfe_exists_of_contraction {H : Type*}
    [MetricSpace H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [StandardBorelSpace H] [Fact ((1 : ℝ) ≤ 2)] (o : H) (T : ℕ)
    {Φ : (Fin (T + 1) → WassersteinPProbability 2 o) →
      Fin (T + 1) → WassersteinPProbability 2 o}
    {K : ℝ≥0} (hΦ : ContractingWith K Φ)
    (μInit : Fin (T + 1) → WassersteinPProbability 2 o) :
    ∃ μStar : Fin (T + 1) → WassersteinPProbability 2 o,
      Function.IsFixedPt Φ μStar ∧ Tendsto (fun m ↦ Φ^[m] μInit) atTop (𝓝 μStar) := by
  obtain ⟨μStar, hfix, htend, _⟩ := hΦ.exists_fixedPoint μInit (edist_ne_top _ _)
  exact ⟨μStar, hfix, htend⟩

/-- Specification of a discrete-time finite-horizon controlled `N`-player symmetric Hilbert-space
mean-field game with Lipschitz dynamics and Lipschitz running/terminal costs. -/
structure DynamicHilbertMFG (H A Ξ : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [MeasurableSpace Ξ] [Fact ((1 : ℝ) ≤ 2)] where
  /-- Discrete horizon `T` (stages `0, ..., T`). -/
  T : ℕ
  /-- Initial particle distribution in `P₂(H)`. -/
  μ₀ : WassersteinPProbability 2 (0 : H)
  /-- Idiosyncratic noise distribution `ν`. -/
  ν : Measure Ξ
  /-- `ν` is a probability measure. -/
  [instProb : IsProbabilityMeasure ν]
  /-- Baseline control point `a₀ ∈ A` for second-moment bounds. -/
  a₀ : A
  /-- Controlled transition `f(k, x, a, μ, ξ)`. -/
  f : ℕ → H → A → WassersteinPProbability 2 (0 : H) → Ξ → H
  /-- State Lipschitz constant. -/
  Lx : ℝ
  /-- Control Lipschitz constant. -/
  La : ℝ
  /-- Mean-field `W₂` Lipschitz constant. -/
  Lμ : ℝ
  hLx : 0 ≤ Lx
  hLa : 0 ≤ La
  hLμ : 0 ≤ Lμ
  hf_lip : ∀ k x x' a a' μ μ' ξ,
    ‖f k x a μ ξ - f k x' a' μ' ξ‖ ≤ Lx * ‖x - x'‖ + La * dist a a' + Lμ * dist μ μ'
  hf_meas : ∀ k x a μ, Measurable (f k x a μ)
  hf_mom : ∀ k, Integrable (fun ξ ↦
    ‖f k 0 a₀ (WassersteinPProbability.dirac (p := 2) (by norm_num) 0 0) ξ‖ ^ 2) ν
  /-- Stage cost `cost(k, x, a, μ)` summed over `k = 0..T`. -/
  cost : ℕ → H → A → WassersteinPProbability 2 (0 : H) → ℝ
  /-- State Lipschitz constant of stage cost. -/
  cx : ℝ
  /-- Control Lipschitz constant of stage cost. -/
  ca : ℝ
  /-- Mean-field `W₂` Lipschitz constant of stage cost. -/
  cμ : ℝ
  hcx : 0 ≤ cx
  hca : 0 ≤ ca
  hcμ : 0 ≤ cμ
  hc_lip : ∀ k x x' a a' μ μ',
    |cost k x a μ - cost k x' a' μ'| ≤ cx * ‖x - x'‖ + ca * dist a a' + cμ * dist μ μ'

attribute [instance] DynamicHilbertMFG.instProb

namespace DynamicHilbertMFG

variable {H A Ξ : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [MeasurableSpace Ξ] [Fact ((1 : ℝ) ≤ 2)]
  (sys : DynamicHilbertMFG H A Ξ)

/-- Admissible non-anticipative open-loop control strategy `k ↦ b_k(x₀, ξ₀, ..., ξ_{k-1})`
with uniform `L²` control bound `E[dist(b_k, a₀)²] ≤ M_A`. -/
structure AdmissibleControl (M_A : ℝ) where
  /-- Control law at stage `k`. -/
  act : ∀ k : ℕ, SingleNoise H Ξ k → A
  hMeas : ∀ k ≤ sys.T, Measurable (act k)
  hInt : ∀ k ≤ sys.T, Integrable (fun w ↦ dist (act k w) sys.a₀ ^ 2)
    (singleNoiseMeas sys.ν sys.μ₀ k)
  hBound : ∀ k ≤ sys.T,
    (∫ w, dist (act k w) sys.a₀ ^ 2 ∂singleNoiseMeas sys.ν sys.μ₀ k) ≤ M_A

lemma measurable_f_xa (k : ℕ) (μ : WassersteinPProbability 2 (0 : H)) :
    Measurable (fun p : (H × A) × Ξ ↦ sys.f k p.1.1 p.1.2 μ p.2) := by
  refine OptimizationDynamics.Transport.measurable_of_continuous_of_measurable (M := H × A)
    (fun q ξ ↦ sys.f k q.1 q.2 μ ξ) ?_ (fun q ↦ sys.hf_meas k q.1 q.2 μ)
  intro ξ
  rw [Metric.continuous_iff]
  intro q ε hε
  let C : ℝ := sys.Lx + sys.La + 1
  have hC : 0 < C := by linarith [sys.hLx, sys.hLa]
  refine ⟨ε / C, div_pos hε hC, fun q' hq' ↦ ?_⟩
  have h1 : ‖q'.1 - q.1‖ < ε / C := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hq'
  have h2 : dist q'.2 q.2 < ε / C := lt_of_le_of_lt (le_max_right _ _) hq'
  rw [dist_eq_norm]
  have hlip := sys.hf_lip k q'.1 q.1 q'.2 q.2 μ μ ξ
  simp only [dist_self, mul_zero, add_zero] at hlip
  calc ‖sys.f k q'.1 q'.2 μ ξ - sys.f k q.1 q.2 μ ξ‖
      ≤ sys.Lx * ‖q'.1 - q.1‖ + sys.La * dist q'.2 q.2 := hlip
    _ ≤ sys.Lx * (ε / C) + sys.La * (ε / C) :=
        add_le_add (mul_le_mul_of_nonneg_left h1.le sys.hLx)
          (mul_le_mul_of_nonneg_left h2.le sys.hLa)
    _ = (sys.Lx + sys.La) * (ε / C) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC)
    _ = ε := by field_simp [hC.ne']

lemma measurable_f_x_vec_a {N : ℕ} [NeZero N] (k : ℕ) :
    Measurable (fun p : ((H × (Fin N → H)) × A) × Ξ ↦
      sys.f k p.1.1.1 p.1.2 (OptimizationDynamics.Transport.empiricalW2 (0 : H) p.1.1.2) p.2) := by
  refine OptimizationDynamics.Transport.measurable_of_continuous_of_measurable
    (M := (H × (Fin N → H)) × A)
    (fun q ξ ↦ sys.f k q.1.1 q.2 (OptimizationDynamics.Transport.empiricalW2 (0 : H) q.1.2) ξ)
    ?_ (fun q ↦ sys.hf_meas k q.1.1 q.2 _)
  intro ξ
  rw [Metric.continuous_iff]
  intro q ε hε
  let C : ℝ := sys.Lx + sys.Lμ + sys.La + 1
  have hC : 0 < C := by linarith [sys.hLx, sys.hLμ, sys.hLa]
  refine ⟨ε / C, div_pos hε hC, fun q' hq' ↦ ?_⟩
  have h12 : dist q'.1 q.1 < ε / C := lt_of_le_of_lt (le_max_left _ _) hq'
  have h1 : ‖q'.1.1 - q.1.1‖ < ε / C := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) h12
  have h2 : dist q'.1.2 q.1.2 < ε / C := lt_of_le_of_lt (le_max_right _ _) h12
  have h3 : dist q'.2 q.2 < ε / C := lt_of_le_of_lt (le_max_right _ _) hq'
  have hW : dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) q'.1.2)
      (OptimizationDynamics.Transport.empiricalW2 (0 : H) q.1.2) ≤ dist q'.1.2 q.1.2 := by
    simpa [NNReal.coe_one, one_mul] using
      (OptimizationDynamics.Transport.lipschitzWith_empiricalW2 (0 : H)).dist_le_mul q'.1.2 q.1.2
  rw [dist_eq_norm]
  calc ‖sys.f k q'.1.1 q'.2 (OptimizationDynamics.Transport.empiricalW2 (0 : H) q'.1.2) ξ -
        sys.f k q.1.1 q.2 (OptimizationDynamics.Transport.empiricalW2 (0 : H) q.1.2) ξ‖
      ≤ sys.Lx * ‖q'.1.1 - q.1.1‖ + sys.La * dist q'.2 q.2 +
          sys.Lμ * dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) q'.1.2)
            (OptimizationDynamics.Transport.empiricalW2 (0 : H) q.1.2) :=
        sys.hf_lip _ _ _ _ _ _ _ _
    _ ≤ sys.Lx * (ε / C) + sys.La * (ε / C) + sys.Lμ * (ε / C) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1.le sys.hLx)
            (mul_le_mul_of_nonneg_left h3.le sys.hLa))
          (mul_le_mul_of_nonneg_left (hW.trans h2.le) sys.hLμ)
    _ = (sys.Lx + sys.La + sys.Lμ) * (ε / C) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC)
    _ = ε := by field_simp [hC.ne']

lemma continuous_cost_x_a (k : ℕ) (μ : WassersteinPProbability 2 (0 : H)) :
    Continuous (fun p : H × A ↦ sys.cost k p.1 p.2 μ) := by
  rw [Metric.continuous_iff]
  intro q ε hε
  let C : ℝ := sys.cx + sys.ca + 1
  have hC : 0 < C := by linarith [sys.hcx, sys.hca]
  refine ⟨ε / C, div_pos hε hC, fun q' hq' ↦ ?_⟩
  have h1 : ‖q'.1 - q.1‖ < ε / C := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hq'
  have h2 : dist q'.2 q.2 < ε / C := lt_of_le_of_lt (le_max_right _ _) hq'
  rw [Real.dist_eq]
  have hlip := sys.hc_lip k q'.1 q.1 q'.2 q.2 μ μ
  simp only [dist_self, mul_zero, add_zero] at hlip
  calc |sys.cost k q'.1 q'.2 μ - sys.cost k q.1 q.2 μ|
      ≤ sys.cx * ‖q'.1 - q.1‖ + sys.ca * dist q'.2 q.2 := hlip
    _ ≤ sys.cx * (ε / C) + sys.ca * (ε / C) :=
        add_le_add (mul_le_mul_of_nonneg_left h1.le sys.hcx)
          (mul_le_mul_of_nonneg_left h2.le sys.hca)
    _ = (sys.cx + sys.ca) * (ε / C) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC)
    _ = ε := by field_simp [hC.ne']

lemma continuous_cost_x_a_emp {N : ℕ} [NeZero N] (k : ℕ) :
    Continuous (fun p : (H × A) × (Fin N → H) ↦
      sys.cost k p.1.1 p.1.2 (OptimizationDynamics.Transport.empiricalW2 (0 : H) p.2)) := by
  rw [Metric.continuous_iff]
  intro q ε hε
  let C : ℝ := sys.cx + sys.ca + sys.cμ + 1
  have hC : 0 < C := by linarith [sys.hcx, sys.hca, sys.hcμ]
  refine ⟨ε / C, div_pos hε hC, fun q' hq' ↦ ?_⟩
  have h12 : dist q'.1 q.1 < ε / C := lt_of_le_of_lt (le_max_left _ _) hq'
  have h1 : ‖q'.1.1 - q.1.1‖ < ε / C := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) h12
  have h2 : dist q'.1.2 q.1.2 < ε / C := lt_of_le_of_lt (le_max_right _ _) h12
  have h3 : dist q'.2 q.2 < ε / C := lt_of_le_of_lt (le_max_right _ _) hq'
  have hW : dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) q'.2)
      (OptimizationDynamics.Transport.empiricalW2 (0 : H) q.2) ≤ dist q'.2 q.2 := by
    simpa [NNReal.coe_one, one_mul] using
      (OptimizationDynamics.Transport.lipschitzWith_empiricalW2 (0 : H)).dist_le_mul q'.2 q.2
  rw [Real.dist_eq]
  calc |sys.cost k q'.1.1 q'.1.2 (OptimizationDynamics.Transport.empiricalW2 (0 : H) q'.2) -
        sys.cost k q.1.1 q.1.2 (OptimizationDynamics.Transport.empiricalW2 (0 : H) q.2)|
      ≤ sys.cx * ‖q'.1.1 - q.1.1‖ + sys.ca * dist q'.1.2 q.1.2 +
          sys.cμ * dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) q'.2)
            (OptimizationDynamics.Transport.empiricalW2 (0 : H) q.2) :=
        sys.hc_lip _ _ _ _ _ _ _
    _ ≤ sys.cx * (ε / C) + sys.ca * (ε / C) + sys.cμ * (ε / C) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1.le sys.hcx)
            (mul_le_mul_of_nonneg_left h2.le sys.hca))
          (mul_le_mul_of_nonneg_left (hW.trans h3.le) sys.hcμ)
    _ = (sys.cx + sys.ca + sys.cμ) * (ε / C) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC)
    _ = ε := by field_simp [hC.ne']

/-- Single-agent controlled trajectory `k ↦ X_k` driven by flow `μ` and open-loop control `b`. -/
def mfState {M_A : ℝ} (μ : ℕ → WassersteinPProbability 2 (0 : H))
    (b : sys.AdmissibleControl M_A) : ∀ k : ℕ, SingleNoise H Ξ k → H
  | 0, w => w
  | k + 1, p => sys.f k (mfState μ b k p.1) (b.act k p.1) (μ k) p.2

lemma measurable_mfState {M_A : ℝ} (μ : ℕ → WassersteinPProbability 2 (0 : H))
    (b : sys.AdmissibleControl M_A) : ∀ k ≤ sys.T, Measurable (sys.mfState μ b k)
  | 0, _ => measurable_id
  | k + 1, hk => by
    have ih := measurable_mfState μ b k (Nat.le_of_succ_le hk)
    have hcomp : Measurable (fun p : SingleNoise H Ξ k × Ξ ↦
        ((sys.mfState μ b k p.1, b.act k p.1), p.2)) :=
      ((ih.comp measurable_fst).prodMk ((b.hMeas k (Nat.le_of_succ_le hk)).comp
        measurable_fst)).prodMk measurable_snd
    exact (sys.measurable_f_xa k (μ k)).comp hcomp

/-- Uniform `L²` moment upper bound for any admissible control against law flow `μ`. -/
noncomputable def mfMomBound (M_A : ℝ) (μ : ℕ → WassersteinPProbability 2 (0 : H)) : ℕ → ℝ
  | 0 => ∫ x : H, ‖x‖ ^ 2 ∂(sys.μ₀.toProbabilityMeasure : Measure H)
  | k + 1 =>
      let δ₀ := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
      4 * sys.Lx ^ 2 * mfMomBound M_A μ k + 4 * sys.La ^ 2 * M_A +
        4 * sys.Lμ ^ 2 * dist (μ k) δ₀ ^ 2 +
        4 * ∫ ξ : Ξ, ‖sys.f k 0 sys.a₀ δ₀ ξ‖ ^ 2 ∂sys.ν

lemma integrable_mfState_sq_and_le {M_A : ℝ} (μ : ℕ → WassersteinPProbability 2 (0 : H))
    (b : sys.AdmissibleControl M_A) :
    ∀ k ≤ sys.T,
      Integrable (fun w ↦ ‖sys.mfState μ b k w‖ ^ 2) (singleNoiseMeas sys.ν sys.μ₀ k) ∧
        (∫ w, ‖sys.mfState μ b k w‖ ^ 2 ∂singleNoiseMeas sys.ν sys.μ₀ k) ≤
          sys.mfMomBound M_A μ k
  | 0, _ => by
      have h0 : Integrable (fun x : H ↦ ‖x‖ ^ 2) (sys.μ₀.toProbabilityMeasure : Measure H) := by
        simpa only [dist_zero_right] using
          OptimizationDynamics.Transport.integrable_dist_sq_of_w2 sys.μ₀
      exact ⟨h0, le_rfl⟩
  | k + 1, hk => by
      have hk' : k ≤ sys.T := Nat.le_of_succ_le hk
      obtain ⟨ih_int, ih_le⟩ := integrable_mfState_sq_and_le μ b k hk'
      let δ₀ := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
      let P0 := singleNoiseMeas sys.ν sys.μ₀ k
      let P1 := singleNoiseMeas sys.ν sys.μ₀ (k + 1)
      have hfst : P1.map Prod.fst = P0 := Measure.fst_prod
      have hsnd : P1.map Prod.snd = sys.ν := Measure.snd_prod
      have hP1 : IsProbabilityMeasure P1 := instIsProbabilityMeasureSingleNoise sys.ν sys.μ₀ (k + 1)
      have hx_lift : Integrable (fun p : SingleNoise H Ξ k × Ξ ↦
          ‖sys.mfState μ b k p.1‖ ^ 2) P1 :=
        (integrable_map_measure
          ((sys.measurable_mfState μ b k hk').norm.pow_const 2).aestronglyMeasurable
          (measurable_fst : Measurable (Prod.fst : SingleNoise H Ξ (k + 1) →
            SingleNoise H Ξ k)).aemeasurable).mp (hfst.symm ▸ ih_int)
      have ha_lift : Integrable (fun p : SingleNoise H Ξ k × Ξ ↦
          dist (b.act k p.1) sys.a₀ ^ 2) P1 :=
        (integrable_map_measure
          (((b.hMeas k hk').dist measurable_const).pow_const 2).aestronglyMeasurable
          (measurable_fst : Measurable (Prod.fst : SingleNoise H Ξ (k + 1) →
            SingleNoise H Ξ k)).aemeasurable).mp (hfst.symm ▸ (b.hInt k hk'))
      have hξ_lift : Integrable (fun p : SingleNoise H Ξ k × Ξ ↦
          ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2) P1 :=
        (integrable_map_measure
          ((sys.hf_meas k 0 sys.a₀ δ₀).norm.pow_const 2).aestronglyMeasurable
          (measurable_snd : Measurable (Prod.snd : SingleNoise H Ξ (k + 1) →
            Ξ)).aemeasurable).mp (hsnd.symm ▸ (sys.hf_mom k))
      have hx_eq : (∫ p : SingleNoise H Ξ k × Ξ, ‖sys.mfState μ b k p.1‖ ^ 2 ∂P1) =
          ∫ w, ‖sys.mfState μ b k w‖ ^ 2 ∂P0 := by
        have him := integral_map (μ := P1)
          (φ := (Prod.fst : SingleNoise H Ξ (k + 1) → SingleNoise H Ξ k))
          measurable_fst.aemeasurable
          ((sys.measurable_mfState μ b k hk').norm.pow_const 2).aestronglyMeasurable
        rw [hfst] at him; exact him.symm
      have ha_eq : (∫ p : SingleNoise H Ξ k × Ξ, dist (b.act k p.1) sys.a₀ ^ 2 ∂P1) =
          ∫ w, dist (b.act k w) sys.a₀ ^ 2 ∂P0 := by
        have him := integral_map (μ := P1)
          (φ := (Prod.fst : SingleNoise H Ξ (k + 1) → SingleNoise H Ξ k))
          measurable_fst.aemeasurable
          (((b.hMeas k hk').dist (measurable_const : Measurable fun _ ↦ sys.a₀)).pow_const
            2).aestronglyMeasurable
        rw [hfst] at him; exact him.symm
      have hξ_eq : (∫ p : SingleNoise H Ξ k × Ξ, ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2 ∂P1) =
          ∫ ξ, ‖sys.f k 0 sys.a₀ δ₀ ξ‖ ^ 2 ∂sys.ν := by
        have him := integral_map (μ := P1)
          (φ := (Prod.snd : SingleNoise H Ξ (k + 1) → Ξ))
          measurable_snd.aemeasurable
          ((sys.hf_meas k 0 sys.a₀ δ₀).norm.pow_const 2).aestronglyMeasurable
        rw [hsnd] at him; exact him.symm
      have hpw (p : SingleNoise H Ξ k × Ξ) :
          ‖sys.mfState μ b (k + 1) p‖ ^ 2 ≤
            4 * sys.Lx ^ 2 * ‖sys.mfState μ b k p.1‖ ^ 2 +
            4 * sys.La ^ 2 * dist (b.act k p.1) sys.a₀ ^ 2 +
            4 * sys.Lμ ^ 2 * dist (μ k) δ₀ ^ 2 +
            4 * ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2 := by
        have htri : ‖sys.f k (sys.mfState μ b k p.1) (b.act k p.1) (μ k) p.2‖ ≤
            sys.Lx * ‖sys.mfState μ b k p.1‖ + sys.La * dist (b.act k p.1) sys.a₀ +
              sys.Lμ * dist (μ k) δ₀ + ‖sys.f k 0 sys.a₀ δ₀ p.2‖ := by
          have h1 := sys.hf_lip k (sys.mfState μ b k p.1) 0 (b.act k p.1) sys.a₀ (μ k) δ₀ p.2
          rw [sub_zero] at h1
          calc ‖sys.f k (sys.mfState μ b k p.1) (b.act k p.1) (μ k) p.2‖
              ≤ ‖sys.f k (sys.mfState μ b k p.1) (b.act k p.1) (μ k) p.2 -
                  sys.f k 0 sys.a₀ δ₀ p.2‖ + ‖sys.f k 0 sys.a₀ δ₀ p.2‖ :=
                norm_le_norm_sub_add _ _
            _ ≤ _ := by linarith
        have hsq4 (x₁ x₂ x₃ x₄ : ℝ) :
            (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
          nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
            sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]
        calc ‖sys.mfState μ b (k + 1) p‖ ^ 2
            ≤ (sys.Lx * ‖sys.mfState μ b k p.1‖ + sys.La * dist (b.act k p.1) sys.a₀ +
                sys.Lμ * dist (μ k) δ₀ + ‖sys.f k 0 sys.a₀ δ₀ p.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ 4 * ((sys.Lx * ‖sys.mfState μ b k p.1‖) ^ 2 +
                (sys.La * dist (b.act k p.1) sys.a₀) ^ 2 +
                (sys.Lμ * dist (μ k) δ₀) ^ 2 + ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2) := hsq4 _ _ _ _
          _ = _ := by ring
      have hdom : Integrable (fun p : SingleNoise H Ξ k × Ξ ↦
          4 * sys.Lx ^ 2 * ‖sys.mfState μ b k p.1‖ ^ 2 +
          4 * sys.La ^ 2 * dist (b.act k p.1) sys.a₀ ^ 2 +
          4 * sys.Lμ ^ 2 * dist (μ k) δ₀ ^ 2 +
          4 * ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2) P1 :=
        (((hx_lift.const_mul _).add (ha_lift.const_mul _)).add (integrable_const _)).add
          (hξ_lift.const_mul _)
      have hint_succ : Integrable (fun p : SingleNoise H Ξ k × Ξ ↦
          ‖sys.mfState μ b (k + 1) p‖ ^ 2) P1 := by
        refine hdom.mono' ((sys.measurable_mfState μ b (k + 1) hk).norm.pow_const
            2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpw p
      refine ⟨hint_succ, ?_⟩
      calc ∫ p : SingleNoise H Ξ k × Ξ, ‖sys.mfState μ b (k + 1) p‖ ^ 2 ∂P1
          ≤ ∫ p : SingleNoise H Ξ k × Ξ,
              (4 * sys.Lx ^ 2 * ‖sys.mfState μ b k p.1‖ ^ 2 +
              4 * sys.La ^ 2 * dist (b.act k p.1) sys.a₀ ^ 2 +
              4 * sys.Lμ ^ 2 * dist (μ k) δ₀ ^ 2 +
              4 * ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2) ∂P1 := integral_mono hint_succ hdom hpw
        _ = 4 * sys.Lx ^ 2 * ∫ w, ‖sys.mfState μ b k w‖ ^ 2 ∂P0 +
            4 * sys.La ^ 2 * ∫ w, dist (b.act k w) sys.a₀ ^ 2 ∂P0 +
            4 * sys.Lμ ^ 2 * dist (μ k) δ₀ ^ 2 +
            4 * ∫ ξ, ‖sys.f k 0 sys.a₀ δ₀ ξ‖ ^ 2 ∂sys.ν := by
            rw [integral_add
                  (f := fun p : SingleNoise H Ξ k × Ξ ↦
                    4 * sys.Lx ^ 2 * ‖sys.mfState μ b k p.1‖ ^ 2 +
                    4 * sys.La ^ 2 * dist (b.act k p.1) sys.a₀ ^ 2 +
                    4 * sys.Lμ ^ 2 * dist (μ k) δ₀ ^ 2)
                  (g := fun p : SingleNoise H Ξ k × Ξ ↦ 4 * ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2)
                  (((hx_lift.const_mul _).add (ha_lift.const_mul _)).add (integrable_const _))
                  (hξ_lift.const_mul _),
                integral_add
                  (f := fun p : SingleNoise H Ξ k × Ξ ↦
                    4 * sys.Lx ^ 2 * ‖sys.mfState μ b k p.1‖ ^ 2 +
                    4 * sys.La ^ 2 * dist (b.act k p.1) sys.a₀ ^ 2)
                  (g := fun _ : SingleNoise H Ξ k × Ξ ↦ 4 * sys.Lμ ^ 2 * dist (μ k) δ₀ ^ 2)
                  ((hx_lift.const_mul _).add (ha_lift.const_mul _)) (integrable_const _),
                integral_add
                  (f := fun p : SingleNoise H Ξ k × Ξ ↦
                    4 * sys.Lx ^ 2 * ‖sys.mfState μ b k p.1‖ ^ 2)
                  (g := fun p : SingleNoise H Ξ k × Ξ ↦
                    4 * sys.La ^ 2 * dist (b.act k p.1) sys.a₀ ^ 2)
                  (hx_lift.const_mul _) (ha_lift.const_mul _),
                integral_const_mul, integral_const_mul,
                integral_const_mul (4 : ℝ) (fun p : SingleNoise H Ξ k × Ξ ↦
                  ‖sys.f k 0 sys.a₀ δ₀ p.2‖ ^ 2),
                integral_const, smul_eq_mul,
                show P1.real Set.univ = 1 from by simp [Measure.real],
                one_mul, hx_eq, ha_eq, hξ_eq]
        _ ≤ sys.mfMomBound M_A μ (k + 1) := by
            dsimp only [mfMomBound]
            gcongr
            exact b.hBound k hk'

/-- Single-agent total cost `J_MF(b, μ)` for admissible open-loop strategy `b` against `μ`. -/
noncomputable def mfLoss {M_A : ℝ} (μ : ℕ → WassersteinPProbability 2 (0 : H))
    (b : sys.AdmissibleControl M_A) : ℝ :=
  ∑ k ∈ Finset.range (sys.T + 1),
    ∫ w : SingleNoise H Ξ k, sys.cost k (sys.mfState μ b k w) (b.act k w) (μ k)
      ∂singleNoiseMeas sys.ν sys.μ₀ k

/-- Coupled `N`-player trajectory `k ↦ (X^0_k, ..., X^{N-1}_k)` under open-loop profile `π`. -/
noncomputable def dynState {N : ℕ} [NeZero N] {M_A : ℝ} :
    ∀ k : ℕ, OptimizationDynamics.Transport.NoiseSpace H Ξ N k →
      (Fin N → sys.AdmissibleControl M_A) → (Fin N → H)
  | 0, x, _ => x
  | k + 1, p, π => fun j ↦
      sys.f k (dynState k p.1 π j) ((π j).act k (projNoise H Ξ j k p.1))
        (OptimizationDynamics.Transport.empiricalW2 (0 : H) (dynState k p.1 π)) (p.2 j)

lemma measurable_dynState {N : ℕ} [NeZero N] {M_A : ℝ}
    (π : Fin N → sys.AdmissibleControl M_A) :
    ∀ k ≤ sys.T, Measurable (fun ω ↦ sys.dynState k ω π)
  | 0, _ => measurable_id
  | k + 1, hk => by
    have hk' := Nat.le_of_succ_le hk
    have ih := measurable_dynState π k hk'
    rw [measurable_pi_iff]
    intro j
    have hcomp : Measurable (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ N k ×
          (Fin N → Ξ) ↦
        (((sys.dynState k p.1 π j, sys.dynState k p.1 π),
          (π j).act k (projNoise H Ξ j k p.1)), p.2 j)) :=
      ((((measurable_pi_apply j |>.comp (ih.comp measurable_fst)).prodMk
          (ih.comp measurable_fst)).prodMk
        (((π j).hMeas k hk').comp ((measurable_projNoise H Ξ j k).comp measurable_fst))).prodMk
        (measurable_pi_apply j |>.comp measurable_snd))
    exact (sys.measurable_f_x_vec_a k).comp hcomp

lemma integrable_dynState_sq {N : ℕ} [NeZero N] {M_A : ℝ}
    (π : Fin N → sys.AdmissibleControl M_A) :
    ∀ k ≤ sys.T, ∀ j : Fin N,
      Integrable (fun ω ↦ ‖sys.dynState k ω π j‖ ^ 2)
        (OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ N k)
  | 0, _, j => by
      have h0 : Integrable (fun x : H ↦ ‖x‖ ^ 2) (sys.μ₀.toProbabilityMeasure : Measure H) := by
        simpa only [dist_zero_right] using
          OptimizationDynamics.Transport.integrable_dist_sq_of_w2 sys.μ₀
      have hm := (measurePreserving_eval
        (fun _ : Fin N ↦ (sys.μ₀.toProbabilityMeasure : Measure H)) j).map_eq
      change Integrable (fun x : Fin N → H ↦ ‖x j‖ ^ 2)
        (Measure.pi fun _ : Fin N ↦ (sys.μ₀.toProbabilityMeasure : Measure H))
      exact (integrable_map_measure
        (by fun_prop : Measurable fun y : H ↦ ‖y‖ ^ 2).aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp (hm.symm ▸ h0)
  | k + 1, hk, j => by
      have hk' := Nat.le_of_succ_le hk
      let δ₀ := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
      let PN := OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ N k
      let PN1 := OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ N (k + 1)
      have ih (m : Fin N) : Integrable (fun ω ↦ ‖sys.dynState k ω π m‖ ^ 2) PN :=
        integrable_dynState_sq π k hk' m
      have hfst : PN1.map Prod.fst = PN := Measure.fst_prod
      have ih_lift (m : Fin N) :
          Integrable (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ N (k + 1) ↦
            ‖sys.dynState k p.1 π m‖ ^ 2) PN1 :=
        (integrable_map_measure
          (((measurable_pi_apply m).comp (sys.measurable_dynState π k hk')).norm.pow_const
            2).aestronglyMeasurable
          measurable_fst.aemeasurable).mp (hfst.symm ▸ ih m)
      have ha_lift :
          Integrable (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ N (k + 1) ↦
            dist ((π j).act k (projNoise H Ξ j k p.1)) sys.a₀ ^ 2) PN1 := by
        have hproj : PN1.map (fun p ↦ projNoise H Ξ j k p.1) = singleNoiseMeas sys.ν sys.μ₀ k := by
          have hc : (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ N (k + 1) ↦
              projNoise H Ξ j k p.1) = projNoise H Ξ j k ∘ Prod.fst := rfl
          rw [hc, ← Measure.map_map (measurable_projNoise H Ξ j k) measurable_fst, hfst,
            map_projNoise_eval]
        exact (integrable_map_measure
          ((((π j).hMeas k hk').dist measurable_const).pow_const 2).aestronglyMeasurable
          ((measurable_projNoise H Ξ j k).comp measurable_fst).aemeasurable).mp
          (hproj.symm ▸ ((π j).hInt k hk'))
      have hP_snd : PN1.map (fun p ↦ p.2 j) = sys.ν := by
        have hev := (measurePreserving_eval (fun _ : Fin N ↦ sys.ν) j).map_eq
        change PN1.map (Function.eval j ∘ Prod.snd) = sys.ν
        have hsnd : PN1.map Prod.snd = Measure.pi fun _ : Fin N ↦ sys.ν := Measure.snd_prod
        rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, hsnd, hev]
      have hmom_lift :
          Integrable (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ N (k + 1) ↦
            ‖sys.f k 0 sys.a₀ δ₀ (p.2 j)‖ ^ 2) PN1 :=
        (integrable_map_measure
          ((sys.hf_meas k 0 sys.a₀ δ₀).norm.pow_const 2).aestronglyMeasurable
          ((measurable_pi_apply j).comp measurable_snd).aemeasurable).mp
          (hP_snd.symm ▸ (sys.hf_mom k))
      have hemp_sq (p : OptimizationDynamics.Transport.NoiseSpace H Ξ N (k + 1)) :
          dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k p.1 π)) δ₀ ^ 2 ≤
            (N : ℝ)⁻¹ * ∑ m : Fin N, ‖sys.dynState k p.1 π m‖ ^ 2 := by
        have hdir :
            OptimizationDynamics.Transport.empiricalW2 (0 : H) (fun _ : Fin N ↦ (0 : H)) = δ₀ := by
          apply WassersteinPProbability.ext; apply ProbabilityMeasure.toMeasure_injective
          ext s hs
          rw [OptimizationDynamics.Transport.empiricalW2_toProbabilityMeasure,
            OptimizationDynamics.Transport.empiricalMeasure_apply _ hs]
          change _ = (Measure.dirac (0 : H) : Measure H) s
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs]
          by_cases h0 : (0 : H) ∈ s
          · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
            rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
              inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
          · simp only [Set.indicator_of_notMem h0, mul_zero]
        have h1 := OptimizationDynamics.Transport.empiricalW2_dist_sq_le_avg (0 : H)
          (sys.dynState k p.1 π) (fun _ ↦ 0)
        rw [hdir] at h1
        simpa only [dist_zero_right] using h1
      have hdom : Integrable (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ N (k + 1) ↦
          4 * sys.Lx ^ 2 * ‖sys.dynState k p.1 π j‖ ^ 2 +
          4 * sys.La ^ 2 * dist ((π j).act k (projNoise H Ξ j k p.1)) sys.a₀ ^ 2 +
          4 * sys.Lμ ^ 2 * ((N : ℝ)⁻¹ * ∑ m : Fin N, ‖sys.dynState k p.1 π m‖ ^ 2) +
          4 * ‖sys.f k 0 sys.a₀ δ₀ (p.2 j)‖ ^ 2) PN1 :=
        (((ih_lift j |>.const_mul _).add (ha_lift.const_mul _)).add
          (((integrable_finsetSum _ fun m _ ↦ ih_lift m).const_mul _).const_mul _)).add
          (hmom_lift.const_mul _)
      refine hdom.mono' (((measurable_pi_apply j |>.comp
          (sys.measurable_dynState π (k + 1) hk)).norm.pow_const 2)).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖sys.dynState (k + 1) p π j‖ ≤
          sys.Lx * ‖sys.dynState k p.1 π j‖ +
          sys.La * dist ((π j).act k (projNoise H Ξ j k p.1)) sys.a₀ +
          sys.Lμ * dist (OptimizationDynamics.Transport.empiricalW2 (0 : H)
            (sys.dynState k p.1 π)) δ₀ +
          ‖sys.f k 0 sys.a₀ δ₀ (p.2 j)‖ := by
        have h1 := sys.hf_lip k (sys.dynState k p.1 π j) 0
          ((π j).act k (projNoise H Ξ j k p.1)) sys.a₀
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k p.1 π)) δ₀ (p.2 j)
        rw [sub_zero] at h1
        change ‖sys.f k (sys.dynState k p.1 π j) ((π j).act k (projNoise H Ξ j k p.1))
            (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k p.1 π)) (p.2 j)‖ ≤ _
        calc ‖sys.f k _ _ _ _‖
            ≤ ‖sys.f k _ _ _ _ - sys.f k 0 sys.a₀ δ₀ (p.2 j)‖ +
                ‖sys.f k 0 sys.a₀ δ₀ (p.2 j)‖ := norm_le_norm_sub_add _ _
          _ ≤ _ := by linarith
      have hsq4 (x₁ x₂ x₃ x₄ : ℝ) :
          (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
        nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
          sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]
      have hpw := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hle := hpw.trans (hsq4 _ _ _ _)
      have hμ2 : 4 * (sys.Lμ * dist (OptimizationDynamics.Transport.empiricalW2 (0 : H)
            (sys.dynState k p.1 π)) δ₀) ^ 2 ≤
          4 * sys.Lμ ^ 2 * ((N : ℝ)⁻¹ * ∑ m : Fin N, ‖sys.dynState k p.1 π m‖ ^ 2) := by
        rw [mul_pow, ← mul_assoc]
        gcongr
        exact hemp_sq p
      linarith [show 4 * ((sys.Lx * ‖sys.dynState k p.1 π j‖) ^ 2 +
          (sys.La * dist ((π j).act k (projNoise H Ξ j k p.1)) sys.a₀) ^ 2 +
          (sys.Lμ * dist (OptimizationDynamics.Transport.empiricalW2 (0 : H)
            (sys.dynState k p.1 π)) δ₀) ^ 2 + ‖sys.f k 0 sys.a₀ δ₀ (p.2 j)‖ ^ 2) =
          4 * sys.Lx ^ 2 * ‖sys.dynState k p.1 π j‖ ^ 2 +
          4 * sys.La ^ 2 * dist ((π j).act k (projNoise H Ξ j k p.1)) sys.a₀ ^ 2 +
          4 * (sys.Lμ * dist (OptimizationDynamics.Transport.empiricalW2 (0 : H)
            (sys.dynState k p.1 π)) δ₀) ^ 2 +
          4 * ‖sys.f k 0 sys.a₀ δ₀ (p.2 j)‖ ^ 2 from by ring]

/-- The `N`-player symmetric finite-horizon mean-field game associated with `sys`. -/
noncomputable def mfgGame (N : ℕ) [NeZero N] (M_A : ℝ) :
    Game (Fin N) (fun _ ↦ sys.AdmissibleControl M_A) where
  strategies _ := Set.univ
  loss i π :=
    ∑ k ∈ Finset.range (sys.T + 1),
      ∫ ω : OptimizationDynamics.Transport.NoiseSpace H Ξ N k,
        sys.cost k (sys.dynState k ω π i) ((π i).act k (projNoise H Ξ i k ω))
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π))
        ∂OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ N k

/-- Mean-field equilibrium consistency + single-agent optimality over admissible controls. -/
def IsMFE {M_A : ℝ} (αStar : sys.AdmissibleControl M_A)
    (μStar : ℕ → WassersteinPProbability 2 (0 : H)) : Prop :=
  (∀ k ≤ sys.T,
    ((μStar k).toProbabilityMeasure : Measure H) =
      (singleNoiseMeas sys.ν sys.μ₀ k).map (sys.mfState μStar αStar k)) ∧
  (∀ β : sys.AdmissibleControl M_A, sys.mfLoss μStar αStar ≤ sys.mfLoss μStar β)

private lemma integrable_mfState_diff_sq {M_A : ℝ}
    (μStar : ℕ → WassersteinPProbability 2 (0 : H))
    (αStar β : sys.AdmissibleControl M_A) (k : ℕ) (hk : k ≤ sys.T) :
    Integrable (fun w : SingleNoise H Ξ k ↦
      ‖sys.mfState μStar β k w - sys.mfState μStar αStar k w‖ ^ 2)
      (singleNoiseMeas sys.ν sys.μ₀ k) ∧
      (∫ w, ‖sys.mfState μStar β k w - sys.mfState μStar αStar k w‖ ^ 2
        ∂singleNoiseMeas sys.ν sys.μ₀ k) ≤
        2 * sys.mfMomBound M_A μStar k + 2 * sys.mfMomBound M_A μStar k := by
  obtain ⟨h1, hb1⟩ := sys.integrable_mfState_sq_and_le μStar β k hk
  obtain ⟨h2, hb2⟩ := sys.integrable_mfState_sq_and_le μStar αStar k hk
  have hint : Integrable (fun w : SingleNoise H Ξ k ↦
      ‖sys.mfState μStar β k w - sys.mfState μStar αStar k w‖ ^ 2)
      (singleNoiseMeas sys.ν sys.μ₀ k) := by
    refine (h1.add h2 |>.const_mul 2).mono'
      (((sys.measurable_mfState μStar β k hk).sub
        (sys.measurable_mfState μStar αStar k hk)).norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri := norm_sub_le (sys.mfState μStar β k w) (sys.mfState μStar αStar k w)
    nlinarith [sq_nonneg (‖sys.mfState μStar β k w‖ - ‖sys.mfState μStar αStar k w‖),
      pow_le_pow_left₀ (norm_nonneg _) htri 2]
  refine ⟨hint, ?_⟩
  have hle : (∫ w, ‖sys.mfState μStar β k w - sys.mfState μStar αStar k w‖ ^ 2
      ∂singleNoiseMeas sys.ν sys.μ₀ k) ≤
      2 * (∫ w, ‖sys.mfState μStar β k w‖ ^ 2 ∂singleNoiseMeas sys.ν sys.μ₀ k) +
        2 * (∫ w, ‖sys.mfState μStar αStar k w‖ ^ 2 ∂singleNoiseMeas sys.ν sys.μ₀ k) := by
    calc ∫ w, ‖sys.mfState μStar β k w - sys.mfState μStar αStar k w‖ ^ 2
          ∂singleNoiseMeas sys.ν sys.μ₀ k
        ≤ ∫ w, (2 * ‖sys.mfState μStar β k w‖ ^ 2 + 2 * ‖sys.mfState μStar αStar k w‖ ^ 2)
            ∂singleNoiseMeas sys.ν sys.μ₀ k :=
          integral_mono hint ((h1.const_mul 2).add (h2.const_mul 2)) fun w ↦ by
            have htri := norm_sub_le (sys.mfState μStar β k w) (sys.mfState μStar αStar k w)
            nlinarith [sq_nonneg (‖sys.mfState μStar β k w‖ - ‖sys.mfState μStar αStar k w‖),
              pow_le_pow_left₀ (norm_nonneg _) htri 2]
      _ = _ := by
          rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
            integral_const_mul]
  exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
    (mul_le_mul_of_nonneg_left hb2 (by norm_num)))

private noncomputable def seqErrRec (Lx Lμ : ℝ) (upd emp : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (Lx + Lμ) * seqErrRec Lx Lμ upd emp k + Lμ * upd k + Lμ * emp k

/-- **Approximate Nash equilibrium (`ε_N`-Nash) for dynamic Hilbert mean-field games (`20.19`)**:
for any discrete-time finite-horizon controlled symmetric mean-field game `sys` on a separable
Hilbert space `H` and second-countable metric control space `A`, any `L²`-bounded mean-field
equilibrium `(αStar, μStar)` yields an explicit sequence `ε : ℕ → ℝ` with `ε n → 0` such that
`(fun _ ↦ αStar)` is an `(ε n)`-Nash equilibrium (`Game.IsApproxNashEquilibrium`) of the
`(n + 1)`-player game against arbitrary unilateral `L²`-bounded deviations.

This formalization differs from [carmonadelarue2018] by establishing `ε_N`-Nash optimality
over open-loop `L²`-bounded strategies on separable Hilbert state spaces via an asymmetric
one-player Sznitman coupling (`empiricalW2_update_dist_sq_le`) and general empirical `W₂`
convergence (`empirical_wassersteinTwo_sq_convergence`). -/
@[main_result, cite carmonadelarue2018
  "Vol. I, Theorem 6.1 (Approximate Nash equilibrium for finite-player MFG)"
  (relation := adapted)]
theorem hilbert_mfg_approx_nash {M_A : ℝ} (_hMA : 0 ≤ M_A)
    (αStar : sys.AdmissibleControl M_A) (μStar : ℕ → WassersteinPProbability 2 (0 : H))
    (hMFE : sys.IsMFE αStar μStar) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, (sys.mfgGame (n + 1) M_A).IsApproxNashEquilibrium (ε n) (fun _ ↦ αStar) := by
  let empErr (n k : ℕ) : ℝ :=
    Real.sqrt (∫ x : Fin (n + 1) → H,
      dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) x) (μStar k) ^ 2
        ∂Measure.pi fun _ : Fin (n + 1) ↦ ((μStar k).toProbabilityMeasure : Measure H))
  let updErr (n k : ℕ) : ℝ :=
    Real.sqrt ((n + 1 : ℝ)⁻¹ * (4 * sys.mfMomBound M_A μStar k))
  let seqErr (n k : ℕ) : ℝ := seqErrRec sys.Lx sys.Lμ (updErr n) (empErr n) k
  have hemp_tendsto (k : ℕ) : Tendsto (fun n ↦ empErr n k) atTop (𝓝 0) := by
    have ht := OptimizationDynamics.Transport.empirical_wassersteinTwo_sq_convergence
      (0 : H) (μStar k)
    simpa only [empErr, Real.sqrt_zero] using ht.sqrt
  have hupd_tendsto (k : ℕ) : Tendsto (fun n ↦ updErr n k) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hd : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * (4 * sys.mfMomBound M_A μStar k))
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hnat).mul tendsto_const_nhds
    simpa only [updErr, Real.sqrt_zero] using hd.sqrt
  have hseq_nn (n k : ℕ) : 0 ≤ seqErr n k := by
    induction k with
    | zero => simp [seqErr, seqErrRec]
    | succ k ih =>
        dsimp only [seqErr, seqErrRec] at ih ⊢
        exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg sys.hLx sys.hLμ) ih)
          (mul_nonneg sys.hLμ (Real.sqrt_nonneg _))) (mul_nonneg sys.hLμ (Real.sqrt_nonneg _))
  have hseq_tendsto (k : ℕ) : Tendsto (fun n ↦ seqErr n k) atTop (𝓝 0) := by
    induction k with
    | zero => simp [seqErr, seqErrRec]
    | succ k ih =>
        have h := (((tendsto_const_nhds (x := sys.Lx + sys.Lμ)).mul ih).add
          ((tendsto_const_nhds (x := sys.Lμ)).mul (hupd_tendsto k))).add
          ((tendsto_const_nhds (x := sys.Lμ)).mul (hemp_tendsto k))
        simpa [seqErr, seqErrRec] using h
  let stageErr (n k : ℕ) : ℝ :=
    (sys.cx + sys.cμ) * seqErr n k + sys.cμ * updErr n k + sys.cμ * empErr n k
  have hstage_tendsto (k : ℕ) : Tendsto (fun n ↦ stageErr n k) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := sys.cx + sys.cμ)).mul (hseq_tendsto k)).add
      ((tendsto_const_nhds (x := sys.cμ)).mul (hupd_tendsto k))).add
      ((tendsto_const_nhds (x := sys.cμ)).mul (hemp_tendsto k))
    simpa [stageErr] using h
  let εHalf (n : ℕ) : ℝ := ∑ k ∈ Finset.range (sys.T + 1), stageErr n k
  let ε (n : ℕ) : ℝ := 2 * εHalf n
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have hsum : Tendsto εHalf atTop (𝓝 0) := by
      have ht := tendsto_finsetSum (Finset.range (sys.T + 1)) fun k _ ↦ hstage_tendsto k
      simpa [εHalf] using ht
    simpa [ε] using tendsto_const_nhds.mul hsum
  refine ⟨ε, hε_tendsto, fun n ↦ ⟨fun _ _ ↦ Set.mem_univ _, fun i β _ ↦ ?_⟩⟩
  have hloss_bound (γ : sys.AdmissibleControl M_A) :
      |(sys.mfgGame (n + 1) M_A).loss i (Game.deviate (fun _ ↦ αStar) i γ) -
        sys.mfLoss μStar γ| ≤ εHalf n := by
    let π : Fin (n + 1) → sys.AdmissibleControl M_A := Function.update (fun _ ↦ αStar) i γ
    let Xbar (k : ℕ) (ω : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k)
        (j : Fin (n + 1)) : H :=
      sys.mfState μStar αStar k (projNoise H Ξ j k ω)
    let Yi (k : ℕ) (ω : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k) : H :=
      sys.mfState μStar γ k (projNoise H Ξ i k ω)
    let Z (k : ℕ) (ω : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k) :
        Fin (n + 1) → H :=
      Function.update (Xbar k ω) i (Yi k ω)
    have hXbar_meas (k : ℕ) (hk : k ≤ sys.T) : Measurable (Xbar k) :=
      measurable_pi_iff.mpr fun j ↦
        (sys.measurable_mfState μStar αStar k hk).comp (measurable_projNoise H Ξ j k)
    have hYi_meas (k : ℕ) (hk : k ≤ sys.T) : Measurable (Yi k) :=
      (sys.measurable_mfState μStar γ k hk).comp (measurable_projNoise H Ξ i k)
    have hZ_meas (k : ℕ) (hk : k ≤ sys.T) : Measurable (Z k) := by
      rw [measurable_pi_iff]
      intro j
      by_cases hij : j = i
      · subst hij; simpa [Z] using hYi_meas k hk
      · have heq : (fun ω ↦ Z k ω j) = fun ω ↦ Xbar k ω j := by
          funext ω; exact Function.update_of_ne hij _ _
        rw [heq]
        exact (measurable_pi_apply j).comp (hXbar_meas k hk)
    have hXbar_law (k : ℕ) (hk : k ≤ sys.T) :
        (OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k).map (Xbar k) =
          Measure.pi fun _ : Fin (n + 1) ↦ ((μStar k).toProbabilityMeasure : Measure H) := by
      let fPi : (Fin (n + 1) → SingleNoise H Ξ k) → (Fin (n + 1) → H) :=
        fun q j ↦ sys.mfState μStar αStar k (q j)
      have hfPi : Measurable fPi :=
        measurable_pi_iff.mpr fun j ↦
          (sys.measurable_mfState μStar αStar k hk).comp (measurable_pi_apply j)
      have hcomp : Xbar k = fPi ∘ (fun ω j ↦ projNoise H Ξ j k ω) := rfl
      rw [hcomp, ← Measure.map_map hfPi
          (measurable_pi_iff.mpr fun j ↦ measurable_projNoise H Ξ j k),
        map_projNoise_pi sys.ν sys.μ₀ (n + 1) k]
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      have hpre : fPi ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun j ↦ sys.mfState μStar αStar k ⁻¹' s j) := rfl
      rw [Measure.map_apply hfPi (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hMFE.1 k hk, Measure.map_apply (sys.measurable_mfState μStar αStar k hk) (hs j)]
    have hXbar_sq_int (k : ℕ) (hk : k ≤ sys.T) (j : Fin (n + 1)) :
        Integrable (fun ω ↦ ‖Xbar k ω j‖ ^ 2)
          (OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) := by
      have hm := map_projNoise_eval sys.ν sys.μ₀ j k
      exact (integrable_map_measure
        ((sys.measurable_mfState μStar αStar k hk).norm.pow_const 2).aestronglyMeasurable
        (measurable_projNoise H Ξ j k).aemeasurable).mp
        (hm.symm ▸ (sys.integrable_mfState_sq_and_le μStar αStar k hk).1)
    have hYi_sq_int (k : ℕ) (hk : k ≤ sys.T) :
        Integrable (fun ω ↦ ‖Yi k ω‖ ^ 2)
          (OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) := by
      have hm := map_projNoise_eval sys.ν sys.μ₀ i k
      exact (integrable_map_measure
        ((sys.measurable_mfState μStar γ k hk).norm.pow_const 2).aestronglyMeasurable
        (measurable_projNoise H Ξ i k).aemeasurable).mp
        (hm.symm ▸ (sys.integrable_mfState_sq_and_le μStar γ k hk).1)
    have hZ_sq_int (k : ℕ) (hk : k ≤ sys.T) (j : Fin (n + 1)) :
        Integrable (fun ω ↦ ‖Z k ω j‖ ^ 2)
          (OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) := by
      by_cases hij : j = i
      · subst hij; simpa [Z] using hYi_sq_int k hk
      · simpa [Z, Function.update_of_ne hij] using hXbar_sq_int k hk j
    have hdiff_int (k : ℕ) (hk : k ≤ sys.T) (j : Fin (n + 1)) :
        Integrable (fun ω ↦ ‖sys.dynState k ω π j - Z k ω j‖ ^ 2)
          (OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) := by
      refine ((sys.integrable_dynState_sq π k hk j).add (hZ_sq_int k hk j) |>.const_mul 2).mono'
        (((measurable_pi_apply j |>.comp (sys.measurable_dynState π k hk) |>.sub
          (measurable_pi_apply j |>.comp (hZ_meas k hk))).norm.pow_const 2)).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      have htri := norm_sub_le (sys.dynState k ω π j) (Z k ω j)
      nlinarith [sq_nonneg (‖sys.dynState k ω π j‖ - ‖Z k ω j‖),
        pow_le_pow_left₀ (norm_nonneg _) htri 2]
    have herr_ind (k : ℕ) (hk : k ≤ sys.T) :
        ∀ j : Fin (n + 1),
          Real.sqrt (∫ ω, ‖sys.dynState k ω π j - Z k ω j‖ ^ 2
            ∂OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) ≤ seqErr n k := by
      induction k with
      | zero =>
          intro j
          by_cases hij : j = i
          · subst hij
            simp [dynState, Z, Yi, mfState, projNoise, seqErr, seqErrRec]
          · simp [dynState, Z, Function.update_of_ne hij, Xbar, mfState, projNoise, seqErr,
              seqErrRec]
      | succ k ih =>
          have hk' := Nat.le_of_succ_le hk
          have ih' := ih hk'
          intro j
          let PN := OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k
          let PN1 := OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) (k + 1)
          have hfst : PN1.map Prod.fst = PN := Measure.fst_prod
          let Di : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) → ℝ := fun p ↦
            ‖sys.dynState k p.1 π j - Z k p.1 j‖
          let R : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) → ℝ := fun p ↦
            Real.sqrt ((n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), ‖sys.dynState k p.1 π m - Z k p.1 m‖ ^ 2)
          let U : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) → ℝ := fun p ↦
            Real.sqrt ((n + 1 : ℝ)⁻¹ * ‖Yi k p.1 - Xbar k p.1 i‖ ^ 2)
          let E : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) → ℝ := fun p ↦
            dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Xbar k p.1)) (μStar k)
          have hDi_meas : Measurable Di :=
            ((measurable_pi_apply j |>.comp ((sys.measurable_dynState π k hk').comp
              measurable_fst)).sub ((measurable_pi_apply j).comp ((hZ_meas k hk').comp
              measurable_fst))).norm
          have hR_meas : Measurable R :=
            ((Finset.measurable_sum _ fun m _ ↦
              ((measurable_pi_apply m |>.comp ((sys.measurable_dynState π k hk').comp
                measurable_fst)).sub ((measurable_pi_apply m).comp ((hZ_meas k hk').comp
                measurable_fst))).norm.pow_const 2).const_mul _).sqrt
          have hU_meas : Measurable U :=
            ((((hYi_meas k hk').comp measurable_fst).sub
              ((measurable_pi_apply i).comp
                ((hXbar_meas k hk').comp measurable_fst))).norm.pow_const 2 |>.const_mul _).sqrt
          have hE_meas : Measurable E :=
            (OptimizationDynamics.Transport.measurable_empiricalW2_dist (0 : H) (μStar k)).comp
              ((hXbar_meas k hk').comp measurable_fst)
          have hdiff_lift (m : Fin (n + 1)) :
              Integrable (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) ↦
                ‖sys.dynState k p.1 π m - Z k p.1 m‖ ^ 2) PN1 :=
            (integrable_map_measure
              (((measurable_pi_apply m |>.comp (sys.measurable_dynState π k hk')).sub
                ((measurable_pi_apply m).comp (hZ_meas k hk'))).norm.pow_const
                2).aestronglyMeasurable
              measurable_fst.aemeasurable).mp (hfst.symm ▸ hdiff_int k hk' m)
          have hdiff_exp_lift (m : Fin (n + 1)) :
              (∫ p, ‖sys.dynState k p.1 π m - Z k p.1 m‖ ^ 2 ∂PN1) =
                ∫ ω, ‖sys.dynState k ω π m - Z k ω m‖ ^ 2 ∂PN := by
            have him := integral_map (μ := PN1) (φ := Prod.fst) measurable_fst.aemeasurable
              (((measurable_pi_apply m |>.comp (sys.measurable_dynState π k hk')).sub
                ((measurable_pi_apply m).comp (hZ_meas k hk'))).norm.pow_const
                2).aestronglyMeasurable
            rw [hfst] at him; exact him.symm
          have hR_sq_int : Integrable (fun p ↦ R p ^ 2) PN1 := by
            have hsq : (fun p ↦ R p ^ 2) = fun p ↦
                (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), ‖sys.dynState k p.1 π m - Z k p.1 m‖ ^ 2 := by
              funext p
              exact Real.sq_sqrt (mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            rw [hsq]
            exact (integrable_finsetSum _ fun m _ ↦ hdiff_lift m).const_mul _
          have hR_exp : Real.sqrt (∫ p, R p ^ 2 ∂PN1) ≤ seqErr n k := by
            have hsq : (fun p ↦ R p ^ 2) = fun p ↦
                (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), ‖sys.dynState k p.1 π m - Z k p.1 m‖ ^ 2 := by
              funext p
              exact Real.sq_sqrt (mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            rw [hsq, integral_const_mul, integral_finsetSum _ fun m _ ↦ hdiff_lift m]
            simp_rw [hdiff_exp_lift]
            refine Real.sqrt_le_iff.mpr ⟨hseq_nn n k, ?_⟩
            have hNpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
            have hsum_le : ∑ m : Fin (n + 1),
                ∫ ω, ‖sys.dynState k ω π m - Z k ω m‖ ^ 2 ∂PN ≤
                ∑ _m : Fin (n + 1), seqErr n k ^ 2 := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (ih' m) 2
              rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
            calc (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), ∫ ω, ‖sys.dynState k ω π m - Z k ω m‖ ^ 2 ∂PN
                ≤ (n + 1 : ℝ)⁻¹ * ∑ _m : Fin (n + 1), seqErr n k ^ 2 := by gcongr
              _ = seqErr n k ^ 2 := by
                  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                    Nat.cast_add, Nat.cast_one]
                  field_simp [hNpos.ne']
          have hU_sq_int : Integrable (fun p ↦ U p ^ 2) PN1 := by
            have hsq : (fun p ↦ U p ^ 2) =
                fun p ↦ (n + 1 : ℝ)⁻¹ * ‖Yi k p.1 - Xbar k p.1 i‖ ^ 2 := by
              funext p; exact Real.sq_sqrt (mul_nonneg (by positivity) (sq_nonneg _))
            rw [hsq]
            have hproj : PN1.map (fun p ↦ projNoise H Ξ i k p.1) =
                singleNoiseMeas sys.ν sys.μ₀ k := by
              have hc : (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) ↦
                  projNoise H Ξ i k p.1) = projNoise H Ξ i k ∘ Prod.fst := rfl
              rw [hc, ← Measure.map_map (measurable_projNoise H Ξ i k) measurable_fst, hfst,
                map_projNoise_eval]
            have hint0 := (sys.integrable_mfState_diff_sq μStar αStar γ k hk').1
            have hint1 : Integrable
                (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) ↦
                  ‖Yi k p.1 - Xbar k p.1 i‖ ^ 2) PN1 :=
              (integrable_map_measure
                (((sys.measurable_mfState μStar γ k hk').sub
                  (sys.measurable_mfState μStar αStar k hk')).norm.pow_const 2).aestronglyMeasurable
                ((measurable_projNoise H Ξ i k).comp measurable_fst).aemeasurable).mp
                (hproj.symm ▸ hint0)
            exact hint1.const_mul _
          have hU_exp : Real.sqrt (∫ p, U p ^ 2 ∂PN1) ≤ updErr n k := by
            have hsq : (fun p ↦ U p ^ 2) =
                fun p ↦ (n + 1 : ℝ)⁻¹ * ‖Yi k p.1 - Xbar k p.1 i‖ ^ 2 := by
              funext p; exact Real.sq_sqrt (mul_nonneg (by positivity) (sq_nonneg _))
            have hproj : PN1.map (fun p ↦ projNoise H Ξ i k p.1) =
                singleNoiseMeas sys.ν sys.μ₀ k := by
              have hc : (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) ↦
                  projNoise H Ξ i k p.1) = projNoise H Ξ i k ∘ Prod.fst := rfl
              rw [hc, ← Measure.map_map (measurable_projNoise H Ξ i k) measurable_fst, hfst,
                map_projNoise_eval]
            have him := integral_map (μ := PN1) (φ := fun p ↦ projNoise H Ξ i k p.1)
              ((measurable_projNoise H Ξ i k).comp measurable_fst).aemeasurable
              (((sys.measurable_mfState μStar γ k hk').sub
                (sys.measurable_mfState μStar αStar k hk')).norm.pow_const
                2).aestronglyMeasurable
            rw [hproj] at him
            dsimp only [Pi.sub_apply] at him
            change (∫ w, ‖sys.mfState μStar γ k w - sys.mfState μStar αStar k w‖ ^ 2
              ∂singleNoiseMeas sys.ν sys.μ₀ k) =
              ∫ p, ‖Yi k p.1 - Xbar k p.1 i‖ ^ 2 ∂PN1 at him
            have hle := (sys.integrable_mfState_diff_sq μStar αStar γ k hk').2
            rw [hsq, integral_const_mul, ← him]
            refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
            linarith
          have hE_law : PN1.map (fun p ↦ Xbar k p.1) =
              Measure.pi fun _ : Fin (n + 1) ↦ ((μStar k).toProbabilityMeasure : Measure H) := by
            have hc : (fun p : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) ↦
                Xbar k p.1) = Xbar k ∘ Prod.fst := rfl
            rw [hc, ← Measure.map_map (hXbar_meas k hk') measurable_fst, hfst, hXbar_law k hk']
          have hE_sq_int : Integrable (fun p ↦ E p ^ 2) PN1 :=
            (integrable_map_measure
              ((OptimizationDynamics.Transport.measurable_empiricalW2_dist (0 : H)
                (μStar k)).pow_const 2).aestronglyMeasurable
              ((hXbar_meas k hk').comp measurable_fst).aemeasurable).mp
              (hE_law.symm ▸ integrable_prod_w2_dist_sq (μStar k) (n + 1))
          have hE_exp : Real.sqrt (∫ p, E p ^ 2 ∂PN1) = empErr n k := by
            congr 1
            have him := integral_map (μ := PN1) (φ := fun p ↦ Xbar k p.1)
              ((hXbar_meas k hk').comp measurable_fst).aemeasurable
              ((OptimizationDynamics.Transport.measurable_empiricalW2_dist (0 : H)
                (μStar k)).pow_const 2).aestronglyMeasurable
            rw [hE_law] at him; exact him.symm
          have hpw (p : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1)) :
              ‖sys.dynState (k + 1) p π j - Z (k + 1) p j‖ ≤
                sys.Lx * Di p + sys.Lμ * R p + sys.Lμ * U p + sys.Lμ * E p := by
            have hact : (π j).act k (projNoise H Ξ j k p.1) =
                (if j = i then γ else αStar).act k (projNoise H Ξ j k p.1) := by
              by_cases hij : j = i
              · subst hij; simp [π]
              · simp [π, hij]
            have hZf : Z (k + 1) p j =
                sys.f k (Z k p.1 j) ((π j).act k (projNoise H Ξ j k p.1)) (μStar k) (p.2 j) := by
              by_cases hij : j = i
              · subst hij; simp [Z, Yi, mfState, projNoise, π]
              · simp [Z, Function.update_of_ne hij, Xbar, mfState, projNoise, π]
            rw [hZf]
            change ‖sys.f k (sys.dynState k p.1 π j) ((π j).act k (projNoise H Ξ j k p.1))
                  (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k p.1 π))
                  (p.2 j) -
                sys.f k (Z k p.1 j) ((π j).act k (projNoise H Ξ j k p.1)) (μStar k) (p.2 j)‖ ≤ _
            have hlip := sys.hf_lip k (sys.dynState k p.1 π j) (Z k p.1 j)
              ((π j).act k (projNoise H Ξ j k p.1)) ((π j).act k (projNoise H Ξ j k p.1))
              (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k p.1 π))
              (μStar k) (p.2 j)
            simp only [dist_self, mul_zero, add_zero] at hlip
            have ht1 := dist_triangle
              (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k p.1 π))
              (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k p.1)) (μStar k)
            have ht2 := dist_triangle
              (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k p.1))
              (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Xbar k p.1)) (μStar k)
            have hR :
                dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k p.1 π))
                  (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k p.1)) ≤ R p := by
              have h1 := OptimizationDynamics.Transport.empiricalW2_dist_sq_le_avg (0 : H)
                (sys.dynState k p.1 π) (Z k p.1)
              simp_rw [dist_eq_norm] at h1
              push_cast at h1
              exact Real.le_sqrt_of_sq_le h1
            have hU : dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k p.1))
                (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Xbar k p.1)) ≤ U p := by
              have h1 := OptimizationDynamics.Transport.empiricalW2_update_dist_sq_le (0 : H)
                (Xbar k p.1) i (Yi k p.1)
              rw [dist_eq_norm] at h1
              push_cast at h1
              exact Real.le_sqrt_of_sq_le h1
            have hL := mul_le_mul_of_nonneg_left
              (ht1.trans (add_le_add hR (ht2.trans (add_le_add hU le_rfl)))) sys.hLμ
            linarith
          let A1 : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) → ℝ :=
            fun p ↦ sys.Lx * Di p + sys.Lμ * R p
          let A2 : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) (k + 1) → ℝ :=
            fun p ↦ sys.Lμ * U p + sys.Lμ * E p
          have hDi_lift : Integrable (fun p ↦ (sys.Lx * Di p) ^ 2) PN1 := by
            simpa only [mul_pow] using (hdiff_lift j).const_mul (sys.Lx ^ 2)
          have hR_lift : Integrable (fun p ↦ (sys.Lμ * R p) ^ 2) PN1 := by
            simpa only [mul_pow] using hR_sq_int.const_mul (sys.Lμ ^ 2)
          have hU_lift : Integrable (fun p ↦ (sys.Lμ * U p) ^ 2) PN1 := by
            simpa only [mul_pow] using hU_sq_int.const_mul (sys.Lμ ^ 2)
          have hE_lift : Integrable (fun p ↦ (sys.Lμ * E p) ^ 2) PN1 := by
            simpa only [mul_pow] using hE_sq_int.const_mul (sys.Lμ ^ 2)
          have hA1_int : Integrable (fun p ↦ A1 p ^ 2) PN1 := by
            refine (hDi_lift.add hR_lift |>.const_mul 2).mono'
              (((hDi_meas.const_mul _ |>.add (hR_meas.const_mul _)).pow_const
                2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (sys.Lx * Di p - sys.Lμ * R p)]
          have hA2_int : Integrable (fun p ↦ A2 p ^ 2) PN1 := by
            refine (hU_lift.add hE_lift |>.const_mul 2).mono'
              (((hU_meas.const_mul _ |>.add (hE_meas.const_mul _)).pow_const
                2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (sys.Lμ * U p - sys.Lμ * E p)]
          have hAll_int : Integrable (fun p ↦ (A1 p + A2 p) ^ 2) PN1 := by
            refine (hA1_int.add hA2_int |>.const_mul 2).mono'
              ((((hDi_meas.const_mul _ |>.add (hR_meas.const_mul _)).add
                (hU_meas.const_mul _ |>.add (hE_meas.const_mul _))).pow_const
                2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (A1 p - A2 p)]
          have hMink_all := OptimizationDynamics.Transport.sqrt_integral_add_sq_le PN1
            hA1_int hA2_int
            (OptimizationDynamics.Transport.integrable_mul_of_sq PN1
              ((hDi_meas.const_mul _).add (hR_meas.const_mul _)).aestronglyMeasurable
              ((hU_meas.const_mul _).add (hE_meas.const_mul _)).aestronglyMeasurable
              hA1_int hA2_int)
            (fun p ↦ add_nonneg (mul_nonneg sys.hLx (norm_nonneg _))
              (mul_nonneg sys.hLμ (Real.sqrt_nonneg _)))
            (fun p ↦ add_nonneg (mul_nonneg sys.hLμ (Real.sqrt_nonneg _))
              (mul_nonneg sys.hLμ dist_nonneg))
          have hMink1 := OptimizationDynamics.Transport.sqrt_integral_add_sq_le PN1
            hDi_lift hR_lift
            (OptimizationDynamics.Transport.integrable_mul_of_sq PN1
              (hDi_meas.const_mul _).aestronglyMeasurable
              (hR_meas.const_mul _).aestronglyMeasurable hDi_lift hR_lift)
            (fun p ↦ mul_nonneg sys.hLx (norm_nonneg _))
            (fun p ↦ mul_nonneg sys.hLμ (Real.sqrt_nonneg _))
          have hMink2 := OptimizationDynamics.Transport.sqrt_integral_add_sq_le PN1
            hU_lift hE_lift
            (OptimizationDynamics.Transport.integrable_mul_of_sq PN1
              (hU_meas.const_mul _).aestronglyMeasurable
              (hE_meas.const_mul _).aestronglyMeasurable hU_lift hE_lift)
            (fun p ↦ mul_nonneg sys.hLμ (Real.sqrt_nonneg _))
            (fun p ↦ mul_nonneg sys.hLμ dist_nonneg)
          have hmono : (∫ p, ‖sys.dynState (k + 1) p π j - Z (k + 1) p j‖ ^ 2 ∂PN1) ≤
              ∫ p, (A1 p + A2 p) ^ 2 ∂PN1 :=
            integral_mono (hdiff_int (k + 1) hk j) hAll_int fun p ↦
              pow_le_pow_left₀ (norm_nonneg _) ((hpw p).trans_eq (by dsimp only [A1, A2]; ring)) 2
          have hs_Di : Real.sqrt (∫ p, (sys.Lx * Di p) ^ 2 ∂PN1) ≤ sys.Lx * seqErr n k := by
            have h1 : (∫ p, (sys.Lx * Di p) ^ 2 ∂PN1) =
                sys.Lx ^ 2 * ∫ ω, ‖sys.dynState k ω π j - Z k ω j‖ ^ 2 ∂PN := by
              simp_rw [Di, mul_pow, integral_const_mul, hdiff_exp_lift j]
            rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq sys.hLx]
            exact mul_le_mul_of_nonneg_left (ih' j) sys.hLx
          have hs_R : Real.sqrt (∫ p, (sys.Lμ * R p) ^ 2 ∂PN1) ≤ sys.Lμ * seqErr n k := by
            have h1 : (∫ p, (sys.Lμ * R p) ^ 2 ∂PN1) = sys.Lμ ^ 2 * ∫ p, R p ^ 2 ∂PN1 := by
              simp_rw [mul_pow, integral_const_mul]
            rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq sys.hLμ]
            exact mul_le_mul_of_nonneg_left hR_exp sys.hLμ
          have hs_U : Real.sqrt (∫ p, (sys.Lμ * U p) ^ 2 ∂PN1) ≤ sys.Lμ * updErr n k := by
            have h1 : (∫ p, (sys.Lμ * U p) ^ 2 ∂PN1) = sys.Lμ ^ 2 * ∫ p, U p ^ 2 ∂PN1 := by
              simp_rw [mul_pow, integral_const_mul]
            rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq sys.hLμ]
            exact mul_le_mul_of_nonneg_left hU_exp sys.hLμ
          have hs_E : Real.sqrt (∫ p, (sys.Lμ * E p) ^ 2 ∂PN1) = sys.Lμ * empErr n k := by
            have h1 : (∫ p, (sys.Lμ * E p) ^ 2 ∂PN1) = sys.Lμ ^ 2 * ∫ p, E p ^ 2 ∂PN1 := by
              simp_rw [mul_pow, integral_const_mul]
            rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq sys.hLμ, hE_exp]
          calc Real.sqrt (∫ p, ‖sys.dynState (k + 1) p π j - Z (k + 1) p j‖ ^ 2 ∂PN1)
              ≤ Real.sqrt (∫ p, (A1 p + A2 p) ^ 2 ∂PN1) := Real.sqrt_le_sqrt hmono
            _ ≤ Real.sqrt (∫ p, A1 p ^ 2 ∂PN1) + Real.sqrt (∫ p, A2 p ^ 2 ∂PN1) := hMink_all
            _ ≤ (Real.sqrt (∫ p, (sys.Lx * Di p) ^ 2 ∂PN1) +
                  Real.sqrt (∫ p, (sys.Lμ * R p) ^ 2 ∂PN1)) +
                (Real.sqrt (∫ p, (sys.Lμ * U p) ^ 2 ∂PN1) +
                  Real.sqrt (∫ p, (sys.Lμ * E p) ^ 2 ∂PN1)) := add_le_add hMink1 hMink2
            _ ≤ (sys.Lx * seqErr n k + sys.Lμ * seqErr n k) +
                  (sys.Lμ * updErr n k + sys.Lμ * empErr n k) :=
                add_le_add (add_le_add hs_Di hs_R) (add_le_add hs_U hs_E.le)
            _ = seqErr n (k + 1) := by dsimp only [seqErr, seqErrRec]; ring
    have hstage_le (k : ℕ) (hk : k ∈ Finset.range (sys.T + 1)) :
        |(∫ ω : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k,
            sys.cost k (sys.dynState k ω π i) ((π i).act k (projNoise H Ξ i k ω))
              (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π))
            ∂OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) -
          (∫ w : SingleNoise H Ξ k,
            sys.cost k (sys.mfState μStar γ k w) (γ.act k w) (μStar k)
            ∂singleNoiseMeas sys.ν sys.μ₀ k)| ≤ stageErr n k := by
      have hkT : k ≤ sys.T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let PN := OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k
      let fN : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k → ℝ := fun ω ↦
        sys.cost k (sys.dynState k ω π i) ((π i).act k (projNoise H Ξ i k ω))
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π))
      let gN : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k → ℝ := fun ω ↦
        sys.cost k (Yi k ω) ((π i).act k (projNoise H Ξ i k ω)) (μStar k)
      have hgN_eq : (∫ ω, gN ω ∂PN) =
          ∫ w : SingleNoise H Ξ k,
            sys.cost k (sys.mfState μStar γ k w) (γ.act k w) (μStar k)
            ∂singleNoiseMeas sys.ν sys.μ₀ k := by
        have hact : (π i).act k = γ.act k := by simp [π]
        have hm := map_projNoise_eval sys.ν sys.μ₀ i k
        have him := integral_map (μ := PN) (φ := projNoise H Ξ i k)
          (measurable_projNoise H Ξ i k).aemeasurable
          ((sys.continuous_cost_x_a k (μStar k)).measurable.comp
            ((sys.measurable_mfState μStar γ k hkT).prodMk (γ.hMeas k hkT))).aestronglyMeasurable
        rw [hm] at him
        simpa [gN, Yi, hact] using him.symm
      have hfN_meas : Measurable fN :=
        (sys.continuous_cost_x_a_emp k).measurable.comp
          ((((measurable_pi_apply i |>.comp (sys.measurable_dynState π k hkT)).prodMk
            (((π i).hMeas k hkT).comp (measurable_projNoise H Ξ i k))).prodMk
            (sys.measurable_dynState π k hkT)))
      have hgN_meas : Measurable gN :=
        (sys.continuous_cost_x_a k (μStar k)).measurable.comp
          ((hYi_meas k hkT).prodMk (((π i).hMeas k hkT).comp (measurable_projNoise H Ξ i k)))
      let Rk : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k → ℝ := fun ω ↦
        Real.sqrt ((n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), ‖sys.dynState k ω π m - Z k ω m‖ ^ 2)
      let Uk : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k → ℝ := fun ω ↦
        Real.sqrt ((n + 1 : ℝ)⁻¹ * ‖Yi k ω - Xbar k ω i‖ ^ 2)
      let Ek : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k → ℝ := fun ω ↦
        dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Xbar k ω)) (μStar k)
      let Dk : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k → ℝ := fun ω ↦
        ‖sys.dynState k ω π i - Yi k ω‖
      have hDk_eq (ω) : Dk ω = ‖sys.dynState k ω π i - Z k ω i‖ := by simp [Dk, Z]
      have hpw (ω) :
          |fN ω - gN ω| ≤ sys.cx * Dk ω + sys.cμ * Rk ω + sys.cμ * Uk ω + sys.cμ * Ek ω := by
        have hlip := sys.hc_lip k (sys.dynState k ω π i) (Yi k ω)
          ((π i).act k (projNoise H Ξ i k ω)) ((π i).act k (projNoise H Ξ i k ω))
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π)) (μStar k)
        simp only [dist_self, mul_zero, add_zero] at hlip
        have ht1 := dist_triangle
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π))
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k ω)) (μStar k)
        have ht2 := dist_triangle
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k ω))
          (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Xbar k ω)) (μStar k)
        have hRk : dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π))
            (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k ω)) ≤ Rk ω := by
          have h1 := OptimizationDynamics.Transport.empiricalW2_dist_sq_le_avg (0 : H)
            (sys.dynState k ω π) (Z k ω)
          simp_rw [dist_eq_norm] at h1; push_cast at h1; exact Real.le_sqrt_of_sq_le h1
        have hUk : dist (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Z k ω))
            (OptimizationDynamics.Transport.empiricalW2 (0 : H) (Xbar k ω)) ≤ Uk ω := by
          have h1 := OptimizationDynamics.Transport.empiricalW2_update_dist_sq_le (0 : H)
            (Xbar k ω) i (Yi k ω)
          rw [dist_eq_norm] at h1; push_cast at h1; exact Real.le_sqrt_of_sq_le h1
        have hc := mul_le_mul_of_nonneg_left
          (ht1.trans (add_le_add hRk (ht2.trans (add_le_add hUk le_rfl)))) sys.hcμ
        linarith
      have hDk_sq : Integrable (fun ω ↦ Dk ω ^ 2) PN := by
        simpa only [Dk, hDk_eq] using hdiff_int k hkT i
      have hRk_sq : Integrable (fun ω ↦ Rk ω ^ 2) PN := by
        have hsq : (fun ω ↦ Rk ω ^ 2) = fun ω ↦
            (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), ‖sys.dynState k ω π m - Z k ω m‖ ^ 2 := by
          funext ω; exact Real.sq_sqrt (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rw [hsq]; exact (integrable_finsetSum _ fun m _ ↦ hdiff_int k hkT m).const_mul _
      have hUk_sq : Integrable (fun ω ↦ Uk ω ^ 2) PN := by
        have hsq : (fun ω ↦ Uk ω ^ 2) = fun ω ↦ (n + 1 : ℝ)⁻¹ * ‖Yi k ω - Xbar k ω i‖ ^ 2 := by
          funext ω; exact Real.sq_sqrt (mul_nonneg (by positivity) (sq_nonneg _))
        rw [hsq]
        have hm := map_projNoise_eval sys.ν sys.μ₀ i k
        have hi := (integrable_map_measure
          (((sys.measurable_mfState μStar γ k hkT).sub
            (sys.measurable_mfState μStar αStar k hkT)).norm.pow_const 2).aestronglyMeasurable
          (measurable_projNoise H Ξ i k).aemeasurable).mp
          (hm.symm ▸ (sys.integrable_mfState_diff_sq μStar αStar γ k hkT).1)
        exact hi.const_mul _
      have hEk_sq : Integrable (fun ω ↦ Ek ω ^ 2) PN :=
        (integrable_map_measure
          ((OptimizationDynamics.Transport.measurable_empiricalW2_dist (0 : H)
            (μStar k)).pow_const 2).aestronglyMeasurable
          (hXbar_meas k hkT).aemeasurable).mp
          ((hXbar_law k hkT).symm ▸ integrable_prod_w2_dist_sq (μStar k) (n + 1))
      have hDk_meas : Measurable Dk :=
        ((measurable_pi_apply i |>.comp (sys.measurable_dynState π k hkT)).sub
          (hYi_meas k hkT)).norm
      have hRk_meas : Measurable Rk :=
        ((Finset.measurable_sum _ fun m _ ↦
          ((measurable_pi_apply m |>.comp (sys.measurable_dynState π k hkT)).sub
            ((measurable_pi_apply m).comp (hZ_meas k hkT))).norm.pow_const 2).const_mul _).sqrt
      have hUk_meas : Measurable Uk :=
        (((hYi_meas k hkT).sub ((measurable_pi_apply i).comp
          (hXbar_meas k hkT))).norm.pow_const 2 |>.const_mul _).sqrt
      have hEk_meas : Measurable Ek :=
        (OptimizationDynamics.Transport.measurable_empiricalW2_dist (0 : H) (μStar k)).comp
          (hXbar_meas k hkT)
      have hD_l1 := integrable_abs_sq_l1 PN hDk_meas.aestronglyMeasurable hDk_sq
      have hR_l1 := integrable_abs_sq_l1 PN hRk_meas.aestronglyMeasurable hRk_sq
      have hU_l1 := integrable_abs_sq_l1 PN hUk_meas.aestronglyMeasurable hUk_sq
      have hE_l1 := integrable_abs_sq_l1 PN hEk_meas.aestronglyMeasurable hEk_sq
      have hgN_int : Integrable gN PN := by
        have hact : (π i).act k = γ.act k := by simp [π]
        have hm := map_projNoise_eval sys.ν sys.μ₀ i k
        have hy_sq := (sys.integrable_mfState_sq_and_le μStar γ k hkT).1
        have ha_sq := γ.hInt k hkT
        have hbase : Integrable (fun w ↦
            sys.cost k (sys.mfState μStar γ k w) (γ.act k w) (μStar k))
            (singleNoiseMeas sys.ν sys.μ₀ k) := by
          refine (((integrable_const (|sys.cost k 0 sys.a₀ (μStar k)| +
              sys.cx + sys.ca)).add (hy_sq.const_mul sys.cx)).add
              (ha_sq.const_mul sys.ca)).mono'
            ((sys.continuous_cost_x_a k (μStar k)).measurable.comp
              ((sys.measurable_mfState μStar γ k hkT).prodMk (γ.hMeas k hkT))).aestronglyMeasurable
            (.of_forall fun w ↦ ?_)
          rw [Real.norm_eq_abs]
          dsimp only [Pi.add_apply]
          have hlip := sys.hc_lip k (sys.mfState μStar γ k w) 0 (γ.act k w) sys.a₀
            (μStar k) (μStar k)
          simp only [sub_zero, dist_self, mul_zero, add_zero] at hlip
          have habs := abs_sub_abs_le_abs_sub
            (sys.cost k (sys.mfState μStar γ k w) (γ.act k w) (μStar k))
            (sys.cost k 0 sys.a₀ (μStar k))
          have h1 : ‖sys.mfState μStar γ k w‖ ≤ 1 + ‖sys.mfState μStar γ k w‖ ^ 2 := by
            nlinarith [sq_nonneg (‖sys.mfState μStar γ k w‖ - 1)]
          have h2 : dist (γ.act k w) sys.a₀ ≤ 1 + dist (γ.act k w) sys.a₀ ^ 2 := by
            nlinarith [sq_nonneg (dist (γ.act k w) sys.a₀ - 1)]
          linarith [mul_le_mul_of_nonneg_left h1 sys.hcx, mul_le_mul_of_nonneg_left h2 sys.hca]
        have hbase' : Integrable (fun w ↦
            sys.cost k (sys.mfState μStar γ k w) ((π i).act k w) (μStar k))
            (singleNoiseMeas sys.ν sys.μ₀ k) := by
          simpa only [hact] using hbase
        exact (integrable_map_measure
          ((sys.continuous_cost_x_a k (μStar k)).measurable.comp
            ((sys.measurable_mfState μStar γ k hkT).prodMk
              ((π i).hMeas k hkT))).aestronglyMeasurable
          (measurable_projNoise H Ξ i k).aemeasurable).mp (hm.symm ▸ hbase')
      have hdiff_cost_int : Integrable (fun ω ↦ fN ω - gN ω) PN := by
        refine ((((hD_l1.1.abs.const_mul sys.cx).add (hR_l1.1.abs.const_mul sys.cμ)).add
          (hU_l1.1.abs.const_mul sys.cμ)).add (hE_l1.1.abs.const_mul sys.cμ)).mono'
          (hfN_meas.sub hgN_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        dsimp only [Pi.add_apply]
        refine (hpw ω).trans_eq ?_
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg dist_nonneg]
      have hfN_int : Integrable fN PN :=
        (hdiff_cost_int.add hgN_int).congr (.of_forall fun ω ↦ by simp)
      have hR_bound : Real.sqrt (∫ ω, Rk ω ^ 2 ∂PN) ≤ seqErr n k := by
        have hsq : (fun ω ↦ Rk ω ^ 2) = fun ω ↦
            (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), ‖sys.dynState k ω π m - Z k ω m‖ ^ 2 := by
          funext ω; exact Real.sq_sqrt (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rw [hsq, integral_const_mul, integral_finsetSum _ fun m _ ↦ hdiff_int k hkT m]
        refine Real.sqrt_le_iff.mpr ⟨hseq_nn n k, ?_⟩
        have hNpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hsum_le : ∑ m : Fin (n + 1),
            ∫ ω, ‖sys.dynState k ω π m - Z k ω m‖ ^ 2 ∂PN ≤
            ∑ _m : Fin (n + 1), seqErr n k ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (herr_ind k hkT m) 2
          rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
        calc (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1),
              ∫ ω, ‖sys.dynState k ω π m - Z k ω m‖ ^ 2 ∂PN
            ≤ (n + 1 : ℝ)⁻¹ * ∑ _m : Fin (n + 1), seqErr n k ^ 2 := by gcongr
          _ = seqErr n k ^ 2 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
              field_simp [hNpos.ne']
      have hU_bound : Real.sqrt (∫ ω, Uk ω ^ 2 ∂PN) ≤ updErr n k := by
        have hsq : (fun ω ↦ Uk ω ^ 2) = fun ω ↦ (n + 1 : ℝ)⁻¹ * ‖Yi k ω - Xbar k ω i‖ ^ 2 := by
          funext ω; exact Real.sq_sqrt (mul_nonneg (by positivity) (sq_nonneg _))
        have hm := map_projNoise_eval sys.ν sys.μ₀ i k
        have him := integral_map (μ := PN) (φ := projNoise H Ξ i k)
          (measurable_projNoise H Ξ i k).aemeasurable
          (((sys.measurable_mfState μStar γ k hkT).sub
            (sys.measurable_mfState μStar αStar k hkT)).norm.pow_const 2).aestronglyMeasurable
        rw [hm] at him
        dsimp only [Pi.sub_apply] at him
        change (∫ w, ‖sys.mfState μStar γ k w - sys.mfState μStar αStar k w‖ ^ 2
          ∂singleNoiseMeas sys.ν sys.μ₀ k) =
          ∫ p, ‖Yi k p - Xbar k p i‖ ^ 2 ∂PN at him
        have hle := (sys.integrable_mfState_diff_sq μStar αStar γ k hkT).2
        rw [hsq, integral_const_mul, ← him]
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith
      have hE_bound : Real.sqrt (∫ ω, Ek ω ^ 2 ∂PN) = empErr n k := by
        congr 1
        have him := integral_map (μ := PN) (φ := Xbar k) (hXbar_meas k hkT).aemeasurable
          ((OptimizationDynamics.Transport.measurable_empiricalW2_dist (0 : H)
            (μStar k)).pow_const 2).aestronglyMeasurable
        rw [hXbar_law k hkT] at him; exact him.symm
      rw [← hgN_eq, ← integral_sub hfN_int hgN_int]
      have hD_ind : Real.sqrt (∫ ω, Dk ω ^ 2 ∂PN) ≤ seqErr n k := by
        simpa [Dk, hDk_eq] using herr_ind k hkT i
      calc |∫ ω, (fN ω - gN ω) ∂PN|
          ≤ ∫ ω, |fN ω - gN ω| ∂PN := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (sys.cx * |Dk ω| + sys.cμ * |Rk ω| + sys.cμ * |Uk ω| + sys.cμ * |Ek ω|) ∂PN := by
            refine integral_mono hdiff_cost_int.abs
              ((((hD_l1.1.abs.const_mul sys.cx).add (hR_l1.1.abs.const_mul sys.cμ)).add
                (hU_l1.1.abs.const_mul sys.cμ)).add (hE_l1.1.abs.const_mul sys.cμ)) fun ω ↦ ?_
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg dist_nonneg]
            exact hpw ω
        _ = sys.cx * (∫ ω, |Dk ω| ∂PN) + sys.cμ * (∫ ω, |Rk ω| ∂PN) +
            sys.cμ * (∫ ω, |Uk ω| ∂PN) + sys.cμ * (∫ ω, |Ek ω| ∂PN) := by
            rw [integral_add
                  (f := fun ω ↦ sys.cx * |Dk ω| + sys.cμ * |Rk ω| + sys.cμ * |Uk ω|)
                  (g := fun ω ↦ sys.cμ * |Ek ω|)
                  (((hD_l1.1.abs.const_mul sys.cx).add
                    (hR_l1.1.abs.const_mul sys.cμ)).add (hU_l1.1.abs.const_mul sys.cμ))
                  (hE_l1.1.abs.const_mul sys.cμ),
                integral_add
                  (f := fun ω ↦ sys.cx * |Dk ω| + sys.cμ * |Rk ω|)
                  (g := fun ω ↦ sys.cμ * |Uk ω|)
                  ((hD_l1.1.abs.const_mul sys.cx).add (hR_l1.1.abs.const_mul sys.cμ))
                  (hU_l1.1.abs.const_mul sys.cμ),
                integral_add
                  (f := fun ω ↦ sys.cx * |Dk ω|)
                  (g := fun ω ↦ sys.cμ * |Rk ω|)
                  (hD_l1.1.abs.const_mul sys.cx) (hR_l1.1.abs.const_mul sys.cμ),
                integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ sys.cx * Real.sqrt (∫ ω, Dk ω ^ 2 ∂PN) +
            sys.cμ * Real.sqrt (∫ ω, Rk ω ^ 2 ∂PN) +
            sys.cμ * Real.sqrt (∫ ω, Uk ω ^ 2 ∂PN) +
            sys.cμ * Real.sqrt (∫ ω, Ek ω ^ 2 ∂PN) :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hD_l1.2 sys.hcx)
              (mul_le_mul_of_nonneg_left hR_l1.2 sys.hcμ))
              (mul_le_mul_of_nonneg_left hU_l1.2 sys.hcμ))
              (mul_le_mul_of_nonneg_left hE_l1.2 sys.hcμ)
        _ ≤ sys.cx * seqErr n k + sys.cμ * seqErr n k +
            sys.cμ * updErr n k + sys.cμ * empErr n k :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hD_ind sys.hcx)
              (mul_le_mul_of_nonneg_left hR_bound sys.hcμ))
              (mul_le_mul_of_nonneg_left hU_bound sys.hcμ))
              (mul_le_mul_of_nonneg_left hE_bound.le sys.hcμ)
        _ = stageErr n k := by dsimp only [stageErr]; ring
    calc |(sys.mfgGame (n + 1) M_A).loss i (Game.deviate (fun _ ↦ αStar) i γ) - sys.mfLoss μStar γ|
        = |∑ k ∈ Finset.range (sys.T + 1),
            ((∫ ω : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k,
                sys.cost k (sys.dynState k ω π i) ((π i).act k (projNoise H Ξ i k ω))
                  (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π))
                ∂OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) -
              (∫ w : SingleNoise H Ξ k,
                sys.cost k (sys.mfState μStar γ k w) (γ.act k w) (μStar k)
                ∂singleNoiseMeas sys.ν sys.μ₀ k))| := by
          dsimp only [mfgGame, mfLoss, Game.deviate, π]
          rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ k ∈ Finset.range (sys.T + 1),
            |(∫ ω : OptimizationDynamics.Transport.NoiseSpace H Ξ (n + 1) k,
                sys.cost k (sys.dynState k ω π i) ((π i).act k (projNoise H Ξ i k ω))
                  (OptimizationDynamics.Transport.empiricalW2 (0 : H) (sys.dynState k ω π))
                ∂OptimizationDynamics.Transport.noiseMeasure sys.ν sys.μ₀ (n + 1) k) -
              (∫ w : SingleNoise H Ξ k,
                sys.cost k (sys.mfState μStar γ k w) (γ.act k w) (μStar k)
                ∂singleNoiseMeas sys.ν sys.μ₀ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ εHalf n := Finset.sum_le_sum hstage_le
  have h1 := hloss_bound αStar
  have h2 := hloss_bound β
  have heq_α : Game.deviate (fun _ : Fin (n + 1) ↦ αStar) i αStar = fun _ ↦ αStar := by
    funext j
    by_cases hij : j = i
    · subst hij; simp [Game.deviate]
    · simp [Game.deviate, Function.update_of_ne hij]
  rw [heq_α] at h1
  have hmfe := hMFE.2 β
  rw [abs_le] at h1 h2
  dsimp only [ε]
  linarith

end DynamicHilbertMFG

end DynamicHilbertMFG

end OptimizationDynamics.Game.MeanField

end
