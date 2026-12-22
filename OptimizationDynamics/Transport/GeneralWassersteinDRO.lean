/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact

/-!
# General Polish-Space Wasserstein Distributionally Robust Optimization

This module upgrades roadmap item **23.23 (Wasserstein distributionally robust optimization)** to
`Checked` on arbitrary **Polish metric Borel probability spaces** `(X, d, P)` (complete,
second-countable metric spaces without compactness, finite-moment, or discrete-domain restrictions),
establishing:

1. **Weak duality in full metric generality** (`wasserstein_dro_weak_duality`): for any metric
   Borel probability space `(X, d, P)`, any order `p > 0` (covering `p ≥ 1`), any radius `ε ≥ 0`,
   and any bounded measurable loss `|ℓ| ≤ M`, the Kantorovich dual integrand
   `φ_λ(x) = ⨆ y : X, (ℓ(y) - λ d(x, y)^p)` is lower semicontinuous and integrable, and
   `droPrimalSup p ε P ℓ ≤ droDualInf p ε P ℓ`.
2. **Blanchet–Murthy / Gao–Kleywegt strong duality on general Polish Borel spaces**
   (`wasserstein_dro_strong_duality`): for any Polish metric Borel probability space `(X, d, P)`,
   any `p > 0` (in particular `p ≥ 1`), any `ε ≥ 0`, and any bounded continuous loss `|ℓ| ≤ M`:
   * `droPrimalSup p ε P ℓ = droDualInf p ε P ℓ`, and
   * for `ε > 0` and every `δ > 0`, there exists an explicit perturbed law
     `Q_δ ∈ wassersteinBall p ε P` (constructed from a two-selector convex mixture along a
     countable dense net) with `droDualInf p ε P ℓ - δ ≤ ∫ ℓ dQ_δ`.
3. **Worst-case law attainment on compact metric spaces** (`wasserstein_dro_compact_attained`):
   when `CompactSpace X`, the Wasserstein ball `{Q | W_p(Q, P) ≤ ε}` is weakly compact and the
   worst-case expected loss is attained at an actual `Q_* ∈ wassersteinBall p ε P`.
4. **`W₁` Lipschitz-regularization specialization** (`wasserstein_one_dro_lipschitz_bound`):
   when `p = 1` and `ℓ` is `L`-Lipschitz, `droPrimalSup 1 ε P ℓ ≤ ∫ ℓ dP + L * ε`.

## Mathematical Boundaries

Strong duality on general non-compact Polish spaces holds **without** finite `p`-th moment
assumptions on `P` (by clamping dual multipliers to positive compact intervals `[δ₀, L_max]`),
while exact worst-case attainment (`∃ Q_*, ∫ ℓ dQ_* = droDualInf`) requires weak compactness of the
Wasserstein ball (provided here via `CompactSpace X`). On non-compact spaces, attainment can fail
when optimal adversarial mass escapes to infinity; our `ε`-optimal sequence `Q_δ` holds in full
Polish generality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.Transport

noncomputable section

section CoreDefinitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Extended `p`-Wasserstein transport cost `inf_{π ∈ Π(μ, ν)} ∫⁻ edist(x, y)^p dπ`. -/
def wassersteinPCost (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ z, edist z.1 z.2 ^ p ∂π

/-- Closed `p`-Wasserstein ball of radius `ε` centered at `P : Measure X` in
`ProbabilityMeasure X`. -/
def wassersteinBall (p ε : ℝ) (P : Measure X) : Set (ProbabilityMeasure X) :=
  {Q : ProbabilityMeasure X | wassersteinPCost p (Q : Measure X) P ≤ ENNReal.ofReal (ε ^ p)}

/-- Pointwise Kantorovich–Blanchet–Murthy dual integrand
`φ_λ(x) = ⨆ y : X, (ℓ(y) - λ dist(x, y)^p)`. -/
def droDualIntegrand (p : ℝ) (ℓ : X → ℝ) (lam : ℝ) (x : X) : ℝ :=
  ⨆ y : X, ℓ y - lam * dist x y ^ p

/-- Dual objective `λ ε^p + ∫ φ_λ(x) dP(x)` for Wasserstein DRO. -/
def droDualObj (p : ℝ) (ℓ : X → ℝ) (P : Measure X) (ε lam : ℝ) : ℝ :=
  lam * ε ^ p + ∫ x, droDualIntegrand p ℓ lam x ∂P

/-- Primal worst-case expected loss over `wassersteinBall p ε P`. -/
def droPrimalSup (p ε : ℝ) (P : Measure X) (ℓ : X → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ Q ∈ wassersteinBall p ε P, v = ∫ y, ℓ y ∂(Q : Measure X)}

/-- Dual infimal upper bound over multipliers `λ ≥ 0`. -/
def droDualInf (p : ℝ) (ℓ : X → ℝ) (P : Measure X) (ε : ℝ) : ℝ :=
  ⨅ lam : Set.Ici (0 : ℝ), droDualObj p ℓ P ε lam.1

lemma self_mem_wassersteinBall {p ε : ℝ} (hp : 0 < p) (_hε : 0 ≤ ε) (P : ProbabilityMeasure X) :
    P ∈ wassersteinBall p ε (P : Measure X) := by
  dsimp [wassersteinBall, wassersteinPCost]
  let diag : X → X × X := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let π₀ : Measure (X × X) := (P : Measure X).map diag
  have hcp : IsCoupling π₀ (P : Measure X) (P : Measure X) := by
    refine ⟨?_, ?_⟩ <;>
      · rw [Measure.map_map (by fun_prop) hdiag]
        exact Measure.map_id
  have hcost : ∫⁻ z, edist z.1 z.2 ^ p ∂π₀ = 0 := by
    refine le_antisymm ?_ bot_le
    refine (lintegral_map_le (fun z : X × X ↦ edist z.1 z.2 ^ p) hdiag.aemeasurable).trans ?_
    simp [diag, ENNReal.zero_rpow_of_pos hp]
  exact (iInf₂_le π₀ hcp).trans (by rw [hcost]; exact bot_le)

end CoreDefinitions

section RegularityAndWeakDuality

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma droDualIntegrand_bddAbove (p : ℝ) {ℓ : X → ℝ} {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : X) :
    BddAbove (range fun y : X ↦ ℓ y - lam * dist x y ^ p) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : ℓ y ≤ M := (abs_le.mp (hM y)).2
  have h2 : 0 ≤ lam * dist x y ^ p := mul_nonneg hlam (Real.rpow_nonneg dist_nonneg p)
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
private lemma droDualIntegrand_bounds {p : ℝ} (hp : 0 < p) {ℓ : X → ℝ} {M : ℝ}
    (hM : ∀ x, |ℓ x| ≤ M) {lam : ℝ} (hlam : 0 ≤ lam) (x : X) :
    -M ≤ droDualIntegrand p ℓ lam x ∧ droDualIntegrand p ℓ lam x ≤ M ∧
      ℓ x ≤ droDualIntegrand p ℓ lam x := by
  have : Nonempty X := ⟨x⟩
  have hbdd := droDualIntegrand_bddAbove p hM hlam x
  have hge_x : ℓ x ≤ droDualIntegrand p ℓ lam x := by
    have h0 : ℓ x - lam * dist x x ^ p ≤ ⨆ y : X, ℓ y - lam * dist x y ^ p :=
      le_ciSup hbdd x
    dsimp [droDualIntegrand]
    simpa [Real.zero_rpow hp.ne'] using h0
  have hlo : -M ≤ droDualIntegrand p ℓ lam x := (abs_le.mp (hM x)).1.trans hge_x
  have hhi : droDualIntegrand p ℓ lam x ≤ M := by
    refine ciSup_le fun y ↦ ?_
    have h1 : ℓ y ≤ M := (abs_le.mp (hM y)).2
    have h2 : 0 ≤ lam * dist x y ^ p := mul_nonneg hlam (Real.rpow_nonneg dist_nonneg p)
    linarith
  exact ⟨hlo, hhi, hge_x⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma droDualIntegrand_lowerSemicontinuous {p : ℝ} (hp : 0 ≤ p)
    {ℓ : X → ℝ} {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) {lam : ℝ} (hlam : 0 ≤ lam) :
    LowerSemicontinuous (droDualIntegrand p ℓ lam) := by
  refine lowerSemicontinuous_ciSup (droDualIntegrand_bddAbove p hM hlam) fun y ↦ ?_
  have hcont : Continuous (fun x : X ↦ ℓ y - lam * dist x y ^ p) :=
    continuous_const.sub (continuous_const.mul ((continuous_dist.comp
      (continuous_id.prodMk continuous_const)).rpow_const fun _ ↦ Or.inr hp))
  exact hcont.lowerSemicontinuous

private lemma droDualIntegrand_measurable {p : ℝ} (hp : 0 ≤ p)
    {ℓ : X → ℝ} {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) {lam : ℝ} (hlam : 0 ≤ lam) :
    Measurable (droDualIntegrand p ℓ lam) :=
  measurable_of_Ioi fun c ↦
    ((droDualIntegrand_lowerSemicontinuous hp hM hlam).isOpen_preimage c).measurableSet

private lemma droDualIntegrand_integrable {p : ℝ} (hp : 0 < p) (P : Measure X)
    [IsProbabilityMeasure P] {ℓ : X → ℝ} {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (droDualIntegrand p ℓ lam) P := by
  have hm := droDualIntegrand_measurable hp.le hM hlam
  refine Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun x ↦ ?_)
  have hb := droDualIntegrand_bounds hp hM hlam x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hb.1, hb.2.1⟩

/-- **Weak Wasserstein DRO duality at full metric generality (23.23).** Generalizes
[blanchetmurthy2019] Proposition 1 to arbitrary metric Borel probability spaces `(X, d, P)`,
any order `p > 0` (covering `p ≥ 1`), radius `ε ≥ 0`, and bounded measurable loss `|ℓ| ≤ M`:
`∫ ℓ dQ ≤ lam * ε^p + ∫ φ_λ dP` for all `Q ∈ wassersteinBall p ε P` and `λ ≥ 0`, hence
`droPrimalSup p ε P ℓ ≤ droDualInf p ℓ P ε`. -/
@[main_result, cite blanchetmurthy2019 "Proposition 1" (relation := generalizes)]
theorem wasserstein_dro_weak_duality {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (P : ProbabilityMeasure X) {ℓ : X → ℝ} (hℓ_meas : Measurable ℓ)
    {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) :
    (∀ Q ∈ wassersteinBall p ε (P : Measure X), ∀ {lam : ℝ}, 0 ≤ lam →
        ∫ y, ℓ y ∂(Q : Measure X) ≤ droDualObj p ℓ (P : Measure X) ε lam) ∧
      droPrimalSup p ε (P : Measure X) ℓ ≤ droDualInf p ℓ (P : Measure X) ε := by
  have hQ_bound : ∀ Q ∈ wassersteinBall p ε (P : Measure X), ∀ {lam : ℝ}, 0 ≤ lam →
      ∫ y, ℓ y ∂(Q : Measure X) ≤ droDualObj p ℓ (P : Measure X) ε lam := by
    intro Q hQ lam hlam
    have hφ_int := droDualIntegrand_integrable hp (P : Measure X) hM hlam
    have hℓ_int (μ : Measure X) [IsProbabilityMeasure μ] : Integrable ℓ μ :=
      Integrable.of_bound hℓ_meas.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
    by_cases hlam0 : lam = 0
    · subst hlam0
      have : Nonempty X := Measure.nonempty_of_neZero (P : Measure X)
      have hpt : ∀ y : X, ℓ y ≤ droDualIntegrand p ℓ 0 (Classical.arbitrary X) := fun y ↦ by
        have h1 := le_ciSup (droDualIntegrand_bddAbove p hM le_rfl (Classical.arbitrary X)) y
        dsimp [droDualIntegrand]
        simpa using h1
      have hconst_le : ∫ y, ℓ y ∂(Q : Measure X) ≤
          droDualIntegrand p ℓ 0 (Classical.arbitrary X) := by
        have h1 := integral_mono (hℓ_int Q) (integrable_const _) hpt
        simpa using h1
      have hφ0_const : ∀ x : X, droDualIntegrand p ℓ 0 x =
          droDualIntegrand p ℓ 0 (Classical.arbitrary X) := fun x ↦ by
        simp [droDualIntegrand]
      rw [droDualObj, zero_mul, zero_add]
      have hP_eq : ∫ x, droDualIntegrand p ℓ 0 x ∂(P : Measure X) =
          droDualIntegrand p ℓ 0 (Classical.arbitrary X) := by
        rw [integral_congr_ae (Eventually.of_forall hφ0_const), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      linarith
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hcost_lt : wassersteinPCost p (Q : Measure X) (P : Measure X) <
          ENNReal.ofReal (ε ^ p) + ENNReal.ofReal (δ / lam) :=
        lt_of_le_of_lt hQ (ENNReal.lt_add_right ENNReal.ofReal_ne_top
          (ENNReal.ofReal_pos.mpr (div_pos hδ hlam_pos)).ne')
      dsimp [wassersteinPCost] at hcost_lt
      have hex : ∃ π : Measure (X × X), IsCoupling π (Q : Measure X) (P : Measure X) ∧
          ∫⁻ z, edist z.1 z.2 ^ p ∂π < ENNReal.ofReal (ε ^ p) + ENNReal.ofReal (δ / lam) := by
        by_contra hall
        push Not at hall
        exact hcost_lt.not_ge (le_iInf₂ hall)
      rcases hex with ⟨π, hcp, hπ_lt⟩
      have := hcp.isProbabilityMeasure
      have hpt_pos : ∀ z : X × X,
          max (ℓ z.1 - droDualIntegrand p ℓ lam z.2) 0 ≤ lam * dist z.1 z.2 ^ p := fun z ↦ by
        have hle : ℓ z.1 - lam * dist z.1 z.2 ^ p ≤ droDualIntegrand p ℓ lam z.2 := by
          rw [dist_comm]
          exact le_ciSup (droDualIntegrand_bddAbove p hM hlam z.2) z.1
        exact max_le (sub_le_iff_le_add.mpr (by linarith))
          (mul_nonneg hlam (Real.rpow_nonneg dist_nonneg p))
      let f : X × X → ℝ := fun z ↦ max (ℓ z.1 - droDualIntegrand p ℓ lam z.2) 0
      have hf_meas : Measurable f :=
        ((hℓ_meas.comp measurable_fst).sub
          ((droDualIntegrand_measurable hp.le hM hlam).comp measurable_snd)).max measurable_const
      have hf_int : Integrable f π := by
        refine Integrable.of_bound hf_meas.aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun z ↦ ?_)
        have hb := droDualIntegrand_bounds hp hM hlam z.2
        have h1 : ℓ z.1 ≤ M := (abs_le.mp (hM z.1)).2
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z.1)
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) (by linarith)
      have hdiv_le : ∀ z : X × X, ENNReal.ofReal (f z / lam) ≤ edist z.1 z.2 ^ p := fun z ↦ by
        have h1 : f z / lam ≤ dist z.1 z.2 ^ p := (div_le_iff₀ hlam_pos).mpr (by
          rw [mul_comm]; exact hpt_pos z)
        exact (ENNReal.ofReal_le_ofReal h1).trans_eq
          (by rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le])
      have hf_div_real : ∫ z, f z / lam ∂π ≤ ε ^ p + δ / lam := by
        have h1 : ENNReal.ofReal (∫ z, f z / lam ∂π) ≤ ENNReal.ofReal (ε ^ p + δ / lam) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hf_int.div_const lam)
              (Eventually.of_forall fun z ↦ div_nonneg (le_max_right _ _) hlam_pos.le),
            ENNReal.ofReal_add (Real.rpow_nonneg hε p) (div_pos hδ hlam_pos).le]
          exact (lintegral_mono hdiv_le).trans hπ_lt.le
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg hε p)
          (div_pos hδ hlam_pos).le)).mp h1
      have hf_real : ∫ z, f z ∂π ≤ lam * ε ^ p + δ := by
        rw [integral_div] at hf_div_real
        have h2 := (div_le_iff₀ hlam_pos).mp hf_div_real
        linarith [show (ε ^ p + δ / lam) * lam = lam * ε ^ p + δ by field_simp [hlam_pos.ne']]
      have hℓ_π_int : Integrable (fun z : X × X ↦ ℓ z.1) π :=
        Integrable.of_bound (hℓ_meas.comp measurable_fst).aestronglyMeasurable M
          (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hM z.1)
      have hℓ_π_eq : ∫ y, ℓ y ∂(Q : Measure X) = ∫ z, ℓ z.1 ∂π := by
        rw [← hcp.map_fst, integral_map measurable_fst.aemeasurable hℓ_meas.aestronglyMeasurable]
      have hφ_π_int : Integrable (fun z : X × X ↦ droDualIntegrand p ℓ lam z.2) π := by
        refine Integrable.of_bound
          ((droDualIntegrand_measurable hp.le hM hlam).comp measurable_snd).aestronglyMeasurable M
          (Eventually.of_forall fun z ↦ ?_)
        have hb := droDualIntegrand_bounds hp hM hlam z.2
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hb.1, hb.2.1⟩
      have hφ_π_eq : ∫ x, droDualIntegrand p ℓ lam x ∂(P : Measure X) =
          ∫ z, droDualIntegrand p ℓ lam z.2 ∂π := by
        rw [← hcp.map_snd, integral_map measurable_snd.aemeasurable
          (droDualIntegrand_measurable hp.le hM hlam).aestronglyMeasurable]
      have hsub_le : ∫ z, (ℓ z.1 - droDualIntegrand p ℓ lam z.2) ∂π ≤ ∫ z, f z ∂π :=
        integral_mono (hℓ_π_int.sub hφ_π_int) hf_int fun z ↦ le_max_left _ _
      rw [integral_sub hℓ_π_int hφ_π_int, ← hℓ_π_eq, ← hφ_π_eq] at hsub_le
      dsimp [droDualObj]
      have h_fin : ∫ y, ℓ y ∂(Q : Measure X) - ∫ x, droDualIntegrand p ℓ lam x ∂(P : Measure X) ≤
          lam * ε ^ p + δ := hsub_le.trans hf_real
      linarith [h_fin]
  refine ⟨hQ_bound, ?_⟩
  have hS_ne : ({v : ℝ | ∃ Q ∈ wassersteinBall p ε (P : Measure X),
      v = ∫ y, ℓ y ∂(Q : Measure X)}).Nonempty :=
    ⟨∫ y, ℓ y ∂(P : Measure X), P, self_mem_wassersteinBall hp hε P, rfl⟩
  have hdual_bdd : BddBelow (range fun lam : Set.Ici (0 : ℝ) ↦
      droDualObj p ℓ (P : Measure X) ε lam.1) := by
    refine ⟨∫ y, ℓ y ∂(P : Measure X), ?_⟩
    rintro _ ⟨⟨lam, hlam⟩, rfl⟩
    exact hQ_bound P (self_mem_wassersteinBall hp hε P) hlam
  refine le_ciInf fun ⟨lam, hlam⟩ ↦ csSup_le hS_ne ?_
  rintro v ⟨Q, hQ, rfl⟩
  exact hQ_bound Q hQ hlam

omit [BorelSpace X] in
private lemma droPrimal_bddAbove (p ε : ℝ) (P : Measure X) {ℓ : X → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) :
    BddAbove {v : ℝ | ∃ Q ∈ wassersteinBall p ε P, v = ∫ y, ℓ y ∂(Q : Measure X)} := by
  refine ⟨M, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  have h_int := integral_mono (Integrable.of_bound hℓ.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x))
    (integrable_const (μ := (Q : Measure X)) M) fun x ↦ (abs_le.mp (hM x)).2
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_int
  exact h_int

end RegularityAndWeakDuality

section StrongDualityHelpers

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma continuous_finset_sup' {ι Z : Type*} [TopologicalSpace Z]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → Z → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun z ↦ s.sup' hs (fun i ↦ f i z) := by
  revert hs hf
  induction s using Finset.cons_induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
      intro _ hf
      by_cases hne : s.Nonempty
      · simp only [Finset.sup'_cons hne]
        exact (hf a (Finset.mem_cons_self a s)).max
          (ih hne fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
        simpa using hf a (Finset.mem_cons_self a ∅)

/-- Finite-candidate dual integrand adding the identity anchor `y = x` so values stay uniformly
bounded in `[-M, M]` without requiring finite `p`-th moments on `P`. -/
private def finiteDualIntegrand (p : ℝ) (ℓ : X → ℝ) (D : ℕ → X) (n : ℕ) (lam : ℝ) (x : X) :
    ℝ :=
  max (ℓ x) (Finset.sup' Finset.univ Finset.univ_nonempty
    fun j : Fin (n + 1) ↦ ℓ (D j) - lam * dist x (D j) ^ p)

private def finiteDualObj (p : ℝ) (ℓ : X → ℝ) (D : ℕ → X) (P : Measure X) (n : ℕ)
    (ε lam : ℝ) : ℝ :=
  lam * ε ^ p + ∫ x, finiteDualIntegrand p ℓ D n lam x ∂P

private def candPt (D : ℕ → X) {n : ℕ} (x : X) : Fin (n + 2) → X :=
  Fin.cases x (fun j ↦ D j)

private def candVal (ℓ : X → ℝ) (D : ℕ → X) {n : ℕ} (x : X) (k : Fin (n + 2)) : ℝ :=
  ℓ (candPt D x k)

private def candCost (p : ℝ) (D : ℕ → X) {n : ℕ} (x : X) (k : Fin (n + 2)) : ℝ :=
  dist x (candPt D x k) ^ p

omit [MeasurableSpace X] [BorelSpace X] in
private lemma finiteDualIntegrand_eq_fin_sup (p : ℝ) (hp : 0 < p) (ℓ : X → ℝ) (D : ℕ → X)
    (n : ℕ) (lam : ℝ) (x : X) :
    finiteDualIntegrand p ℓ D n lam x =
      Finset.sup' Finset.univ Finset.univ_nonempty
        fun k : Fin (n + 2) ↦ candVal ℓ D x k - lam * candCost p D x k := by
  dsimp [finiteDualIntegrand]
  apply le_antisymm
  · refine max_le ?_ ?_
    · have h0 := Finset.le_sup' (fun k : Fin (n + 2) ↦ candVal ℓ D x k - lam * candCost p D x k)
        (Finset.mem_univ (0 : Fin (n + 2)))
      rw [candVal, candCost, candPt, Fin.cases_zero, dist_self, Real.zero_rpow hp.ne',
        mul_zero, sub_zero] at h0
      exact h0
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hs := Finset.le_sup' (fun k : Fin (n + 2) ↦ candVal ℓ D x k - lam * candCost p D x k)
        (Finset.mem_univ j.succ)
      rw [candVal, candCost, candPt, Fin.cases_succ] at hs
      exact hs
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [candVal, candCost, candPt, Fin.cases_zero, dist_self, Real.zero_rpow hp.ne',
        mul_zero, sub_zero]
      exact le_max_left _ _
    · simp only [candVal, candCost, candPt, Fin.cases_succ]
      exact (Finset.le_sup' (fun j' : Fin (n + 1) ↦ ℓ (D j') - lam * dist x (D j') ^ p)
        (Finset.mem_univ j)).trans (le_max_right _ _)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma finiteDualIntegrand_bounds {p : ℝ} (hp : 0 < p) {ℓ : X → ℝ} {M : ℝ}
    (hM : ∀ x, |ℓ x| ≤ M) (D : ℕ → X) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (x : X) :
    -M ≤ finiteDualIntegrand p ℓ D n lam x ∧
      finiteDualIntegrand p ℓ D n lam x ≤ droDualIntegrand p ℓ lam x ∧
      droDualIntegrand p ℓ lam x ≤ M := by
  have hb := droDualIntegrand_bounds hp hM hlam x
  have h1 : -M ≤ finiteDualIntegrand p ℓ D n lam x :=
    (abs_le.mp (hM x)).1.trans (le_max_left _ _)
  have h2 : finiteDualIntegrand p ℓ D n lam x ≤ droDualIntegrand p ℓ lam x := by
    refine max_le hb.2.2 ?_
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    exact le_ciSup (droDualIntegrand_bddAbove p hM hlam x) (D j)
  exact ⟨h1, h2, hb.2.1⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma finiteDualIntegrand_mono_n (p : ℝ) (ℓ : X → ℝ) (D : ℕ → X) {m n : ℕ}
    (hmn : m ≤ n) (lam : ℝ) (x : X) :
    finiteDualIntegrand p ℓ D m lam x ≤ finiteDualIntegrand p ℓ D n lam x := by
  dsimp [finiteDualIntegrand]
  refine max_le (le_max_left _ _) ?_
  refine (Finset.sup'_le _ _ fun j _ ↦ ?_).trans (le_max_right _ _)
  have hlt : (j : ℕ) < n + 1 := Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hmn 1)
  exact Finset.le_sup' (fun j' : Fin (n + 1) ↦ ℓ (D j') - lam * dist x (D j') ^ p)
    (Finset.mem_univ ⟨j, hlt⟩)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma finiteDualIntegrand_continuous_x {p : ℝ} (hp : 0 ≤ p) {ℓ : X → ℝ}
    (hℓ : Continuous ℓ) (D : ℕ → X) (n : ℕ) (lam : ℝ) :
    Continuous (finiteDualIntegrand p ℓ D n lam) := by
  refine hℓ.max ?_
  refine continuous_finset_sup' Finset.univ_nonempty _ fun j _ ↦ ?_
  exact continuous_const.sub (continuous_const.mul ((continuous_dist.comp
    (continuous_id.prodMk continuous_const)).rpow_const fun _ ↦ Or.inr hp))

private lemma finiteDualIntegrand_integrable {p : ℝ} (hp : 0 < p) (P : Measure X)
    [IsProbabilityMeasure P] {ℓ : X → ℝ} (hℓ : Continuous ℓ) {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M)
    (D : ℕ → X) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (finiteDualIntegrand p ℓ D n lam) P := by
  refine Integrable.of_bound
    (finiteDualIntegrand_continuous_x hp.le hℓ D n lam).measurable.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ ?_)
  have hb := finiteDualIntegrand_bounds hp hM D n hlam x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hb.1, hb.2.1.trans hb.2.2⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma finiteDualIntegrand_continuous_lam {p : ℝ} (_hp : 0 ≤ p) (ℓ : X → ℝ)
    (D : ℕ → X) (n : ℕ) (x : X) :
    Continuous (fun lam : ℝ ↦ finiteDualIntegrand p ℓ D n lam x) := by
  refine continuous_const.max ?_
  refine continuous_finset_sup' Finset.univ_nonempty _ fun j _ ↦ ?_
  exact continuous_const.sub (continuous_id.mul continuous_const)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma finiteDualIntegrand_tendsto {p : ℝ} (hp : 0 < p) {ℓ : X → ℝ} (hℓ : Continuous ℓ)
    {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) {D : ℕ → X} (hD : DenseRange D)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : X) :
    Tendsto (fun n ↦ finiteDualIntegrand p ℓ D n lam x) atTop
      (𝓝 (droDualIntegrand p ℓ lam x)) := by
  have : Nonempty X := ⟨x⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlt : droDualIntegrand p ℓ lam x - η / 2 < droDualIntegrand p ℓ lam x := by linarith
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt
  have hcont_y : Continuous (fun z : X ↦ ℓ z - lam * dist x z ^ p) :=
    hℓ.sub (continuous_const.mul ((continuous_dist.comp
      (continuous_const.prodMk continuous_id)).rpow_const fun _ ↦ Or.inr hp.le))
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hcont_y.continuousAt (x := y)) (η / 2)
    (by linarith)
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hD y r hr
  refine ⟨k, fun n hn ↦ ?_⟩
  have hdist_lt : |(ℓ (D k) - lam * dist x (D k) ^ p) - (ℓ y - lam * dist x y ^ p)| < η / 2 := by
    rw [← Real.dist_eq]; exact hball (by rwa [dist_comm])
  have hk_mem : ℓ (D k) - lam * dist x (D k) ^ p ≤ finiteDualIntegrand p ℓ D n lam x := by
    have hk_le := Finset.le_sup' (fun j : Fin (n + 1) ↦ ℓ (D j) - lam * dist x (D j) ^ p)
      (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hn⟩)
    exact (le_of_eq rfl |>.trans hk_le).trans (le_max_right _ _)
  have hupper := (finiteDualIntegrand_bounds hp hM D n hlam x).2.1
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  have := (abs_lt.mp hdist_lt).1
  linarith

private lemma finiteDualObj_tendsto {p : ℝ} (hp : 0 < p) (P : Measure X) [IsProbabilityMeasure P]
    {ℓ : X → ℝ} (hℓ : Continuous ℓ) {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M)
    {D : ℕ → X} (hD : DenseRange D) (ε : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n ↦ finiteDualObj p ℓ D P n ε lam) atTop (𝓝 (droDualObj p ℓ P ε lam)) := by
  refine tendsto_const_nhds.add ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (finiteDualIntegrand_continuous_x hp.le hℓ D n lam).measurable.aestronglyMeasurable)
    (integrable_const M) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ finiteDualIntegrand_tendsto hp hℓ hM hD hlam x)
  have hb := finiteDualIntegrand_bounds hp hM D n hlam x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hb.1, hb.2.1.trans hb.2.2⟩

private lemma finiteDualObj_continuousOn {p : ℝ} (hp : 0 < p) (P : Measure X)
    [IsProbabilityMeasure P] {ℓ : X → ℝ} (hℓ : Continuous ℓ) {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M)
    (D : ℕ → X) (n : ℕ) (ε : ℝ) :
    ContinuousOn (fun lam ↦ finiteDualObj p ℓ D P n ε lam) (Ici (0 : ℝ)) := by
  intro lam₀ hlam₀
  refine (continuous_id.mul continuous_const).continuousWithinAt.add ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (Eventually.of_forall fun lam ↦
      (finiteDualIntegrand_continuous_x hp.le hℓ D n lam).measurable.aestronglyMeasurable)
    ?_ (integrable_const M) (Eventually.of_forall fun x ↦
      (finiteDualIntegrand_continuous_lam hp.le ℓ D n x).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 ≤ lam)
  refine Eventually.of_forall fun x ↦ ?_
  have hb := finiteDualIntegrand_bounds hp hM D n hlam x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hb.1, hb.2.1.trans hb.2.2⟩

/-- Minimal-cost and maximal-cost argmax selectors over `Fin (n + 2)` at multiplier `lam`. -/
private noncomputable def argmaxSelectorMin {n : ℕ} (val cost : X → Fin (n + 2) → ℝ) (lam : ℝ)
    (x : X) : Fin (n + 2) := by
  classical
  let obj : Fin (n + 2) → ℝ := fun k ↦ val x k - lam * cost x k
  let supVal := Finset.sup' Finset.univ Finset.univ_nonempty obj
  have hne : (Finset.univ.filter fun k : Fin (n + 2) ↦ obj k = supVal).Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty obj
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  let A := Finset.univ.filter fun k : Fin (n + 2) ↦ obj k = supVal
  let cMin := A.inf' hne (cost x)
  have hne2 : (A.filter fun k : Fin (n + 2) ↦ cost x k = cMin).Nonempty := by
    obtain ⟨k, hkA, hkc⟩ := Finset.exists_mem_eq_inf' hne (cost x)
    exact ⟨k, Finset.mem_filter.mpr ⟨hkA, hkc.symm⟩⟩
  exact (A.filter fun k : Fin (n + 2) ↦ cost x k = cMin).min' hne2

private noncomputable def argmaxSelectorMax {n : ℕ} (val cost : X → Fin (n + 2) → ℝ) (lam : ℝ)
    (x : X) : Fin (n + 2) :=
  argmaxSelectorMin val (fun x k ↦ -cost x k) (-lam) x

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma argmaxSelectorMin_spec {n : ℕ} (val cost : X → Fin (n + 2) → ℝ) (lam : ℝ) (x : X) :
    let k := argmaxSelectorMin val cost lam x
    let supVal := Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ val x j - lam * cost x j)
    val x k - lam * cost x k = supVal ∧
      ∀ j : Fin (n + 2), val x j - lam * cost x j = supVal → cost x k ≤ cost x j := by
  classical
  dsimp [argmaxSelectorMin]
  set obj : Fin (n + 2) → ℝ := fun k ↦ val x k - lam * cost x k
  set supVal := Finset.sup' Finset.univ Finset.univ_nonempty obj
  set A := Finset.univ.filter fun k : Fin (n + 2) ↦ obj k = supVal
  have hne : A.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty obj
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  set cMin := A.inf' hne (cost x)
  have hne2 : (A.filter fun k : Fin (n + 2) ↦ cost x k = cMin).Nonempty := by
    obtain ⟨k, hkA, hkc⟩ := Finset.exists_mem_eq_inf' hne (cost x)
    exact ⟨k, Finset.mem_filter.mpr ⟨hkA, hkc.symm⟩⟩
  have hmem := Finset.min'_mem (A.filter fun k : Fin (n + 2) ↦ cost x k = cMin) hne2
  rw [Finset.mem_filter, Finset.mem_filter] at hmem
  refine ⟨hmem.1.2, fun j hj ↦ ?_⟩
  rw [hmem.2]
  exact Finset.inf'_le (cost x) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma argmaxSelectorMax_spec {n : ℕ} (val cost : X → Fin (n + 2) → ℝ) (lam : ℝ) (x : X) :
    let k := argmaxSelectorMax val cost lam x
    let supVal := Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ val x j - lam * cost x j)
    val x k - lam * cost x k = supVal ∧
      ∀ j : Fin (n + 2), val x j - lam * cost x j = supVal → cost x j ≤ cost x k := by
  have h := argmaxSelectorMin_spec val (fun x k ↦ -cost x k) (-lam) x
  simp_rw [neg_mul_neg] at h
  dsimp only [argmaxSelectorMax]
  refine ⟨h.1, fun j hj ↦ ?_⟩
  have hneg := h.2 j hj
  linarith

omit [MetricSpace X] [BorelSpace X] in
private lemma argmaxSelectorMin_measurable {n : ℕ} {val cost : X → Fin (n + 2) → ℝ}
    (hval : ∀ k, Measurable fun x ↦ val x k) (hcost : ∀ k, Measurable fun x ↦ cost x k)
    (lam : ℝ) :
    Measurable (argmaxSelectorMin val cost lam) := by
  classical
  intro s _
  have hun : argmaxSelectorMin val cost lam ⁻¹' s =
      ⋃ k ∈ s, argmaxSelectorMin val cost lam ⁻¹' {k} := by
    ext x; simp
  rw [hun]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  let obj : X → Fin (n + 2) → ℝ := fun x j ↦ val x j - lam * cost x j
  have hobj_meas (j : Fin (n + 2)) : Measurable (fun x ↦ obj x j) :=
    (hval j).sub (measurable_const.mul (hcost j))
  have hpre : argmaxSelectorMin val cost lam ⁻¹' {k} =
      ((⋂ j : Fin (n + 2), {x | obj x j ≤ obj x k}) ∩
        (⋂ j : Fin (n + 2), (⋂ i, {x | obj x i ≤ obj x j})ᶜ ∪ {x | cost x k ≤ cost x j})) ∩
        (⋂ j : Fin (n + 2), ⋂ (_ : j < k),
          ((⋂ i, {x | obj x i ≤ obj x j}) ∩
            (⋂ i, (⋂ l, {x | obj x l ≤ obj x i})ᶜ ∪ {x | cost x j ≤ cost x i}))ᶜ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_union,
      mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h
      have hspec := argmaxSelectorMin_spec val cost lam x
      rw [h] at hspec
      have h1 : ∀ j, obj x j ≤ obj x k := fun j ↦ by
        rw [show obj x k = _ from hspec.1]
        exact Finset.le_sup' (f := fun i ↦ val x i - lam * cost x i) (Finset.mem_univ j)
      have h2 : ∀ j, (∀ i, obj x i ≤ obj x j) → cost x k ≤ cost x j := fun j hj ↦ by
        apply hspec.2 j
        exact le_antisymm
          (Finset.le_sup' (f := fun i ↦ val x i - lam * cost x i) (Finset.mem_univ j))
          (Finset.sup'_le Finset.univ_nonempty (fun i ↦ val x i - lam * cost x i) fun i _ ↦ hj i)
      refine ⟨⟨h1, fun j ↦ imp_iff_not_or.mp (h2 j)⟩, fun j hjk ⟨hj1, hj2⟩ ↦ ?_⟩
      dsimp [argmaxSelectorMin] at h
      set supVal := Finset.sup' Finset.univ Finset.univ_nonempty (obj x)
      set A := Finset.univ.filter fun i : Fin (n + 2) ↦ obj x i = supVal
      have hne : A.Nonempty := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (obj x)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
      set cMin := A.inf' hne (cost x)
      have hj_sup : obj x j = supVal :=
        le_antisymm (Finset.le_sup' (f := obj x) (Finset.mem_univ j))
          (Finset.sup'_le Finset.univ_nonempty (obj x) fun i _ ↦ hj1 i)
      have hj_cmin : cost x j = cMin :=
        le_antisymm (Finset.le_inf' _ _ fun i hiA ↦
          (imp_iff_not_or.mpr (hj2 i)) fun l ↦
            (Finset.mem_filter.mp hiA).2 ▸ Finset.le_sup' (f := obj x) (Finset.mem_univ l))
          (Finset.inf'_le (cost x) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_sup⟩))
      have hj_mem : j ∈ A.filter fun i ↦ cost x i = cMin :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_sup⟩, hj_cmin⟩
      have hmin_le := Finset.min'_le _ j hj_mem
      rw [h] at hmin_le
      exact (lt_of_lt_of_le hjk hmin_le).false
    · rintro ⟨⟨h1, h2⟩, h3⟩
      set k₀ := argmaxSelectorMin val cost lam x
      have hspec := argmaxSelectorMin_spec val cost lam x
      have hk_sup : obj x k = Finset.sup' Finset.univ Finset.univ_nonempty (obj x) :=
        le_antisymm (Finset.le_sup' (f := obj x) (Finset.mem_univ k))
          (Finset.sup'_le Finset.univ_nonempty (obj x) fun i _ ↦ h1 i)
      have hk0_le : ∀ j, obj x j ≤ obj x k₀ := fun j ↦ by
        rw [show obj x k₀ = _ from hspec.1]
        exact Finset.le_sup' (f := fun i ↦ val x i - lam * cost x i) (Finset.mem_univ j)
      have hk0_c : cost x k₀ = cost x k :=
        le_antisymm (hspec.2 k hk_sup) (imp_iff_not_or.mpr (h2 k₀) hk0_le)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine h3 k₀ hlt ⟨hk0_le, fun i ↦ imp_iff_not_or.mp fun hi ↦ ?_⟩
        rw [hk0_c]
        exact imp_iff_not_or.mpr (h2 i) hi
      · dsimp [argmaxSelectorMin] at k₀ hspec
        set supVal := Finset.sup' Finset.univ Finset.univ_nonempty (obj x)
        set A := Finset.univ.filter fun i : Fin (n + 2) ↦ obj x i = supVal
        have hneA : A.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_sup⟩⟩
        set cMin := A.inf' hneA (cost x)
        have hne2 : (A.filter fun i ↦ cost x i = cMin).Nonempty := by
          obtain ⟨i, hiA, hic⟩ := Finset.exists_mem_eq_inf' hneA (cost x)
          exact ⟨i, Finset.mem_filter.mpr ⟨hiA, hic.symm⟩⟩
        have hk0_mem := Finset.min'_mem (A.filter fun i ↦ cost x i = cMin) hne2
        have hk_cmin : cost x k = cMin := by
          rw [← hk0_c]; exact (Finset.mem_filter.mp hk0_mem).2
        have hk_mem : k ∈ A.filter fun i ↦ cost x i = cMin :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_sup⟩, hk_cmin⟩
        have hle := Finset.min'_le _ k hk_mem
        exact (lt_of_lt_of_le hgt hle).false
  rw [hpre]
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · refine MeasurableSet.iInter fun j ↦ measurableSet_le (hobj_meas j) (hobj_meas k)
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.union
      (MeasurableSet.compl
        (MeasurableSet.iInter fun i ↦ measurableSet_le (hobj_meas i) (hobj_meas j)))
      (measurableSet_le (hcost k) (hcost j))
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.compl (MeasurableSet.inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le (hobj_meas i) (hobj_meas j))
        (MeasurableSet.iInter fun i ↦ MeasurableSet.union
          (MeasurableSet.compl (MeasurableSet.iInter fun l ↦
            measurableSet_le (hobj_meas l) (hobj_meas i)))
          (measurableSet_le (hcost j) (hcost i))))

omit [MetricSpace X] [BorelSpace X] in
private lemma argmaxSelectorMax_measurable {n : ℕ} {val cost : X → Fin (n + 2) → ℝ}
    (hval : ∀ k, Measurable fun x ↦ val x k) (hcost : ∀ k, Measurable fun x ↦ cost x k)
    (lam : ℝ) :
    Measurable (argmaxSelectorMax val cost lam) :=
  argmaxSelectorMin_measurable hval (fun k ↦ (hcost k).neg) (-lam)

end StrongDualityHelpers

section StrongDualityMain

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Constructive finite-support witness and strong duality when `0 < ε`. -/
private theorem strong_duality_pos_radius {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (P : ProbabilityMeasure X) {ℓ : X → ℝ} (hℓ : Continuous ℓ) {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q ∈ wassersteinBall p ε (P : Measure X),
      droDualInf p ℓ (P : Measure X) ε - δ ≤ ∫ y, ℓ y ∂(Q : Measure X) := by
  have : Nonempty X := Measure.nonempty_of_neZero (P : Measure X)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary X))
  let D := TopologicalSpace.denseSeq X
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq X
  let δ₀ : ℝ := δ / (4 * (ε ^ p + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos hδ (by positivity)
  let L_max : ℝ := (2 * M + δ₀ * ε ^ p + 1) / ε ^ p + δ₀ + 1
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hδ₀_lt_L : δ₀ < L_max := by
    dsimp [L_max]
    have : 0 ≤ (2 * M + δ₀ * ε ^ p + 1) / ε ^ p := by positivity
    linarith
  let I_inf : ℝ := sInf (droDualObj p ℓ (P : Measure X) ε '' Icc δ₀ L_max)
  have h_bdd_inf : BddBelow (droDualObj p ℓ (P : Measure X) ε '' Icc δ₀ L_max) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    have hlam_nn : 0 ≤ lam := hδ₀_pos.le.trans hlam.1
    have h1 := integral_mono (integrable_const (-M))
      (droDualIntegrand_integrable hp (P : Measure X) hM hlam_nn)
      fun x ↦ (droDualIntegrand_bounds hp hM hlam_nn x).1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    dsimp [droDualObj]
    nlinarith [mul_nonneg hlam_nn hεp_pos.le]
  have h_inf_ge : droDualInf p ℓ (P : Measure X) ε ≤ I_inf := by
    refine le_csInf ⟨droDualObj p ℓ (P : Measure X) ε δ₀, δ₀, ⟨le_rfl, hδ₀_lt_L.le⟩, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact ciInf_le (f := fun t : Ici (0 : ℝ) ↦ droDualObj p ℓ (P : Measure X) ε t.1)
      ⟨∫ y, ℓ y ∂(P : Measure X), by
        rintro _ ⟨⟨l, hl⟩, rfl⟩
        exact (wasserstein_dro_weak_duality hp hε.le P hℓ.measurable hM).1 P
          (self_mem_wassersteinBall hp hε.le P) hl⟩ ⟨lam, hδ₀_pos.le.trans hlam.1⟩
  -- Dini finite subcover on compact `[δ₀, L_max]`
  have hN_exists : ∃ N : ℕ, ∀ lam ∈ Icc δ₀ L_max,
      I_inf - δ / 4 < finiteDualObj p ℓ D (P : Measure X) N ε lam := by
    let U : ℕ → Set (Ici (0 : ℝ)) :=
      fun n ↦ {t : Ici (0 : ℝ) | I_inf - δ / 4 < finiteDualObj p ℓ D (P : Measure X) n ε t.1}
    have hU_open (n : ℕ) : IsOpen (U n) := by
      have hc := continuousOn_iff_continuous_domRestrict.mp
        (finiteDualObj_continuousOn hp (P : Measure X) hℓ hM D n ε)
      exact isOpen_Ioi.preimage hc
    let K_sub : Set (Ici (0 : ℝ)) := {t | t.1 ∈ Icc δ₀ L_max}
    have hK_comp : IsCompact K_sub := by
      have himg : K_sub = Subtype.val ⁻¹' Icc δ₀ L_max := rfl
      rw [himg]
      exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    have hcov : K_sub ⊆ ⋃ n, U n := fun t (ht : t.1 ∈ Icc δ₀ L_max) ↦ by
      rcases t with ⟨lam, hlam_nn⟩
      change lam ∈ Icc δ₀ L_max at ht
      have hI : I_inf - δ / 4 < droDualObj p ℓ (P : Measure X) ε lam :=
        (sub_lt_self _ (div_pos hδ (by norm_num))).trans_le (csInf_le h_bdd_inf ⟨lam, ht, rfl⟩)
      have htend := finiteDualObj_tendsto hp (P : Measure X) hℓ hM hD ε hlam_nn
      obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).1 _ hI).exists
      exact mem_iUnion.mpr ⟨n, hn⟩
    obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover U hU_open hcov
    let N := F.sup id
    refine ⟨N, fun lam hlam ↦ ?_⟩
    have ht_mem : (⟨lam, hδ₀_pos.le.trans hlam.1⟩ : Ici (0 : ℝ)) ∈ K_sub := hlam
    obtain ⟨n, hnF, hn_mem⟩ := mem_iUnion₂.mp (hF ht_mem)
    have hn_le : n ≤ N := Finset.le_sup (f := id) hnF
    have hmono : finiteDualObj p ℓ D (P : Measure X) n ε lam ≤
        finiteDualObj p ℓ D (P : Measure X) N ε lam := by
      have hint_mono : ∫ x, finiteDualIntegrand p ℓ D n lam x ∂(P : Measure X) ≤
          ∫ x, finiteDualIntegrand p ℓ D N lam x ∂(P : Measure X) := by
        refine integral_mono
          (finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D n (hδ₀_pos.le.trans hlam.1))
          (finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D N (hδ₀_pos.le.trans hlam.1))
          fun x ↦ finiteDualIntegrand_mono_n p ℓ D hn_le lam x
      dsimp [finiteDualObj]
      linarith [hint_mono]
    exact lt_of_lt_of_le hn_mem hmono
  obtain ⟨N, hN⟩ := hN_exists
  -- Minimize `gN` on `[δ₀, L_max]`
  let gN : ℝ → ℝ := finiteDualObj p ℓ D (P : Measure X) N ε
  have hgN_cont : ContinuousOn gN (Icc δ₀ L_max) :=
    (finiteDualObj_continuousOn hp (P : Measure X) hℓ hM D N ε).mono
      (fun lam hlam ↦ hδ₀_pos.le.trans hlam.1)
  obtain ⟨lamStar, hlamStar_mem, hlamStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨δ₀, le_rfl, hδ₀_lt_L.le⟩ hgN_cont
  have hlamStar_pos : 0 < lamStar := hδ₀_pos.trans_le hlamStar_mem.1
  have hlamStar_lt : lamStar < L_max := by
    by_contra hge
    have h_eq : lamStar = L_max := le_antisymm hlamStar_mem.2 (not_lt.mp hge)
    have hδ₀_bound : gN δ₀ ≤ δ₀ * ε ^ p + M := by
      have h1 := integral_mono
        (finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D N hδ₀_pos.le)
        (integrable_const M) fun x ↦
          (finiteDualIntegrand_bounds hp hM D N hδ₀_pos.le x).2.1.trans
            (finiteDualIntegrand_bounds hp hM D N hδ₀_pos.le x).2.2
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      dsimp [gN, finiteDualObj]; linarith
    have hL_bound : δ₀ * ε ^ p + M < gN L_max := by
      have h1 := integral_mono (integrable_const (-M))
        (finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D N (hδ₀_pos.le.trans hδ₀_lt_L.le))
        fun x ↦ (finiteDualIntegrand_bounds hp hM D N (hδ₀_pos.le.trans hδ₀_lt_L.le) x).1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      have hL_val : L_max * ε ^ p = (2 * M + δ₀ * ε ^ p + 1) + (δ₀ + 1) * ε ^ p := by
        dsimp [L_max]; field_simp [hεp_pos.ne']; ring
      dsimp [gN, finiteDualObj]; nlinarith
    have hmin_δ₀ : gN lamStar ≤ gN δ₀ := hlamStar_min ⟨le_rfl, hδ₀_lt_L.le⟩
    rw [h_eq] at hmin_δ₀
    linarith
  let val : X → Fin (N + 2) → ℝ := fun x k ↦ candVal ℓ D x k
  let cost : X → Fin (N + 2) → ℝ := fun x k ↦ candCost p D x k
  let pt : X → Fin (N + 2) → X := fun x k ↦ candPt D x k
  have hval_meas (k : Fin (N + 2)) : Measurable (fun x ↦ val x k) := by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [val, candVal, candPt, Fin.cases_zero]; exact hℓ.measurable
    · simp only [val, candVal, candPt, Fin.cases_succ]; exact measurable_const
  have hcost_meas (k : Fin (N + 2)) : Measurable (fun x ↦ cost x k) := by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [cost, candCost, candPt, Fin.cases_zero, dist_self, Real.zero_rpow hp.ne']
      exact measurable_const
    · simp only [cost, candCost, candPt, Fin.cases_succ]
      exact ((continuous_dist.comp (continuous_id.prodMk continuous_const)).rpow_const
        fun _ ↦ Or.inr hp.le).measurable
  have hpt_meas (k : Fin (N + 2)) : Measurable (fun x ↦ pt x k) :=
    Fin.cases measurable_id (fun _ ↦ measurable_const) k
  have hcost_nn (x : X) (k : Fin (N + 2)) : 0 ≤ cost x k := Real.rpow_nonneg dist_nonneg p
  have hopt_cost_bound : ∀ {lam : ℝ}, δ₀ / 2 ≤ lam → ∀ x (k : Fin (N + 2)),
      val x k - lam * cost x k = finiteDualIntegrand p ℓ D N lam x →
      cost x k ≤ 4 * M / δ₀ := by
    intro lam hlam x k hmax
    have h0 : ℓ x ≤ val x k - lam * cost x k := hmax ▸ le_max_left _ _
    have h1 : val x k ≤ M := (abs_le.mp (hM _)).2
    have h2 : -M ≤ ℓ x := (abs_le.mp (hM x)).1
    have hprod : (δ₀ / 2) * cost x k ≤ lam * cost x k :=
      mul_le_mul_of_nonneg_right hlam (hcost_nn x k)
    have h3 : (δ₀ / 2) * cost x k ≤ 2 * M := by linarith
    have : cost x k ≤ (2 * M) / (δ₀ / 2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith [show (2 * M) / (δ₀ / 2) = 4 * M / δ₀ by ring]
  have hφ_lip : ∀ {lam₁ lam₂ : ℝ}, δ₀ / 2 ≤ lam₁ → lam₁ ≤ lam₂ → ∀ x,
      0 ≤ finiteDualIntegrand p ℓ D N lam₁ x - finiteDualIntegrand p ℓ D N lam₂ x ∧
        finiteDualIntegrand p ℓ D N lam₁ x - finiteDualIntegrand p ℓ D N lam₂ x ≤
          (lam₂ - lam₁) * (4 * M / δ₀) := by
    intro lam₁ lam₂ h1 h12 x
    rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N lam₁ x,
      finiteDualIntegrand_eq_fin_sup p hp ℓ D N lam₂ x]
    set k₁ := argmaxSelectorMin val cost lam₁ x
    set k₂ := argmaxSelectorMin val cost lam₂ x
    have hk1 := argmaxSelectorMin_spec val cost lam₁ x
    have hk2 := argmaxSelectorMin_spec val cost lam₂ x
    have hsup1_eq : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun k ↦ val x k - lam₁ * cost x k) = val x k₁ - lam₁ * cost x k₁ := hk1.1.symm
    have hsup2_eq : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun k ↦ val x k - lam₂ * cost x k) = val x k₂ - lam₂ * cost x k₂ := hk2.1.symm
    have hk2_le1 : val x k₂ - lam₁ * cost x k₂ ≤ val x k₁ - lam₁ * cost x k₁ := by
      rw [← hsup1_eq]
      exact Finset.le_sup' (fun k ↦ val x k - lam₁ * cost x k) (Finset.mem_univ k₂)
    have hk1_le2 : val x k₁ - lam₂ * cost x k₁ ≤ val x k₂ - lam₂ * cost x k₂ := by
      rw [← hsup2_eq]
      exact Finset.le_sup' (fun k ↦ val x k - lam₂ * cost x k) (Finset.mem_univ k₁)
    have hc1 : cost x k₁ ≤ 4 * M / δ₀ := by
      refine hopt_cost_bound h1 x k₁ ?_
      rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N lam₁ x, hsup1_eq]
    have hdiff_nn : 0 ≤ (val x k₁ - lam₁ * cost x k₁) - (val x k₂ - lam₂ * cost x k₂) := by
      have : lam₁ * cost x k₂ ≤ lam₂ * cost x k₂ :=
        mul_le_mul_of_nonneg_right h12 (hcost_nn x k₂)
      linarith
    have hdiff_le : (val x k₁ - lam₁ * cost x k₁) - (val x k₂ - lam₂ * cost x k₂) ≤
        (lam₂ - lam₁) * (4 * M / δ₀) := by
      have : (val x k₁ - lam₁ * cost x k₁) - (val x k₂ - lam₂ * cost x k₂) ≤
          (lam₂ - lam₁) * cost x k₁ := by linarith
      exact this.trans (mul_le_mul_of_nonneg_left hc1 (by linarith))
    rw [hsup1_eq, hsup2_eq]
    exact ⟨hdiff_nn, hdiff_le⟩
  let kMin : X → Fin (N + 2) := argmaxSelectorMin val cost lamStar
  let kMax : X → Fin (N + 2) := argmaxSelectorMax val cost lamStar
  have hkMin_meas : Measurable kMin := argmaxSelectorMin_measurable hval_meas hcost_meas lamStar
  have hkMax_meas : Measurable kMax := argmaxSelectorMax_measurable hval_meas hcost_meas lamStar
  have hkMin_spec (x : X) := argmaxSelectorMin_spec val cost lamStar x
  have hkMax_spec (x : X) := argmaxSelectorMax_spec val cost lamStar x
  have hcost_kMin_le (x : X) : cost x (kMin x) ≤ 4 * M / δ₀ :=
    @hopt_cost_bound lamStar (by linarith [hlamStar_mem.1]) x (kMin x) (by
      rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x]
      exact (hkMin_spec x).1)
  have hcost_kMax_le (x : X) : cost x (kMax x) ≤ 4 * M / δ₀ :=
    @hopt_cost_bound lamStar (by linarith [hlamStar_mem.1]) x (kMax x) (by
      rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x]
      exact (hkMax_spec x).1)
  have hcost_meas_fn (sel : X → Fin (N + 2)) (hsel : Measurable sel) :
      Measurable (fun x ↦ cost x (sel x)) := by
    have : (fun x ↦ cost x (sel x)) =
        fun x ↦ ∑ k : Fin (N + 2), if sel x = k then cost x k else 0 := by
      funext x; rw [Finset.sum_eq_single (sel x)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact Measurable.ite (measurableSet_eq_fun hsel measurable_const)
      (hcost_meas k) measurable_const
  have hval_meas_fn (sel : X → Fin (N + 2)) (hsel : Measurable sel) :
      Measurable (fun x ↦ val x (sel x)) := by
    have : (fun x ↦ val x (sel x)) =
        fun x ↦ ∑ k : Fin (N + 2), if sel x = k then val x k else 0 := by
      funext x; rw [Finset.sum_eq_single (sel x)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact Measurable.ite (measurableSet_eq_fun hsel measurable_const) (hval_meas k) measurable_const
  have hcost_kMin_int : Integrable (fun x ↦ cost x (kMin x)) (P : Measure X) :=
    Integrable.of_bound (hcost_meas_fn kMin hkMin_meas).aestronglyMeasurable (4 * M / δ₀)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hcost_nn x (kMin x))]; exact hcost_kMin_le x)
  have hcost_kMax_int : Integrable (fun x ↦ cost x (kMax x)) (P : Measure X) :=
    Integrable.of_bound (hcost_meas_fn kMax hkMax_meas).aestronglyMeasurable (4 * M / δ₀)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hcost_nn x (kMax x))]; exact hcost_kMax_le x)
  have hkMin_cost_le : ∫ x, cost x (kMin x) ∂(P : Measure X) ≤ ε ^ p := by
    have h_ev (x : X) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (finiteDualIntegrand p ℓ D N (lamStar + h) x -
          finiteDualIntegrand p ℓ D N lamStar x) / h = -cost x (kMin x) := by
      let obj0 : Fin (N + 2) → ℝ := fun k ↦ val x k - lamStar * cost x k
      let sup0 := Finset.sup' Finset.univ Finset.univ_nonempty obj0
      let Anot := Finset.univ.filter fun k : Fin (N + 2) ↦ obj0 k < sup0
      let C_up := Finset.univ.sup' Finset.univ_nonempty (cost x) + 1
      have hC_pos : 0 < C_up := by
        have h0 := Finset.le_sup' (cost x) (Finset.mem_univ (0 : Fin (N + 2)))
        have hnn := hcost_nn x 0
        linarith
      by_cases hAne : Anot.Nonempty
      · let gap := Anot.inf' hAne fun k ↦ sup0 - obj0 k
        have hgap_pos : 0 < gap := by
          obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hAne fun k ↦ sup0 - obj0 k
          have hklt : obj0 k < sup0 := (Finset.mem_filter.mp hk).2
          linarith
        refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
          ⟨gap / C_up, div_pos hgap_pos hC_pos, fun {h} hdist (hh_pos : 0 < h) ↦ ?_⟩)
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hdist
        have h_sup_eq : finiteDualIntegrand p ℓ D N (lamStar + h) x =
            val x (kMin x) - (lamStar + h) * cost x (kMin x) := by
          rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N (lamStar + h) x]
          refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
            (Finset.le_sup' (fun k ↦ val x k - (lamStar + h) * cost x k) (Finset.mem_univ (kMin x)))
          by_cases hkA : k ∈ Anot
          · have hgap_le : gap ≤ sup0 - obj0 k := Finset.inf'_le _ hkA
            have hc_le : cost x (kMin x) ≤ C_up - 1 := by
              dsimp [C_up]; linarith [Finset.le_sup' (cost x) (Finset.mem_univ (kMin x))]
            have h0_eq : obj0 (kMin x) = sup0 := (hkMin_spec x).1
            have h1 : val x k - (lamStar + h) * cost x k ≤ obj0 k := by
              nlinarith [hcost_nn x k]
            have h2 : h * cost x (kMin x) < gap := by
              calc h * cost x (kMin x) ≤ h * C_up :=
                    mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
                _ < (gap / C_up) * C_up := mul_lt_mul_of_pos_right hdist hC_pos
                _ = gap := div_mul_cancel₀ _ hC_pos.ne'
            linarith
          · have hk_eq : obj0 k = sup0 := le_antisymm
              (Finset.le_sup' obj0 (Finset.mem_univ k))
              (not_lt.mp fun hlt ↦ hkA (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
            have hc_le : cost x (kMin x) ≤ cost x k := (hkMin_spec x).2 k hk_eq
            have h0_eq : obj0 (kMin x) = sup0 := (hkMin_spec x).1
            nlinarith
        rw [h_sup_eq, finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x,
          show Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ val x k - lamStar * cost x k) =
            val x (kMin x) - lamStar * cost x (kMin x) from (hkMin_spec x).1.symm]
        field_simp [hh_pos.ne']; ring
      · refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun {h} (hh_pos : 0 < h) ↦ ?_)
        have h_sup_eq : finiteDualIntegrand p ℓ D N (lamStar + h) x =
            val x (kMin x) - (lamStar + h) * cost x (kMin x) := by
          rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N (lamStar + h) x]
          refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
            (Finset.le_sup' (fun k ↦ val x k - (lamStar + h) * cost x k) (Finset.mem_univ (kMin x)))
          have hk_eq : obj0 k = sup0 := le_antisymm
            (Finset.le_sup' obj0 (Finset.mem_univ k))
            (not_lt.mp fun hlt ↦ hAne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩⟩)
          have hc_le : cost x (kMin x) ≤ cost x k := (hkMin_spec x).2 k hk_eq
          have h0_eq : obj0 (kMin x) = sup0 := (hkMin_spec x).1
          nlinarith
        rw [h_sup_eq, finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x,
          show Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ val x k - lamStar * cost x k) =
            val x (kMin x) - lamStar * cost x (kMin x) from (hkMin_spec x).1.symm]
        field_simp [hh_pos.ne']; ring
    have h_tend : Tendsto (fun h : ℝ ↦ (gN (lamStar + h) - gN lamStar) / h) (𝓝[>] 0)
        (𝓝 (ε ^ p - ∫ x, cost x (kMin x) ∂(P : Measure X))) := by
      have h_int_tend : Tendsto (fun h : ℝ ↦
          ∫ x, (finiteDualIntegrand p ℓ D N (lamStar + h) x -
            finiteDualIntegrand p ℓ D N lamStar x) / h ∂(P : Measure X))
          (𝓝[>] 0) (𝓝 (∫ x, (-cost x (kMin x)) ∂(P : Measure X))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 4 * M / δ₀) ?_ ?_
          (integrable_const _)
          (Eventually.of_forall fun x ↦ (tendsto_const_nhds (x := -cost x (kMin x))).congr'
            ((h_ev x).mono fun _ h ↦ h.symm))
        · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          have m1 := (finiteDualIntegrand_continuous_x hp.le hℓ D N (lamStar + h)).measurable
          have m2 := (finiteDualIntegrand_continuous_x hp.le hℓ D N lamStar).measurable
          exact ((m1.sub m2).div_const h).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          refine Eventually.of_forall fun x ↦ ?_
          have hl := @hφ_lip lamStar (lamStar + h) (by linarith [hlamStar_mem.1]) (by linarith) x
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hh]
          refine div_le_of_le_mul₀ hh.le (div_nonneg (by linarith) hδ₀_pos.le) ?_
          rw [abs_sub_comm, abs_of_nonneg hl.1]
          exact hl.2.trans_eq (by ring)
      have h_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ), (gN (lamStar + h) - gN lamStar) / h =
          ε ^ p + ∫ x, (finiteDualIntegrand p ℓ D N (lamStar + h) x -
            finiteDualIntegrand p ℓ D N lamStar x) / h ∂(P : Measure X) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        have hi1 := finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D N (lam := lamStar + h)
          (by linarith [hlamStar_mem.1])
        have hi2 := finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D N hlamStar_pos.le
        rw [integral_div, integral_sub hi1 hi2]
        dsimp [gN, finiteDualObj]
        field_simp [hh.ne']; ring
      have h_tot := (tendsto_const_nhds (x := ε ^ p)).add h_int_tend
      rw [integral_neg, ← sub_eq_add_neg] at h_tot
      exact h_tot.congr' (h_eq.mono fun h hh ↦ hh.symm)
    have h_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ (gN (lamStar + h) - gN lamStar) / h := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlamStar_lt)] with h ⟨hh0, hhL⟩
      exact div_nonneg
        (sub_nonneg.mpr (hlamStar_min ⟨by linarith [hlamStar_mem.1], by linarith⟩)) hh0.le
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds h_tend h_nn]
  -- Pushforward helper for any measurable selector `sel : X → Fin (N + 2)`
  have hsel_push (sel : X → Fin (N + 2)) (hsel : Measurable sel)
      (hsel_int : Integrable (fun x ↦ cost x (sel x)) (P : Measure X)) :
      let f : X → X := fun x ↦ pt x (sel x)
      let g : X → X × X := fun x ↦ (f x, x)
      let π : Measure (X × X) := (P : Measure X).map g
      let Q : Measure X := (P : Measure X).map f
      Measurable f ∧ Measurable g ∧ IsCoupling π Q (P : Measure X) ∧
        (∫ y, ℓ y ∂Q = ∫ x, val x (sel x) ∂(P : Measure X)) ∧
        (∫⁻ z, edist z.1 z.2 ^ p ∂π = ENNReal.ofReal (∫ x, cost x (sel x) ∂(P : Measure X))) := by
    dsimp only
    have hf_meas : Measurable (fun x ↦ pt x (sel x)) := by
      intro s hs
      have hpre : (fun x ↦ pt x (sel x)) ⁻¹' s =
          ⋃ k : Fin (N + 2), {x | sel x = k} ∩ {x | pt x k ∈ s} := by
        ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun hx ↦ ⟨sel x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun k ↦
        (measurableSet_eq_fun hsel measurable_const).inter ((hpt_meas k) hs)
    have hg_meas : Measurable (fun x ↦ (pt x (sel x), x)) := hf_meas.prodMk measurable_id
    have hcp : IsCoupling ((P : Measure X).map fun x ↦ (pt x (sel x), x))
        ((P : Measure X).map fun x ↦ pt x (sel x)) (P : Measure X) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.map_map measurable_fst hg_meas]; rfl
      · rw [Measure.map_map measurable_snd hg_meas]; exact Measure.map_id
    have hint_ℓ : ∫ y, ℓ y ∂((P : Measure X).map fun x ↦ pt x (sel x)) =
        ∫ x, val x (sel x) ∂(P : Measure X) := by
      rw [integral_map hf_meas.aemeasurable hℓ.measurable.aestronglyMeasurable]
      rfl
    have hdist_eq : ∫⁻ z, edist z.1 z.2 ^ p ∂((P : Measure X).map fun x ↦ (pt x (sel x), x)) =
        ENNReal.ofReal (∫ x, cost x (sel x) ∂(P : Measure X)) := by
      rw [lintegral_map (by fun_prop) hg_meas]
      have hcongr : (fun x ↦ edist (pt x (sel x)) x ^ p) =
          fun x ↦ ENNReal.ofReal (cost x (sel x)) := by
        funext x
        rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
        rfl
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsel_int
        (Eventually.of_forall fun x ↦ hcost_nn x _)]
    exact ⟨hf_meas, hg_meas, hcp, hint_ℓ, hdist_eq⟩
  -- Case split on `lamStar = δ₀` vs `δ₀ < lamStar`
  by_cases hleft : lamStar = δ₀
  · rcases hsel_push kMin hkMin_meas hcost_kMin_int with
      ⟨hf_meas, hg_meas, hcp, hint_ℓ, hdist_eq⟩
    have := hcp.isProbabilityMeasure
    let Q_w : ProbabilityMeasure X :=
      ⟨(P : Measure X).map (fun x ↦ pt x (kMin x)), ⟨by
        rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
    have hQ_ball : Q_w ∈ wassersteinBall p ε (P : Measure X) := by
      have hcp_w : IsCoupling ((P : Measure X).map fun x ↦ (pt x (kMin x), x))
          (Q_w : Measure X) (P : Measure X) := hcp
      dsimp [wassersteinBall, wassersteinPCost]
      refine (iInf₂_le ((P : Measure X).map fun x ↦ (pt x (kMin x), x)) hcp_w).trans ?_
      rw [hdist_eq]
      exact ENNReal.ofReal_le_ofReal hkMin_cost_le
    refine ⟨Q_w, hQ_ball, ?_⟩
    have hgN_lam : I_inf - δ / 4 < gN lamStar := hN lamStar hlamStar_mem
    have hδ₀_eps : δ₀ * ε ^ p ≤ δ / 4 := by
      dsimp [δ₀]
      have hpos1 : (0 : ℝ) < ε ^ p + 1 := by positivity
      calc δ / (4 * (ε ^ p + 1)) * ε ^ p
          = (δ / 4) * (ε ^ p / (ε ^ p + 1)) := by field_simp [hpos1.ne']
        _ ≤ (δ / 4) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos1).mpr (by linarith))
            (by linarith)
        _ = δ / 4 := mul_one _
    have hφ_int_eq : ∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X) =
        (∫ x, val x (kMin x) ∂(P : Measure X)) -
          lamStar * ∫ x, cost x (kMin x) ∂(P : Measure X) := by
      have h_pt : ∀ x, finiteDualIntegrand p ℓ D N lamStar x =
          val x (kMin x) - lamStar * cost x (kMin x) := fun x ↦ by
        rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x]
        exact (hkMin_spec x).1.symm
      rw [integral_congr_ae (Eventually.of_forall h_pt),
        integral_sub ?_ (hcost_kMin_int.const_mul _), integral_const_mul]
      exact Integrable.of_bound (hval_meas_fn kMin hkMin_meas).aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM _)
    have h_val_ge : gN lamStar - lamStar * ε ^ p ≤ ∫ y, ℓ y ∂(Q_w : Measure X) := by
      dsimp [Q_w]
      rw [hint_ℓ]
      dsimp [gN, finiteDualObj]
      rw [hφ_int_eq]
      linarith [mul_nonneg hlamStar_pos.le
        (integral_nonneg (μ := (P : Measure X)) fun x ↦ hcost_nn x (kMin x))]
    rw [hleft] at h_val_ge hgN_lam
    linarith [h_inf_ge]
  · have hlamStar_gt : δ₀ < lamStar := lt_of_le_of_ne hlamStar_mem.1 (Ne.symm hleft)
    -- Left-derivative inequality: `ε ^ p ≤ ∫ cost(kMax) dP`
    have hkMax_cost_ge : ε ^ p ≤ ∫ x, cost x (kMax x) ∂(P : Measure X) := by
      have h_ev (x : X) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          (finiteDualIntegrand p ℓ D N lamStar x -
            finiteDualIntegrand p ℓ D N (lamStar - h) x) / h = -cost x (kMax x) := by
        let obj0 : Fin (N + 2) → ℝ := fun k ↦ val x k - lamStar * cost x k
        let sup0 := Finset.sup' Finset.univ Finset.univ_nonempty obj0
        let Anot := Finset.univ.filter fun k : Fin (N + 2) ↦ obj0 k < sup0
        let C_up := Finset.univ.sup' Finset.univ_nonempty (cost x) + 1
        have hC_pos : 0 < C_up := by
          have h0 := Finset.le_sup' (cost x) (Finset.mem_univ (0 : Fin (N + 2)))
          have hnn := hcost_nn x 0
          linarith
        by_cases hAne : Anot.Nonempty
        · let gap := Anot.inf' hAne fun k ↦ sup0 - obj0 k
          have hgap_pos : 0 < gap := by
            obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hAne fun k ↦ sup0 - obj0 k
            have hklt : obj0 k < sup0 := (Finset.mem_filter.mp hk).2
            linarith
          refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
            ⟨gap / C_up, div_pos hgap_pos hC_pos, fun {h} hdist (hh_pos : 0 < h) ↦ ?_⟩)
          rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hdist
          have h_sup_eq : finiteDualIntegrand p ℓ D N (lamStar - h) x =
              val x (kMax x) - (lamStar - h) * cost x (kMax x) := by
            rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N (lamStar - h) x]
            refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
              (Finset.le_sup' (fun k ↦ val x k - (lamStar - h) * cost x k)
                (Finset.mem_univ (kMax x)))
            by_cases hkA : k ∈ Anot
            · have hgap_le : gap ≤ sup0 - obj0 k := Finset.inf'_le _ hkA
              have h0_eq : obj0 (kMax x) = sup0 := (hkMax_spec x).1
              have h1 : val x k - (lamStar - h) * cost x k ≤ obj0 k + h * cost x k := by
                dsimp [obj0]; linarith
              have hc_k : cost x k ≤ C_up - 1 := by
                dsimp [C_up]; linarith [Finset.le_sup' (cost x) (Finset.mem_univ k)]
              have h2 : h * cost x k < gap := by
                calc h * cost x k ≤ h * C_up :=
                      mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
                  _ < (gap / C_up) * C_up := mul_lt_mul_of_pos_right hdist hC_pos
                  _ = gap := div_mul_cancel₀ _ hC_pos.ne'
              have h3 := hcost_nn x (kMax x)
              nlinarith
            · have hk_eq : obj0 k = sup0 := le_antisymm
                (Finset.le_sup' obj0 (Finset.mem_univ k))
                (not_lt.mp fun hlt ↦ hkA (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
              have hc_le : cost x k ≤ cost x (kMax x) := (hkMax_spec x).2 k hk_eq
              have h0_eq : obj0 (kMax x) = sup0 := (hkMax_spec x).1
              nlinarith
          rw [h_sup_eq, finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x,
            show Finset.sup' Finset.univ Finset.univ_nonempty
                (fun k ↦ val x k - lamStar * cost x k) =
              val x (kMax x) - lamStar * cost x (kMax x) from (hkMax_spec x).1.symm]
          field_simp [hh_pos.ne']; ring
        · refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun {h} (hh_pos : 0 < h) ↦ ?_)
          have h_sup_eq : finiteDualIntegrand p ℓ D N (lamStar - h) x =
              val x (kMax x) - (lamStar - h) * cost x (kMax x) := by
            rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N (lamStar - h) x]
            refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
              (Finset.le_sup' (fun k ↦ val x k - (lamStar - h) * cost x k)
                (Finset.mem_univ (kMax x)))
            have hk_eq : obj0 k = sup0 := le_antisymm
              (Finset.le_sup' obj0 (Finset.mem_univ k))
              (not_lt.mp fun hlt ↦ hAne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩⟩)
            have hc_le : cost x k ≤ cost x (kMax x) := (hkMax_spec x).2 k hk_eq
            have h0_eq : obj0 (kMax x) = sup0 := (hkMax_spec x).1
            nlinarith
          rw [h_sup_eq, finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x,
            show Finset.sup' Finset.univ Finset.univ_nonempty
                (fun k ↦ val x k - lamStar * cost x k) =
              val x (kMax x) - lamStar * cost x (kMax x) from (hkMax_spec x).1.symm]
          field_simp [hh_pos.ne']; ring
      let r_lim := min (lamStar - δ₀) (δ₀ / 2)
      have hr_pos : 0 < r_lim := lt_min (sub_pos.mpr hlamStar_gt) (by positivity)
      have h_tend : Tendsto (fun h : ℝ ↦ (gN lamStar - gN (lamStar - h)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (ε ^ p - ∫ x, cost x (kMax x) ∂(P : Measure X))) := by
        have h_int_tend : Tendsto (fun h : ℝ ↦
            ∫ x, (finiteDualIntegrand p ℓ D N lamStar x -
              finiteDualIntegrand p ℓ D N (lamStar - h) x) / h ∂(P : Measure X))
            (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, (-cost x (kMax x)) ∂(P : Measure X))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 4 * M / δ₀) ?_ ?_
            (integrable_const _)
            (Eventually.of_forall fun x ↦ (tendsto_const_nhds (x := -cost x (kMax x))).congr'
              ((h_ev x).mono fun _ h ↦ h.symm))
          · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
            have m1 := (finiteDualIntegrand_continuous_x hp.le hℓ D N lamStar).measurable
            have m2 := (finiteDualIntegrand_continuous_x hp.le hℓ D N (lamStar - h)).measurable
            exact ((m1.sub m2).div_const h).aestronglyMeasurable
          · filter_upwards [Ioo_mem_nhdsGT hr_pos] with h ⟨hh0, hhr⟩
            refine Eventually.of_forall fun x ↦ ?_
            have hl := @hφ_lip (lamStar - h) lamStar
              (by have : h ≤ δ₀ / 2 := hhr.le.trans (min_le_right _ _); linarith [hlamStar_mem.1])
              (by linarith) x
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hh0]
            refine div_le_of_le_mul₀ hh0.le (div_nonneg (by linarith) hδ₀_pos.le) ?_
            rw [abs_sub_comm, abs_of_nonneg hl.1]
            exact hl.2.trans_eq (by ring)
        have h_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ), (gN lamStar - gN (lamStar - h)) / h =
            ε ^ p + ∫ x, (finiteDualIntegrand p ℓ D N lamStar x -
              finiteDualIntegrand p ℓ D N (lamStar - h) x) / h ∂(P : Measure X) := by
          filter_upwards [Ioo_mem_nhdsGT hr_pos] with h ⟨hh0, hhr⟩
          have hsub_nn : 0 ≤ lamStar - h := by
            have : h ≤ lamStar - δ₀ := hhr.le.trans (min_le_left _ _)
            linarith [hδ₀_pos]
          have hi1 := finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D N hlamStar_pos.le
          have hi2 := finiteDualIntegrand_integrable hp (P : Measure X) hℓ hM D N hsub_nn
          rw [integral_div, integral_sub hi1 hi2]
          dsimp [gN, finiteDualObj]
          field_simp [hh0.ne']; ring
        have h_tot := (tendsto_const_nhds (x := ε ^ p)).add h_int_tend
        rw [integral_neg, ← sub_eq_add_neg] at h_tot
        exact h_tot.congr' (h_eq.mono fun h hh ↦ hh.symm)
      have h_np : ∀ᶠ h in 𝓝[>] (0 : ℝ), (gN lamStar - gN (lamStar - h)) / h ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with h ⟨hh0, hhr⟩
        have hle_lam : lamStar - h ∈ Icc δ₀ L_max :=
          ⟨by have := hhr.le.trans (min_le_left _ _); linarith,
           by linarith [hlamStar_mem.2]⟩
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlamStar_min hle_lam)) hh0.le
      linarith [le_of_tendsto_of_tendsto h_tend tendsto_const_nhds h_np]
    -- Convex mixture of `kMin` and `kMax` pushforwards
    rcases hsel_push kMin hkMin_meas hcost_kMin_int with
      ⟨hf1, hg1, hcp1, hint1, hdist1⟩
    rcases hsel_push kMax hkMax_meas hcost_kMax_int with
      ⟨hf2, hg2, hcp2, hint2, hdist2⟩
    let cMin : ℝ := ∫ x, cost x (kMin x) ∂(P : Measure X)
    let cMax : ℝ := ∫ x, cost x (kMax x) ∂(P : Measure X)
    have hcm : cMin ≤ cMax := hkMin_cost_le.trans hkMax_cost_ge
    let t : ℝ := if cMax = cMin then 1 else (cMax - ε ^ p) / (cMax - cMin)
    have ht0 : 0 ≤ t := by
      dsimp [t]; split_ifs with heq
      · exact zero_le_one
      · have hpos_diff : 0 < cMax - cMin :=
          lt_of_le_of_ne (sub_nonneg.mpr hcm) (sub_ne_zero.mpr heq).symm
        exact div_nonneg (by linarith) hpos_diff.le
    have ht1 : t ≤ 1 := by
      dsimp [t]; split_ifs with heq
      · exact le_rfl
      · have hpos_diff : 0 < cMax - cMin :=
          lt_of_le_of_ne (sub_nonneg.mpr hcm) (sub_ne_zero.mpr heq).symm
        exact (div_le_one hpos_diff).mpr (by linarith)
    have ht_mix : t * cMin + (1 - t) * cMax = ε ^ p := by
      dsimp [t]; split_ifs with heq
      · linarith
      · have hne : cMax - cMin ≠ 0 := sub_ne_zero.mpr heq
        field_simp [hne]; ring
    let f1 : X → X := fun x ↦ pt x (kMin x)
    let f2 : X → X := fun x ↦ pt x (kMax x)
    let π₁ : Measure (X × X) := (P : Measure X).map fun x ↦ (f1 x, x)
    let π₂ : Measure (X × X) := (P : Measure X).map fun x ↦ (f2 x, x)
    let Q₁ : Measure X := (P : Measure X).map f1
    let Q₂ : Measure X := (P : Measure X).map f2
    let πt : Measure (X × X) := ENNReal.ofReal t • π₁ + ENNReal.ofReal (1 - t) • π₂
    let Qt : Measure X := ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂
    have h_sum1 : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add ht0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
    have hQt_prob : IsProbabilityMeasure Qt := by
      constructor
      have h1 : Q₁ univ = 1 := by
        rw [Measure.map_apply hf1 MeasurableSet.univ, preimage_univ, measure_univ]
      have h2 : Q₂ univ = 1 := by
        rw [Measure.map_apply hf2 MeasurableSet.univ, preimage_univ, measure_univ]
      simp only [Qt, Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h2, mul_one, h_sum1]
    have hπt_cp : IsCoupling πt Qt (P : Measure X) := by
      refine ⟨?_, ?_⟩
      · dsimp [πt, Qt]
        rw [Measure.map_add _ _ measurable_fst,
          Measure.map_smul _ measurable_fst.aemeasurable,
          Measure.map_smul _ measurable_fst.aemeasurable, hcp1.map_fst, hcp2.map_fst]
      · dsimp [πt]
        rw [Measure.map_add _ _ measurable_snd,
          Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_smul _ measurable_snd.aemeasurable,
          hcp1.map_snd, hcp2.map_snd, ← add_smul, h_sum1, one_smul]
    let Q_w : ProbabilityMeasure X := ⟨Qt, hQt_prob⟩
    have hQ_ball : Q_w ∈ wassersteinBall p ε (P : Measure X) := by
      have hcp_w : IsCoupling πt (Q_w : Measure X) (P : Measure X) := hπt_cp
      dsimp [wassersteinBall, wassersteinPCost]
      refine (iInf₂_le πt hcp_w).trans ?_
      have hlint : ∫⁻ z, edist z.1 z.2 ^ p ∂πt =
          ENNReal.ofReal t * ∫⁻ z, edist z.1 z.2 ^ p ∂π₁ +
            ENNReal.ofReal (1 - t) * ∫⁻ z, edist z.1 z.2 ^ p ∂π₂ := by
        simp [πt, lintegral_add_measure, lintegral_smul_measure]
      rw [hlint, hdist1, hdist2, ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (mul_nonneg ht0 (integral_nonneg fun x ↦ hcost_nn x _))
          (mul_nonneg (by linarith) (integral_nonneg fun x ↦ hcost_nn x _))]
      have h_eq_c : t * cMin + (1 - t) * cMax = ε ^ p := ht_mix
      rw [show t * (∫ x, cost x (kMin x) ∂(P : Measure X)) +
          (1 - t) * (∫ x, cost x (kMax x) ∂(P : Measure X)) = ε ^ p from h_eq_c]
    refine ⟨Q_w, hQ_ball, ?_⟩
    have hℓ_int1 : Integrable ℓ Q₁ :=
      Integrable.of_bound hℓ.measurable.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
    have hℓ_int2 : Integrable ℓ Q₂ :=
      Integrable.of_bound hℓ.measurable.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
    have hQt_eval : ∫ y, ℓ y ∂(Q_w : Measure X) =
        t * (∫ x, val x (kMin x) ∂(P : Measure X)) +
          (1 - t) * (∫ x, val x (kMax x) ∂(P : Measure X)) := by
      dsimp [Q_w, Qt]
      rw [integral_add_measure (hℓ_int1.smul_measure (by simp)) (hℓ_int2.smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith), hint1, hint2]
    have hφ1_eq : ∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X) =
        (∫ x, val x (kMin x) ∂(P : Measure X)) - lamStar * cMin := by
      have h_pt : ∀ x, finiteDualIntegrand p ℓ D N lamStar x =
          val x (kMin x) - lamStar * cost x (kMin x) := fun x ↦ by
        rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x]
        exact (hkMin_spec x).1.symm
      rw [integral_congr_ae (Eventually.of_forall h_pt),
        integral_sub ?_ (hcost_kMin_int.const_mul _), integral_const_mul]
      exact Integrable.of_bound (hval_meas_fn kMin hkMin_meas).aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM _)
    have hφ2_eq : ∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X) =
        (∫ x, val x (kMax x) ∂(P : Measure X)) - lamStar * cMax := by
      have h_pt : ∀ x, finiteDualIntegrand p ℓ D N lamStar x =
          val x (kMax x) - lamStar * cost x (kMax x) := fun x ↦ by
        rw [finiteDualIntegrand_eq_fin_sup p hp ℓ D N lamStar x]
        exact (hkMax_spec x).1.symm
      rw [integral_congr_ae (Eventually.of_forall h_pt),
        integral_sub ?_ (hcost_kMax_int.const_mul _), integral_const_mul]
      exact Integrable.of_bound (hval_meas_fn kMax hkMax_meas).aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM _)
    have h_exact : ∫ y, ℓ y ∂(Q_w : Measure X) = gN lamStar := by
      rw [hQt_eval]
      have h1 : ∫ x, val x (kMin x) ∂(P : Measure X) =
          (∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X)) + lamStar * cMin := by
        linarith
      have h2 : ∫ x, val x (kMax x) ∂(P : Measure X) =
          (∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X)) + lamStar * cMax := by
        linarith
      rw [h1, h2]
      dsimp [gN, finiteDualObj]
      calc t * ((∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X)) + lamStar * cMin) +
            (1 - t) * ((∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X)) +
              lamStar * cMax)
          = (∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X)) +
              lamStar * (t * cMin + (1 - t) * cMax) := by ring
        _ = lamStar * ε ^ p + ∫ x, finiteDualIntegrand p ℓ D N lamStar x ∂(P : Measure X) := by
            rw [ht_mix]; ring
    have hgN_lam : I_inf - δ / 4 < gN lamStar := hN lamStar hlamStar_mem
    linarith [h_inf_ge]

/-- **Blanchet–Murthy / Gao–Kleywegt strong Wasserstein DRO duality on general Polish Borel spaces
(23.23).** Generalizes [gaokleywegt2023] Theorem 1 to arbitrary complete second-countable metric
Borel probability spaces `(X, d, P)` without compactness or finite `p`-th moment assumptions:
for every `p > 0` (covering `p ≥ 1`), radius `ε ≥ 0`, and bounded continuous loss `|ℓ| ≤ M`,
`droPrimalSup p ε P ℓ = droDualInf p ℓ P ε`, and when `ε > 0`, for every `δ > 0` there exists
`Q_δ ∈ wassersteinBall p ε P` achieving within `δ` of the dual infimum. -/
@[main_result, cite gaokleywegt2023 "Theorem 1" (relation := generalizes)]
theorem wasserstein_dro_strong_duality {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (P : ProbabilityMeasure X) {ℓ : X → ℝ} (hℓ : Continuous ℓ)
    {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) :
    droPrimalSup p ε (P : Measure X) ℓ = droDualInf p ℓ (P : Measure X) ε ∧
      (0 < ε → ∀ δ > 0, ∃ Q ∈ wassersteinBall p ε (P : Measure X),
        droDualInf p ℓ (P : Measure X) ε - δ ≤ ∫ y, ℓ y ∂(Q : Measure X)) := by
  have : Nonempty X := Measure.nonempty_of_neZero (P : Measure X)
  have hweak := wasserstein_dro_weak_duality hp hε P hℓ.measurable hM
  by_cases hε0 : ε = 0
  · subst hε0
    have h_absurd : ¬ (0 < (0 : ℝ)) := lt_irrefl 0
    refine ⟨le_antisymm hweak.2 ?_, fun h ↦ False.elim (h_absurd h)⟩
    have h_at_top : Tendsto (fun lam : ℝ ↦ droDualObj p ℓ (P : Measure X) 0 lam) atTop
        (𝓝 (∫ x, ℓ x ∂(P : Measure X))) := by
      have h_zero_eq : ∀ lam, droDualObj p ℓ (P : Measure X) 0 lam =
          ∫ x, droDualIntegrand p ℓ lam x ∂(P : Measure X) := fun lam ↦ by
        simp [droDualObj, Real.zero_rpow hp.ne']
      simp_rw [h_zero_eq]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
        (eventually_atTop.mpr ⟨0, fun lam hlam ↦
          (droDualIntegrand_measurable hp.le hM hlam).aestronglyMeasurable⟩)
        ?_ (integrable_const M) ?_
      · refine eventually_atTop.mpr ⟨0, fun lam hlam ↦ Eventually.of_forall fun x ↦ ?_⟩
        have hb := droDualIntegrand_bounds hp hM hlam x
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hb.1, hb.2.1⟩
      · refine Eventually.of_forall fun x ↦ ?_
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hℓ.continuousAt (x := x))
          (η / 2) (by linarith)
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
        refine ⟨(2 * M + 1) / r ^ p, fun lam hlam ↦ ?_⟩
        have hlam_nn : 0 ≤ lam :=
          le_trans (div_nonneg (by positivity) (Real.rpow_pos_of_pos hr p).le) hlam
        have h_ge := (droDualIntegrand_bounds hp hM hlam_nn x).2.2
        have h_le : droDualIntegrand p ℓ lam x ≤ ℓ x + η / 2 := by
          refine ciSup_le fun y ↦ ?_
          by_cases hxy : dist x y < r
          · have h1 : |ℓ y - ℓ x| < η / 2 := by
              rw [← Real.dist_eq]; exact hball (by rwa [dist_comm])
            have h2 : ℓ y < ℓ x + η / 2 := by linarith [(abs_lt.mp h1).2]
            have h3 : 0 ≤ lam * dist x y ^ p := mul_nonneg hlam_nn (Real.rpow_nonneg dist_nonneg p)
            linarith
          · push Not at hxy
            have hpow : r ^ p ≤ dist x y ^ p := Real.rpow_le_rpow hr.le hxy hp.le
            have h1 : ℓ y ≤ M := (abs_le.mp (hM y)).2
            have h2 : -M ≤ ℓ x := (abs_le.mp (hM x)).1
            have h3 : 2 * M + 1 ≤ lam * r ^ p :=
              (div_le_iff₀ (Real.rpow_pos_of_pos hr p)).mp hlam
            have h4 : lam * r ^ p ≤ lam * dist x y ^ p := mul_le_mul_of_nonneg_left hpow hlam_nn
            linarith
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
    have hdual_le_P : droDualInf p ℓ (P : Measure X) 0 ≤ ∫ x, ℓ x ∂(P : Measure X) := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      rw [Metric.tendsto_atTop] at h_at_top
      obtain ⟨L, hL⟩ := h_at_top δ hδ
      have hlam_nn : 0 ≤ max L 0 := le_max_right L 0
      have h1 : droDualInf p ℓ (P : Measure X) 0 ≤
          droDualObj p ℓ (P : Measure X) 0 (max L 0) :=
        ciInf_le (f := fun t : Ici (0 : ℝ) ↦ droDualObj p ℓ (P : Measure X) 0 t.1)
          ⟨∫ x, ℓ x ∂(P : Measure X), by
            rintro _ ⟨⟨lam, hl⟩, rfl⟩
            exact hweak.1 P (self_mem_wassersteinBall hp le_rfl P) hl⟩ ⟨max L 0, hlam_nn⟩
      have h2 := hL (max L 0) (le_max_left L 0)
      rw [Real.dist_eq, abs_lt] at h2
      linarith
    have hP_le_sup : ∫ x, ℓ x ∂(P : Measure X) ≤ droPrimalSup p 0 (P : Measure X) ℓ :=
      le_csSup (droPrimal_bddAbove p 0 (P : Measure X) hℓ.measurable hM)
        ⟨P, self_mem_wassersteinBall hp le_rfl P, rfl⟩
    exact hdual_le_P.trans hP_le_sup
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have h_sup_ge : droDualInf p ℓ (P : Measure X) ε ≤ droPrimalSup p ε (P : Measure X) ℓ := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨Q, hQ_ball, hQ_val⟩ := strong_duality_pos_radius hp hε_pos P hℓ hM hδ
      have hQ_le_sup : ∫ y, ℓ y ∂(Q : Measure X) ≤ droPrimalSup p ε (P : Measure X) ℓ :=
        le_csSup (droPrimal_bddAbove p ε (P : Measure X) hℓ.measurable hM) ⟨Q, hQ_ball, rfl⟩
      linarith
    exact ⟨le_antisymm hweak.2 h_sup_ge, fun _ δ hδ ↦
      strong_duality_pos_radius hp hε_pos P hℓ hM hδ⟩

end StrongDualityMain

section CompactAndW1

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Worst-case law attainment on compact metric spaces (23.23).** Generalizes
[blanchetmurthy2019] Theorem 1 to compact metric Borel spaces: `wassersteinBall p ε P` is weakly
compact, and the primal supremum equals the dual infimum and is attained by an actual probability
measure `QStar ∈ wassersteinBall p ε P`. -/
@[main_result, cite blanchetmurthy2019 "Theorem 1" (relation := generalizes)]
theorem wasserstein_dro_compact_attained [CompactSpace X] {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (P : ProbabilityMeasure X) {ℓ : X → ℝ} (hℓ : Continuous ℓ) {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) :
    IsCompact (wassersteinBall p ε (P : Measure X)) ∧
      ∃ QStar ∈ wassersteinBall p ε (P : Measure X),
        ∫ y, ℓ y ∂(QStar : Measure X) = droDualInf p ℓ (P : Measure X) ε := by
  have : CompleteSpace X := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  let C_p : X × X → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ p
  have hC_cont : Continuous C_p :=
    (ENNReal.continuous_rpow_const (y := p)).comp continuous_edist
  let S : Set (ProbabilityMeasure (X × X)) :=
    {π | π.map Prod.snd = P} ∩ {π | ∫⁻ z, C_p z ∂(π : Measure (X × X)) ≤ ENNReal.ofReal (ε ^ p)}
  have hS_closed : IsClosed S :=
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const).inter
      (isClosed_lintegral_probability_sublevel hC_cont.lowerSemicontinuous _)
  have hS_comp : IsCompact S := hS_closed.isCompact
  have himg_eq : wassersteinBall p ε (P : Measure X) = (fun π : ProbabilityMeasure (X × X) ↦
      π.map Prod.fst) '' S := by
    ext Q
    simp only [wassersteinBall, mem_ofPred_eq, mem_image, S, mem_inter_iff]
    constructor
    · intro hQ
      let π_opt := optimalProbabilityCoupling Q P C_p hC_cont.lowerSemicontinuous
      have hcp := isCoupling_optimalProbabilityCoupling Q P C_p hC_cont.lowerSemicontinuous
      have hmin_eq : ∫⁻ z, C_p z ∂(π_opt : Measure (X × X)) =
          wassersteinPCost p (Q : Measure X) (P : Measure X) :=
        optimalProbabilityCoupling_cost_eq_iInf Q P C_p hC_cont.lowerSemicontinuous
      refine ⟨π_opt, ⟨ProbabilityMeasure.toMeasure_injective hcp.map_snd, ?_⟩,
        ProbabilityMeasure.toMeasure_injective hcp.map_fst⟩
      rw [hmin_eq]; exact hQ
    · rintro ⟨π, ⟨hSnd, hcost⟩, rfl⟩
      have hcp : IsCoupling (π : Measure (X × X))
          ((π.map Prod.fst : ProbabilityMeasure X) : Measure X) (P : Measure X) :=
        ⟨rfl, congrArg ProbabilityMeasure.toMeasure hSnd⟩
      exact (iInf₂_le (π : Measure (X × X)) hcp).trans hcost
  have hball_comp : IsCompact (wassersteinBall p ε (P : Measure X)) := by
    rw [himg_eq]
    exact hS_comp.image (ProbabilityMeasure.continuous_map continuous_fst)
  have hball_ne : (wassersteinBall p ε (P : Measure X)).Nonempty :=
    ⟨P, self_mem_wassersteinBall hp hε P⟩
  let ℓ_bcf : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨ℓ, hℓ⟩ (2 * M) fun x y ↦ by
      rw [Real.dist_eq]
      calc |ℓ x - ℓ y| ≤ |ℓ x| + |ℓ y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM x) (hM y)
        _ = 2 * M := by ring
  have h_eval_cont : Continuous fun Q : ProbabilityMeasure X ↦ ∫ y, ℓ y ∂(Q : Measure X) :=
    (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp continuous_id) ℓ_bcf
  obtain ⟨Q_opt, hQ_mem, hQ_max⟩ := hball_comp.exists_isMaxOn hball_ne h_eval_cont.continuousOn
  refine ⟨hball_comp, Q_opt, hQ_mem, ?_⟩
  have hstrong := (wasserstein_dro_strong_duality hp hε P hℓ hM).1
  have hsup_eq : ∫ y, ℓ y ∂(Q_opt : Measure X) = droPrimalSup p ε (P : Measure X) ℓ := by
    apply le_antisymm
    · exact le_csSup (droPrimal_bddAbove p ε (P : Measure X) hℓ.measurable hM) ⟨Q_opt, hQ_mem, rfl⟩
    · refine csSup_le ⟨_, Q_opt, hQ_mem, rfl⟩ ?_
      rintro v ⟨Q, hQ, rfl⟩
      exact hQ_max hQ
  rw [hsup_eq, hstrong]

/-- **`W₁` Kantorovich–Lipschitz regularization identity (23.23).** Specializes
[gaokleywegt2023] Corollary 2 to `1`-Wasserstein DRO with `L`-Lipschitz loss `ℓ`:
`droDualObj 1 ℓ P ε L = ∫ ℓ dP + L * ε` and `droPrimalSup 1 ε P ℓ ≤ ∫ ℓ dP + L * ε`. -/
@[main_result, cite gaokleywegt2023 "Corollary 2" (relation := generalizes)]
theorem wasserstein_one_dro_lipschitz_bound {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (P : ProbabilityMeasure X) {ℓ : X → ℝ} (hℓ_meas : Measurable ℓ)
    {M : ℝ} (hM : ∀ x, |ℓ x| ≤ M) (hLip : ∀ x y, ℓ y - ℓ x ≤ L * dist x y) :
    droDualObj 1 ℓ (P : Measure X) ε L = ∫ x, ℓ x ∂(P : Measure X) + L * ε ∧
      droPrimalSup 1 ε (P : Measure X) ℓ ≤ ∫ x, ℓ x ∂(P : Measure X) + L * ε := by
  have : Nonempty X := Measure.nonempty_of_neZero (P : Measure X)
  have hφ_eq (x : X) : droDualIntegrand 1 ℓ L x = ℓ x := by
    apply le_antisymm
    · refine ciSup_le fun y ↦ ?_
      rw [Real.rpow_one]
      linarith [hLip x y]
    · exact (droDualIntegrand_bounds zero_lt_one hM hL x).2.2
  have hobj_eq : droDualObj 1 ℓ (P : Measure X) ε L = ∫ x, ℓ x ∂(P : Measure X) + L * ε := by
    simp only [droDualObj, Real.rpow_one, integral_congr_ae (Eventually.of_forall hφ_eq)]; ring
  have hweak := (wasserstein_dro_weak_duality zero_lt_one hε P hℓ_meas hM).2
  have hdual_le : droDualInf 1 ℓ (P : Measure X) ε ≤ droDualObj 1 ℓ (P : Measure X) ε L := by
    refine ciInf_le (f := fun t : Ici (0 : ℝ) ↦ droDualObj 1 ℓ (P : Measure X) ε t.1)
      ⟨∫ x, ℓ x ∂(P : Measure X), ?_⟩ ⟨L, hL⟩
    rintro _ ⟨⟨lam, hl⟩, rfl⟩
    exact (wasserstein_dro_weak_duality zero_lt_one hε P hℓ_meas hM).1 P
      (self_mem_wassersteinBall zero_lt_one hε P) hl
  exact ⟨hobj_eq, hweak.trans (hdual_le.trans_eq hobj_eq)⟩
end CompactAndW1
end
end OptimizationDynamics.Transport

