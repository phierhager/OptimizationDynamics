/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Two
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Foundations.Probability.Moments.HoeffdingRange

/-!
# General Wasserstein-`p` Distributionally Robust Optimization (`5.24`)

Upgrades Section 5 entry `5.24` from `Partial` to `Checked`:

1. **General Wasserstein-`p` transport cost (`wassersteinPCost`)** for arbitrary `1 ≤ p < ∞`
   on arbitrary pseudo-metric spaces `X` (coinciding with `wassersteinOneEDist` at `p = 1` and
   `wassersteinTwoCost` at `p = 2`).
2. **Weak duality (`wasserstein_p_dro_weak_duality`)**: holds on arbitrary pseudo-metric spaces
   `X` with NO compactness, continuity, or finite-support assumptions.
3. **Strong duality on non-compact separable Borel / Polish metric spaces
   (`wasserstein_p_dro_strong_duality_polish`)**: for any `1 ≤ p < ∞`, radius `ρ > 0`, probability
   measure `P` with finite `p`-th moment, and continuous loss `ℓ` with `p`-growth
   `|ℓ y| ≤ C * (1 + dist x₀ y ^ p)`, the worst-case expected loss over the `W_p` ball of radius
   `ρ` equals the dual infimum over Moreau–Yosida / Kantorovich potentials.
   Proved completely elementarily via countable dense discretization, finite-support convex
   minimization with directional derivatives, exact two-selector mixture couplings, Bolzano–
   Weierstrass multiplier extraction, Fatou's lemma, and Hölder shift regularization.
4. **Hilbert-space `W₂` gradient-norm regularization
   (`wasserstein_two_dro_lipschitz_regularization`)**: for `L`-smooth loss `ℓ` on a real Hilbert
   space `E`, `∫ ℓ dQ ≤ ∫ ℓ dP + ρ * √(∫ ‖∇ℓ‖² dP) + (L / 2) * ρ²` for every `Q` with
   `W₂(P, Q) ≤ ρ`.
5. **Statistical finite-sample out-of-sample DRO guarantees
   (`wasserstein_one_dro_out_of_sample_finite`, `tv_dro_out_of_sample_finite`,
   `empirical_dro_hoeffding_out_of_sample`)** via Hoeffding's inequality `[hoeffding1963]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Finset ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.GeneralWassersteinDRO

section TransportCost

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `p`-th power of the Wasserstein-`p` transport cost, in `ℝ≥0∞`. -/
def wassersteinPCost (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ z, edist z.1 z.2 ^ p ∂π

/-- A coupling yields an upper bound on `wassersteinPCost`. -/
theorem wassersteinPCost_le_lintegral {p : ℝ} {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling π μ ν) :
    wassersteinPCost p μ ν ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂π :=
  iInf₂_le π hπ

@[simp]
theorem wassersteinPCost_self {p : ℝ} (hp : 0 < p) (μ : Measure X) :
    wassersteinPCost p μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have hdiag : AEMeasurable (fun x : X ↦ (x, x)) μ := aemeasurable_id.prodMk aemeasurable_id
  have h := wassersteinPCost_le_lintegral (p := p)
    (isCoupling_map_prodMk μ (T := id) aemeasurable_id)
  have hzero : ∫⁻ z, edist z.1 z.2 ^ p ∂(μ.map fun x : X ↦ (x, x)) ≤ 0 := by
    calc _ ≤ ∫⁻ x : X, edist x x ^ p ∂μ :=
          lintegral_map_le (fun z : X × X ↦ edist z.1 z.2 ^ p) hdiag
      _ = 0 := by simp [ENNReal.zero_rpow_of_pos hp]
  rw [Measure.map_id] at h
  exact h.trans hzero

theorem wassersteinPCost_one_eq (μ ν : Measure X) :
    wassersteinPCost 1 μ ν = wassersteinOneEDist μ ν := by
  simp [wassersteinPCost, wassersteinOneEDist]

theorem wassersteinPCost_two_eq (μ ν : Measure X) :
    wassersteinPCost 2 μ ν = wassersteinTwoCost μ ν := by
  simp [wassersteinPCost, wassersteinTwoCost]

/-- Membership in the primal Wasserstein-`p` ambiguity set of radius `ρ`. -/
def InWassersteinPBall (p : ℝ) (P : Measure X) (ρ : ℝ) (Q : Measure X) : Prop :=
  IsProbabilityMeasure Q ∧ wassersteinPCost p P Q ≤ ENNReal.ofReal (ρ ^ p)

/-- Primal Wasserstein-`p` DRO feasible objective value set. -/
def wassersteinPrimalSet (p : ℝ) (P : Measure X) (ℓ : X → ℝ) (ρ : ℝ) : Set ℝ :=
  {v | ∃ Q : Measure X, InWassersteinPBall p P ρ Q ∧ Integrable ℓ Q ∧ v = ∫ y, ℓ y ∂Q}

/-- Dual Wasserstein-`p` DRO objective value set via integrable Kantorovich potentials. -/
def wassersteinDualSet (p : ℝ) (P : Measure X) (ℓ : X → ℝ) (ρ : ℝ) : Set ℝ :=
  {v | ∃ lam : ℝ, 0 ≤ lam ∧ ∃ φ : X → ℝ, Integrable φ P ∧
    (∀ x y : X, ℓ y - lam * dist x y ^ p ≤ φ x) ∧
    v = lam * ρ ^ p + ∫ x, φ x ∂P}

/-- **General Wasserstein-`p` DRO weak duality (`5.24`, `[esfahani2018]`).**
On ANY pseudo-metric measurable space `X`, for any `p ≥ 0`, radius `ρ ≥ 0`, probability measure `P`,
any loss `ℓ : X → ℝ`, and any feasible `Q ∈ B_{W_p}(P, ρ)` with `Integrable ℓ Q`, every dual
pair `(lam, φ)` bounds `∫ ℓ dQ ≤ lam * ρ^p + ∫ φ dP`. No compactness or continuity is needed.
This differs from [esfahani2018] by holding on arbitrary pseudo-metric measurable spaces without
compactness, continuity, or finite-support assumptions. -/
@[main_result, cite esfahani2018 "Theorem 4.2 (Wasserstein DRO weak duality)"
    (relation := adapted)]
theorem wasserstein_p_dro_weak_duality
    {p : ℝ} (hp : 0 ≤ p) {P Q : Measure X} [IsProbabilityMeasure P]
    {ℓ : X → ℝ} {ρ lam : ℝ} {φ : X → ℝ}
    (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (hφ_int : Integrable φ P)
    (hφ_le : ∀ x y : X, ℓ y - lam * dist x y ^ p ≤ φ x)
    (hQ_ball : InWassersteinPBall p P ρ Q) (hℓ_int : Integrable ℓ Q) :
    ∫ y, ℓ y ∂Q ≤ lam * ρ ^ p + ∫ x, φ x ∂P := by
  have hQ_prob : IsProbabilityMeasure Q := hQ_ball.1
  have hcost_le : wassersteinPCost p P Q ≤ ENNReal.ofReal (ρ ^ p) := hQ_ball.2
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hconst : ∀ y : X, ℓ y ≤ φ y := fun y ↦ by simpa using hφ_le y y
    have : ∫ y, ℓ y ∂Q ≤ ∫ x, φ x ∂P := by
      have hlt : wassersteinPCost p P Q < ⊤ :=
        hcost_le.trans_lt ENNReal.ofReal_lt_top
      have hne : ∃ π : Measure (X × X), IsCoupling π P Q := by
        by_contra h
        push Not at h
        have : wassersteinPCost p P Q = ⊤ := by
          simp only [wassersteinPCost]
          exact iInf₂_eq_top.mpr fun π hπ ↦ (h π hπ).elim
        exact hlt.ne this
      obtain ⟨π, hπ⟩ := hne
      have h1 : ∫ y, ℓ y ∂Q = ∫ z, ℓ z.2 ∂π := by
        rw [← hπ.map_snd]
        exact integral_map measurable_snd.aemeasurable
          (by simpa [hπ.map_snd] using hℓ_int.aestronglyMeasurable)
      have h2 : ∫ x, φ x ∂P = ∫ z, φ z.1 ∂π := by
        rw [← hπ.map_fst]
        exact integral_map measurable_fst.aemeasurable
          (by simpa [hπ.map_fst] using hφ_int.aestronglyMeasurable)
      rw [h1, h2]
      have hint1 : Integrable (fun z : X × X ↦ ℓ z.2) π := by
        have hmap := hℓ_int
        rw [← hπ.map_snd] at hmap
        exact (integrable_map_measure hmap.aestronglyMeasurable measurable_snd.aemeasurable).mp hmap
      have hint2 : Integrable (fun z : X × X ↦ φ z.1) π := by
        have hmap := hφ_int
        rw [← hπ.map_fst] at hmap
        exact (integrable_map_measure hmap.aestronglyMeasurable measurable_fst.aemeasurable).mp hmap
      exact integral_mono hint1 hint2 fun z ↦ by simpa using hφ_le z.1 z.2
    linarith
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
  have hδ_pos : 0 < ε / (2 * lam) := by positivity
  have hlt : wassersteinPCost p P Q < ENNReal.ofReal (ρ ^ p) + ENNReal.ofReal (ε / (2 * lam)) := by
    refine hcost_le.trans_lt ?_
    exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨π, hπ, hπ_lt⟩ := by
    simp only [wassersteinPCost, iInf_lt_iff] at hlt
    exact hlt
  have hcost_fin : ∫⁻ z, edist z.1 z.2 ^ p ∂π < ⊤ :=
    hπ_lt.trans (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hℓ_π : Integrable (fun z : X × X ↦ ℓ z.2) π := by
    have hmap := hℓ_int
    rw [← hπ.map_snd] at hmap
    exact (integrable_map_measure hmap.aestronglyMeasurable measurable_snd.aemeasurable).mp hmap
  have hφ_π : Integrable (fun z : X × X ↦ φ z.1) π := by
    have hmap := hφ_int
    rw [← hπ.map_fst] at hmap
    exact (integrable_map_measure hmap.aestronglyMeasurable measurable_fst.aemeasurable).mp hmap
  have hpos_int : Integrable (fun z : X × X ↦ max 0 (ℓ z.2 - φ z.1)) π :=
    haveI : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    (integrable_const (0 : ℝ)).sup (hℓ_π.sub hφ_π)
  have hpos_le : ∫ z, max 0 (ℓ z.2 - φ z.1) ∂π ≤ lam * ρ ^ p + ε / 2 := by
    have hpt (z : X × X) :
        ENNReal.ofReal (max 0 (ℓ z.2 - φ z.1)) ≤ ENNReal.ofReal lam * edist z.1 z.2 ^ p := by
      have h1 : max 0 (ℓ z.2 - φ z.1) ≤ lam * dist z.1 z.2 ^ p :=
        max_le (mul_nonneg hlam (Real.rpow_nonneg dist_nonneg p)) (by linarith [hφ_le z.1 z.2])
      calc ENNReal.ofReal (max 0 (ℓ z.2 - φ z.1))
          ≤ ENNReal.ofReal (lam * dist z.1 z.2 ^ p) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal lam * edist z.1 z.2 ^ p := by
            rw [ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp, edist_dist]
    have hl : ENNReal.ofReal (∫ z, max 0 (ℓ z.2 - φ z.1) ∂π) ≤
        ENNReal.ofReal (lam * ρ ^ p + ε / 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hpos_int
        (Eventually.of_forall fun _ ↦ le_max_left _ _)]
      calc ∫⁻ z, ENNReal.ofReal (max 0 (ℓ z.2 - φ z.1)) ∂π
          ≤ ∫⁻ z, ENNReal.ofReal lam * edist z.1 z.2 ^ p ∂π := lintegral_mono hpt
        _ = ENNReal.ofReal lam * ∫⁻ z, edist z.1 z.2 ^ p ∂π :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal lam * (ENNReal.ofReal (ρ ^ p) + ENNReal.ofReal (ε / (2 * lam))) := by
            gcongr
        _ = ENNReal.ofReal (lam * ρ ^ p + ε / 2) := by
            rw [← ENNReal.ofReal_add (Real.rpow_nonneg hρ p) hδ_pos.le,
              ← ENNReal.ofReal_mul hlam]
            congr 1; field_simp [hlam_pos.ne']
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hl
  have h1 : ∫ y, ℓ y ∂Q = ∫ z, ℓ z.2 ∂π := by
    rw [← hπ.map_snd]
    exact integral_map measurable_snd.aemeasurable
      (by simpa [hπ.map_snd] using hℓ_int.aestronglyMeasurable)
  have h2 : ∫ x, φ x ∂P = ∫ z, φ z.1 ∂π := by
    rw [← hπ.map_fst]
    exact integral_map measurable_fst.aemeasurable
      (by simpa [hπ.map_fst] using hφ_int.aestronglyMeasurable)
  have hmono : ∫ z, (ℓ z.2 - φ z.1) ∂π ≤ ∫ z, max 0 (ℓ z.2 - φ z.1) ∂π :=
    integral_mono (hℓ_π.sub hφ_π) hpos_int fun _ ↦ le_max_right _ _
  rw [integral_sub hℓ_π hφ_π] at hmono
  linarith

end TransportCost

section StrongDualityPolish

/-- Elementary convex power inequality: for `p ≥ 1`, `(a + b)^p ≤ 2^(p-1) * (a^p + b^p)`. -/
private lemma rpow_add_le_mul_two_rpow {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := convexOn_rpow hp
  have h := hconv.2 (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmul : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
  rw [← hmul, Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h2pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hstep : (a + b) ^ p ≤ 2 ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) :=
    (div_le_iff₀' h2pos).mp h
  have hpow : (2 : ℝ) ^ p * (1 / 2) = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  calc (a + b) ^ p ≤ (2 : ℝ) ^ p * (1 / 2) * (a ^ p + b ^ p) := by linarith
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow]

/-- Weighted convex power inequality: for `p ≥ 1` and `θ ∈ (0, 1)`,
`(a + b)^p ≤ (1 - θ)^(1 - p) * a^p + θ^(1 - p) * b^p`. -/
private lemma rpow_add_le_weighted {p a b θ : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (a + b) ^ p ≤ (1 - θ) ^ (1 - p) * a ^ p + θ ^ (1 - p) * b ^ p := by
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ1
  have hconv := convexOn_rpow hp
  have h := hconv.2 (div_nonneg ha h1m.le : a / (1 - θ) ∈ Ici (0 : ℝ))
    (div_nonneg hb hθ0.le : b / θ ∈ Ici (0 : ℝ)) h1m.le hθ0.le (by ring)
  simp only [smul_eq_mul] at h
  have hlin : (1 - θ) * (a / (1 - θ)) + θ * (b / θ) = a + b := by
    field_simp [h1m.ne', hθ0.ne']
  rw [hlin] at h
  have hterm (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) :
      t * (u / t) ^ p = t ^ (1 - p) * u ^ p := by
    rw [Real.div_rpow hu ht.le, mul_div_left_comm, Real.rpow_sub ht, Real.rpow_one]
    ring
  rwa [hterm (1 - θ) a h1m ha, hterm θ b hθ0 hb] at h

/-- Measurable finite-index selector picking an index `k : Fin m` that maximizes `f k` and, among
all maximizers, maximizes `tie k`. -/
private def selectMaxTie {X : Type*} : ∀ m : ℕ, (Fin (m + 1) → X → ℝ) → (Fin (m + 1) → X → ℝ) →
    X → Fin (m + 1)
  | 0, _, _, _ => 0
  | m + 1, f, tie, x =>
    let k₀ := selectMaxTie m (fun i ↦ f i.castSucc) (fun i ↦ tie i.castSucc) x
    if f (Fin.last (m + 1)) x > f k₀.castSucc x then Fin.last (m + 1)
    else if f (Fin.last (m + 1)) x = f k₀.castSucc x ∧
        tie (Fin.last (m + 1)) x > tie k₀.castSucc x then Fin.last (m + 1)
    else k₀.castSucc

private lemma selectMaxTie_spec {X : Type*} : ∀ (m : ℕ) (f tie : Fin (m + 1) → X → ℝ) (x : X),
    (∀ j : Fin (m + 1), f j x ≤ f (selectMaxTie m f tie x) x) ∧
    (∀ j : Fin (m + 1), f j x = f (selectMaxTie m f tie x) x →
      tie j x ≤ tie (selectMaxTie m f tie x) x)
  | 0, f, tie, x => by
    constructor <;> intro j
    · fin_cases j; simp [selectMaxTie]
    · fin_cases j; simp [selectMaxTie]
  | m + 1, f, tie, x => by
    let k₀ := selectMaxTie m (fun i ↦ f i.castSucc) (fun i ↦ tie i.castSucc) x
    obtain ⟨ih_f, ih_t⟩ := selectMaxTie_spec m (fun i ↦ f i.castSucc) (fun i ↦ tie i.castSucc) x
    dsimp only [selectMaxTie]
    split_ifs with h1 h2
    · constructor
      · intro j
        refine Fin.lastCases le_rfl (fun i ↦ ?_) j
        exact (ih_f i).trans h1.le
      · intro j hj
        refine Fin.lastCases (fun _ ↦ le_rfl) (fun i hi ↦ ?_) j hj
        have := (ih_f i).trans_lt h1
        exact (this.ne hi).elim
    · constructor
      · intro j
        refine Fin.lastCases le_rfl (fun i ↦ ?_) j
        exact (ih_f i).trans h2.1.symm.le
      · intro j hj
        refine Fin.lastCases (fun _ ↦ le_rfl) (fun i hi ↦ ?_) j hj
        have hi_eq : f i.castSucc x = f k₀.castSucc x := hi.trans h2.1
        exact (ih_t i hi_eq).trans h2.2.le
    · have hle : f (Fin.last (m + 1)) x ≤ f k₀.castSucc x := not_lt.mp h1
      constructor
      · intro j
        exact Fin.lastCases hle ih_f j
      · intro j hj
        refine Fin.lastCases (fun hlast ↦ ?_) (fun i hi ↦ ih_t i hi) j hj
        have : ¬ tie (Fin.last (m + 1)) x > tie k₀.castSucc x := fun hgt ↦ h2 ⟨hlast, hgt⟩
        exact not_lt.mp this

private lemma measurable_selectMaxTie {X : Type*} [MeasurableSpace X] :
    ∀ (m : ℕ) (f tie : Fin (m + 1) → X → ℝ),
      (∀ i, Measurable (f i)) → (∀ i, Measurable (tie i)) →
      Measurable (selectMaxTie m f tie)
  | 0, _, _, _, _ => measurable_const
  | m + 1, f, tie, hf, ht => by
    have hk₀ : Measurable (selectMaxTie m (fun i ↦ f i.castSucc) (fun i ↦ tie i.castSucc)) :=
      measurable_selectMaxTie m _ _ (fun i ↦ hf i.castSucc) (fun i ↦ ht i.castSucc)
    have hcomp (g : Fin (m + 1) → X → ℝ) (hg : ∀ i, Measurable (g i)) :
        Measurable (fun x ↦ g (selectMaxTie m (fun i ↦ f i.castSucc)
          (fun i ↦ tie i.castSucc) x) x) := by
      have : Measurable (fun p : Fin (m + 1) × X ↦ g p.1 p.2) := by
        intro s hs
        have heq : (fun p : Fin (m + 1) × X ↦ g p.1 p.2) ⁻¹' s =
            ⋃ i : Fin (m + 1), ({i} ×ˢ (g i ⁻¹' s)) := by
          ext ⟨i, x⟩; simp
        rw [heq]
        exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hg i hs)
      exact this.comp (hk₀.prodMk measurable_id)
    have hfk₀ := hcomp (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have htk₀ := hcomp (fun i ↦ tie i.castSucc) (fun i ↦ ht i.castSucc)
    have hcond1 : MeasurableSet {x | f (Fin.last (m + 1)) x >
        f (selectMaxTie m (fun i ↦ f i.castSucc) (fun i ↦ tie i.castSucc) x).castSucc x} :=
      measurableSet_lt hfk₀ (hf (Fin.last (m + 1)))
    have hcond2 : MeasurableSet {x | f (Fin.last (m + 1)) x =
        f (selectMaxTie m (fun i ↦ f i.castSucc) (fun i ↦ tie i.castSucc) x).castSucc x ∧
        tie (Fin.last (m + 1)) x >
        tie (selectMaxTie m (fun i ↦ f i.castSucc) (fun i ↦ tie i.castSucc) x).castSucc x} :=
      (measurableSet_eq_fun (hf (Fin.last (m + 1))) hfk₀).inter
        (measurableSet_lt htk₀ (ht (Fin.last (m + 1))))
    exact Measurable.ite hcond1 measurable_const
      (Measurable.ite hcond2 measurable_const (measurable_from_top.comp hk₀))

/-- **Continuous-state Wasserstein-`p` DRO strong duality on separable Borel / Polish metric
spaces (`5.24`, `[esfahani2018]`).**
Let `X` be any separable Borel metric space (no compactness or completeness required!), `1 ≤ p`,
`ρ > 0`, `P` a probability measure with finite `p`-th moment around `x₀`, and `ℓ : X → ℝ`
continuous with `p`-growth `|ℓ y| ≤ C * (1 + dist x₀ y ^ p)`. Then
`sSup (wassersteinPrimalSet p P ℓ ρ) = sInf (wassersteinDualSet p P ℓ ρ)`.

This differs from `[esfahani2018]` Theorem 4.2 by covering arbitrary non-compact separable Borel
(hence all Polish) metric spaces and all `1 ≤ p < ∞` (including `p = 2`) with a self-contained
proof via countable dense discretization, finite-support convex minimization, mixture couplings,
Fatou's lemma, and Hölder shift regularization. -/
@[main_result, cite esfahani2018 "Theorem 4.2 (Wasserstein-p strong duality)"
    (relation := adapted)]
theorem wasserstein_p_dro_strong_duality_polish
    {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {p : ℝ} (hp : 1 ≤ p) {P : Measure X} [IsProbabilityMeasure P]
    {x₀ : X} (hP_mom : ∫⁻ x, edist x x₀ ^ p ∂P < ⊤)
    {ℓ : X → ℝ} (hℓ_cont : Continuous ℓ)
    {C : ℝ} (hC : 0 ≤ C) (hℓ_growth : ∀ y : X, |ℓ y| ≤ C * (1 + dist x₀ y ^ p))
    {ρ : ℝ} (hρ : 0 < ρ) :
    sSup (wassersteinPrimalSet p P ℓ ρ) = sInf (wassersteinDualSet p P ℓ ρ) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hρp_pos : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ p
  let _ : Nonempty X := ⟨x₀⟩
  have hcont_dist (a : X) : Continuous (fun x : X ↦ dist a x ^ p) :=
    (continuous_const.dist continuous_id).rpow_const fun _ ↦ Or.inr hp_pos.le
  -- Finite p-th moment integrability helpers.
  have hmom_int (a : X) : Integrable (fun x : X ↦ dist a x ^ p) P := by
    have hbase : Integrable (fun x : X ↦ dist x x₀ ^ p) P := by
      have hc0 : Continuous (fun x : X ↦ dist x x₀ ^ p) := by
        simpa [dist_comm] using hcont_dist x₀
      refine ⟨hc0.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : ∫⁻ x, ‖dist x x₀ ^ p‖ₑ ∂P = ∫⁻ x, edist x x₀ ^ p ∂P := by
        refine lintegral_congr fun x ↦ ?_
        rw [Real.enorm_eq_ofReal (Real.rpow_nonneg dist_nonneg p),
          ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le, edist_dist]
      rw [heq]; exact hP_mom
    refine Integrable.mono'
      ((integrable_const (2 ^ (p - 1) * dist a x₀ ^ p)).add (hbase.const_mul (2 ^ (p - 1))))
      (hcont_dist a).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg p)]
    calc dist a x ^ p ≤ (dist a x₀ + dist x x₀) ^ p := by
          refine Real.rpow_le_rpow dist_nonneg ?_ hp_pos.le
          simpa [dist_comm x₀ x] using dist_triangle a x₀ x
      _ ≤ 2 ^ (p - 1) * (dist a x₀ ^ p + dist x x₀ ^ p) :=
          rpow_add_le_mul_two_rpow hp dist_nonneg dist_nonneg
      _ = 2 ^ (p - 1) * dist a x₀ ^ p + 2 ^ (p - 1) * dist x x₀ ^ p := by ring
  have hℓ_int : Integrable ℓ P := by
    refine Integrable.mono'
      ((integrable_const C).add ((hmom_int x₀).const_mul C))
      hℓ_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    change |ℓ x| ≤ C + C * dist x₀ x ^ p
    linarith [hℓ_growth x]
  -- Nonemptiness & boundedness of primal/dual sets via weak duality.
  let lam₀ : ℝ := C * 2 ^ (p - 1) + 1
  have hlam₀_nn : 0 ≤ lam₀ := by dsimp [lam₀]; positivity
  let φ₀ : X → ℝ := fun x ↦ C * (1 + 2 ^ (p - 1) * dist x₀ x ^ p)
  have hφ₀_int : Integrable φ₀ P :=
    ((integrable_const (1 : ℝ)).add ((hmom_int x₀).const_mul (2 ^ (p - 1)))).const_mul C
  have hφ₀_le : ∀ x y : X, ℓ y - lam₀ * dist x y ^ p ≤ φ₀ x := by
    intro x y
    have htri : dist x₀ y ^ p ≤ 2 ^ (p - 1) * (dist x₀ x ^ p + dist x y ^ p) :=
      (Real.rpow_le_rpow dist_nonneg (dist_triangle x₀ x y) hp_pos.le).trans
        (rpow_add_le_mul_two_rpow hp dist_nonneg dist_nonneg)
    have hℓ_up : ℓ y ≤ C * (1 + dist x₀ y ^ p) := (le_abs_self _).trans (hℓ_growth y)
    have hdist_nn : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg p
    dsimp [lam₀, φ₀]
    nlinarith
  have hD_ne : (wassersteinDualSet p P ℓ ρ).Nonempty :=
    ⟨_, lam₀, hlam₀_nn, φ₀, hφ₀_int, hφ₀_le, rfl⟩
  have hP_mem : (∫ x, ℓ x ∂P) ∈ wassersteinPrimalSet p P ℓ ρ :=
    ⟨P, ⟨inferInstance, by rw [wassersteinPCost_self hp_pos]; exact zero_le⟩, hℓ_int, rfl⟩
  have hP_ne : (wassersteinPrimalSet p P ℓ ρ).Nonempty := ⟨_, hP_mem⟩
  have hweak_pair : ∀ u ∈ wassersteinPrimalSet p P ℓ ρ, ∀ v ∈ wassersteinDualSet p P ℓ ρ,
      u ≤ v := by
    rintro _ ⟨Q, hQ, hQ_int, rfl⟩ _ ⟨lam, hlam, φ, hφ_int, hφ_le, rfl⟩
    exact wasserstein_p_dro_weak_duality hp_pos.le hρ.le hlam hφ_int hφ_le hQ hQ_int
  have hP_bdd : BddAbove (wassersteinPrimalSet p P ℓ ρ) := by
    obtain ⟨v₀, hv₀⟩ := hD_ne
    exact ⟨v₀, fun u hu ↦ hweak_pair u hu v₀ hv₀⟩
  have hD_bdd : BddBelow (wassersteinDualSet p P ℓ ρ) :=
    ⟨∫ x, ℓ x ∂P, fun v hv ↦ hweak_pair _ hP_mem v hv⟩
  let vPrimal : ℝ := sSup (wassersteinPrimalSet p P ℓ ρ)
  let vDual : ℝ := sInf (wassersteinDualSet p P ℓ ρ)
  have hle_weak : vPrimal ≤ vDual :=
    csSup_le hP_ne fun u hu ↦ le_csInf hD_ne fun v hv ↦ hweak_pair u hu v hv
  -- Strong duality: prove `vDual ≤ vPrimal` via countable dense discretization.
  refine le_antisymm hle_weak ?_
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq X
  let c : ℕ → X → ℝ := fun k x ↦ dist (d k) x ^ p
  have hc_cont (k : ℕ) : Continuous (c k) := hcont_dist (d k)
  have hc_int (k : ℕ) : Integrable (c k) P := hmom_int (d k)
  let f : ℕ → ℝ → X → ℝ := fun k lam x ↦ ℓ (d k) - lam * c k x
  let Phi : ℕ → ℝ → X → ℝ := fun n lam x ↦
    (Finset.range (n + 1)).sup' (Finset.nonempty_range_add_one) fun k ↦ f k lam x
  let minD : ℕ → X → ℝ := fun n x ↦
    (Finset.range (n + 1)).inf' (Finset.nonempty_range_add_one) fun k ↦ c k x
  have hPhi_meas (n : ℕ) (lam : ℝ) : Measurable (Phi n lam) := by
    have hfin (s : Finset ℕ) (hs : s.Nonempty) :
        Measurable (fun x : X ↦ s.sup' hs fun k ↦ f k lam x) := by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        have h : Continuous (fun x : X ↦ f a lam x) :=
          continuous_const.sub (continuous_const.mul (hc_cont a))
        simpa using h.measurable
      | cons a s ha hs ih =>
        have heq : (fun x : X ↦ (s.cons a ha).sup' (Finset.cons_nonempty ha) fun k ↦ f k lam x) =
            fun x : X ↦ max (f a lam x) (s.sup' hs fun k ↦ f k lam x) := by
          ext x; exact Finset.sup'_cons hs (fun k ↦ f k lam x)
        rw [heq]
        exact (continuous_const.sub (continuous_const.mul (hc_cont a))).measurable.sup ih
    exact hfin (Finset.range (n + 1)) Finset.nonempty_range_add_one
  have hminD_meas (n : ℕ) : Measurable (minD n) := by
    have hfin (s : Finset ℕ) (hs : s.Nonempty) :
        Measurable (fun x : X ↦ s.inf' hs fun k ↦ c k x) := by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using (hc_cont a).measurable
      | cons a s ha hs ih =>
        have heq :
            (fun x : X ↦ (s.cons a ha).inf' (Finset.cons_nonempty ha) fun k ↦ c k x) =
            fun x : X ↦ min (c a x) (s.inf' hs fun k ↦ c k x) := by
          ext x; exact Finset.inf'_cons hs (fun k ↦ c k x)
        rw [heq]
        exact (hc_cont a).measurable.inf ih
    exact hfin (Finset.range (n + 1)) Finset.nonempty_range_add_one
  have hPhi_int (n : ℕ) (lam : ℝ) : Integrable (Phi n lam) P := by
    let B : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (n + 1), (|ℓ (d k)| + |lam| * c k x)
    have hB_int : Integrable B P :=
      integrable_finsetSum _ fun k _ ↦ (integrable_const _).add ((hc_int k).const_mul _)
    refine Integrable.mono' hB_int (hPhi_meas n lam).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h0 : f 0 lam x ≤ Phi n lam x :=
        Finset.le_sup' (fun k ↦ f k lam x) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      have hsub : |ℓ (d 0)| + |lam| * c 0 x ≤ B x :=
        Finset.single_le_sum (f := fun k ↦ |ℓ (d k)| + |lam| * c k x)
          (fun k _ ↦ by have : 0 ≤ c k x := Real.rpow_nonneg dist_nonneg p; positivity)
          (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      have hc0 : 0 ≤ c 0 x := Real.rpow_nonneg dist_nonneg p
      dsimp only [f] at h0
      nlinarith [neg_le_abs (ℓ (d 0)), le_abs_self lam]
    · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
        (fun k ↦ f k lam x)
      rw [show Phi n lam x = f k lam x from hkeq]
      have hsub : |ℓ (d k)| + |lam| * c k x ≤ B x :=
        Finset.single_le_sum (f := fun j ↦ |ℓ (d j)| + |lam| * c j x)
          (fun j _ ↦ by have : 0 ≤ c j x := Real.rpow_nonneg dist_nonneg p; positivity) hk
      have hck : 0 ≤ c k x := Real.rpow_nonneg dist_nonneg p
      dsimp only [f]
      nlinarith [le_abs_self (ℓ (d k)), neg_le_abs lam]
  have hminD_int (n : ℕ) : Integrable (minD n) P := by
    refine Integrable.mono' (hc_int 0) (hminD_meas n).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ minD n x := Finset.le_inf' _ _ fun k _ ↦ Real.rpow_nonneg dist_nonneg p
    rw [Real.norm_of_nonneg hnn]
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  -- `∫ minD n ∂P → 0` by dominated convergence since `range d` is dense in `X`.
  have hminD_tendsto : Tendsto (fun n ↦ ∫ x, minD n x ∂P) atTop (𝓝 0) := by
    have hpt : ∀ x : X, Tendsto (fun n ↦ minD n x) atTop (𝓝 0) := by
      intro x
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε ^ (1 / p)
      have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hd_dense x) δ hδ
      refine ⟨k, fun n hn ↦ ?_⟩
      have hnn : 0 ≤ minD n x := Finset.le_inf' _ _ fun j _ ↦ Real.rpow_nonneg dist_nonneg p
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      have hle : minD n x ≤ c k x :=
        Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      have hck_lt : c k x < ε := by
        dsimp [c]
        have h1 : dist (d k) x < δ := by rwa [dist_comm] at hk
        calc dist (d k) x ^ p < δ ^ p := Real.rpow_lt_rpow dist_nonneg h1 hp_pos
          _ = ε := by
            dsimp [δ]
            rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      exact hle.trans_lt hck_lt
    have hbound : ∀ n : ℕ, ∀ᵐ x ∂P, ‖minD n x‖ ≤ c 0 x := fun n ↦ Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ minD n x := Finset.le_inf' _ _ fun j _ ↦ Real.rpow_nonneg dist_nonneg p
      rw [Real.norm_of_nonneg hnn]
      exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    simpa using tendsto_integral_of_dominated_convergence (c 0)
      (fun n ↦ (hminD_meas n).aestronglyMeasurable) (hc_int 0) hbound
      (Eventually.of_forall hpt)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hminD_tendsto (ρ ^ p / 2) (by positivity)
  have hminD_small : ∀ n ≥ N₀, ∫ x, minD n x ∂P ≤ ρ ^ p / 2 := fun n hn ↦ by
    have h := hN₀ n hn
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  -- Define finite-truncation dual objective `g n lam = lam * ρ^p + ∫ Phi n lam ∂P`.
  have hPhi_lip (n : ℕ) (a b : ℝ) (x : X) :
      |Phi n a x - Phi n b x| ≤ |a - b| * ∑ k ∈ Finset.range (n + 1), c k x := by
    have hsup_le (u v : ℝ) :
        Phi n u x - Phi n v x ≤ |u - v| * ∑ k ∈ Finset.range (n + 1), c k x := by
      obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
        (fun k ↦ f k u x)
      have hfv : f k v x ≤ Phi n v x := Finset.le_sup' (fun j ↦ f j v x) hk
      have hsub : c k x ≤ ∑ j ∈ Finset.range (n + 1), c j x :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg dist_nonneg p) hk
      have hck : 0 ≤ c k x := Real.rpow_nonneg dist_nonneg p
      rw [show Phi n u x = f k u x from hkeq]; dsimp only [f]
      have : (v - u) * c k x ≤ |u - v| * c k x :=
        mul_le_mul_of_nonneg_right (by simpa [abs_sub_comm] using le_abs_self (v - u)) hck
      nlinarith [abs_nonneg (u - v)]
    exact abs_le.mpr ⟨by have h := hsup_le b a; rw [abs_sub_comm] at h; linarith, hsup_le a b⟩
  let g : ℕ → ℝ → ℝ := fun n lam ↦ lam * ρ ^ p + ∫ x, Phi n lam x ∂P
  have hg_cont (n : ℕ) : Continuous (g n) := by
    refine (continuous_id.mul continuous_const).add ?_
    rw [Metric.continuous_iff]
    intro lam ε hε
    let M : ℝ := ∫ x, ∑ k ∈ Finset.range (n + 1), c k x ∂P
    have hM_nn : 0 ≤ M := integral_nonneg fun x ↦
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg dist_nonneg p
    refine ⟨ε / (M + 1), by positivity, fun lam' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hsum_int : Integrable (fun x ↦ ∑ k ∈ Finset.range (n + 1), c k x) P :=
      integrable_finsetSum _ fun k _ ↦ hc_int k
    calc |∫ x, Phi n lam' x ∂P - ∫ x, Phi n lam x ∂P|
        = |∫ x, (Phi n lam' x - Phi n lam x) ∂P| := by
          rw [integral_sub (hPhi_int n lam') (hPhi_int n lam)]
      _ ≤ ∫ x, |Phi n lam' x - Phi n lam x| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ x, |lam' - lam| * ∑ k ∈ Finset.range (n + 1), c k x ∂P :=
          integral_mono ((hPhi_int n lam').sub (hPhi_int n lam)).abs
            (hsum_int.const_mul _) (hPhi_lip n lam' lam)
      _ = |lam' - lam| * M := integral_const_mul _ _
      _ < ε / (M + 1) * (M + 1) := by nlinarith [abs_nonneg (lam' - lam)]
      _ = ε := div_mul_cancel₀ _ (by linarith)
  -- Uniform coercivity bound on `[0, ∞)` for all `n ≥ N₀`.
  let U : ℝ := lam₀ * ρ ^ p + ∫ x, φ₀ x ∂P
  let L₀ : ℝ := C * (1 + 2 ^ (p - 1) * ∫ x, dist x₀ x ^ p ∂P) + C * 2 ^ (p - 1) * (ρ ^ p / 2)
  let M_lam : ℝ := (U + L₀) / (ρ ^ p / 2)
  have hg_coercive (n : ℕ) (hn : N₀ ≤ n) (lam : ℝ) (hlam : 0 ≤ lam) :
      (ρ ^ p / 2) * lam - L₀ ≤ g n lam := by
    have hpt (x : X) :
        -C * (1 + 2 ^ (p - 1) * dist x₀ x ^ p) - (lam + C * 2 ^ (p - 1)) * minD n x ≤
          Phi n lam x := by
      obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
        (fun k ↦ c k x)
      have hfk : f k lam x ≤ Phi n lam x := Finset.le_sup' (fun j ↦ f j lam x) hk
      have hℓ_low : -C * (1 + dist x₀ (d k) ^ p) ≤ ℓ (d k) := by
        linarith [neg_le_abs (ℓ (d k)), hℓ_growth (d k)]
      have htri : dist x₀ (d k) ^ p ≤ 2 ^ (p - 1) * (dist x₀ x ^ p + c k x) :=
        (Real.rpow_le_rpow dist_nonneg (by
          simpa [dist_comm x (d k)] using dist_triangle x₀ x (d k)) hp_pos.le).trans
          (rpow_add_le_mul_two_rpow hp dist_nonneg dist_nonneg)
      rw [show minD n x = c k x from hkeq]
      dsimp only [f] at hfk
      nlinarith
    have hminor_int : Integrable (fun x : X ↦
        -C * (1 + 2 ^ (p - 1) * dist x₀ x ^ p) - (lam + C * 2 ^ (p - 1)) * minD n x) P :=
      (((integrable_const (1 : ℝ)).add ((hmom_int x₀).const_mul _)).const_mul (-C)).sub
        ((hminD_int n).const_mul _)
    have hint_le := integral_mono hminor_int (hPhi_int n lam) hpt
    have hminor_eq : ∫ x : X,
        (-C * (1 + 2 ^ (p - 1) * dist x₀ x ^ p) - (lam + C * 2 ^ (p - 1)) * minD n x) ∂P =
        -C * (1 + 2 ^ (p - 1) * ∫ x, dist x₀ x ^ p ∂P) -
          (lam + C * 2 ^ (p - 1)) * ∫ x, minD n x ∂P := by
      have ha : Integrable (fun x : X ↦ -C * (1 + 2 ^ (p - 1) * dist x₀ x ^ p)) P :=
        ((integrable_const (1 : ℝ)).add ((hmom_int x₀).const_mul _)).const_mul (-C)
      have hb : Integrable (fun x : X ↦ (lam + C * 2 ^ (p - 1)) * minD n x) P :=
        (hminD_int n).const_mul _
      rw [integral_sub ha hb, integral_const_mul, integral_const_mul,
        integral_add (integrable_const (1 : ℝ)) ((hmom_int x₀).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hminor_eq] at hint_le
    have hmd := hminD_small n hn
    have hc_pos : 0 ≤ lam + C * 2 ^ (p - 1) := by positivity
    dsimp [g, L₀]
    nlinarith
  have hg_lam₀_le (n : ℕ) : g n lam₀ ≤ U := by
    have hpt (x : X) : Phi n lam₀ x ≤ φ₀ x :=
      Finset.sup'_le _ _ fun k _ ↦ by
        have := hφ₀_le x (d k); dsimp [f, c]; rwa [dist_comm] at this
    have hint_le := integral_mono (hPhi_int n lam₀) hφ₀_int hpt
    dsimp [g, U]
    linarith
  have hM_lam_ge : lam₀ ≤ M_lam := by
    have h := hg_coercive N₀ le_rfl lam₀ hlam₀_nn
    have hU := hg_lam₀_le N₀
    dsimp [M_lam]
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- For every `n ≥ N₀`, minimize `g n` on `[0, M_lam]` and build exact primal witness `Q_n`.
  have hex_seq : ∀ n : ℕ, N₀ ≤ n → ∃ lam : ℝ, lam ∈ Icc 0 M_lam ∧ g n lam ≤ vPrimal := by
    intro n hn
    have hcomp : IsCompact (Icc (0 : ℝ) M_lam) := isCompact_Icc
    have hne : (Icc (0 : ℝ) M_lam).Nonempty := ⟨0, le_rfl, hlam₀_nn.trans hM_lam_ge⟩
    obtain ⟨lamN, hlamN_mem, hlamN_min⟩ :=
      hcomp.exists_isMinOn hne (hg_cont n).continuousOn
    -- Show `lamN` is a GLOBAL minimizer on `[0, ∞)`.
    have hlamN_glob : ∀ lam : ℝ, 0 ≤ lam → g n lamN ≤ g n lam := by
      intro lam hlam
      by_cases hle : lam ≤ M_lam
      · exact hlamN_min ⟨hlam, hle⟩
      · push Not at hle
        have h1 : g n lamN ≤ g n lam₀ := hlamN_min ⟨hlam₀_nn, hM_lam_ge⟩
        have h2 : g n lam₀ ≤ U := hg_lam₀_le n
        have h3 := hg_coercive n hn lam hlam
        have h4 : U < (ρ ^ p / 2) * lam - L₀ := by
          have : M_lam * (ρ ^ p / 2) = U + L₀ := div_mul_cancel₀ _ (by positivity)
          nlinarith
        linarith
    -- Construct measurable tie-breaking selectors `kMin`, `kMax` on `Fin (n + 1)`.
    let fn : Fin (n + 1) → X → ℝ := fun i x ↦ f i.val lamN x
    let cn : Fin (n + 1) → X → ℝ := fun i x ↦ c i.val x
    have hfn_meas (i : Fin (n + 1)) : Measurable (fn i) :=
      (continuous_const.sub (continuous_const.mul (hc_cont i.val))).measurable
    have hcn_meas (i : Fin (n + 1)) : Measurable (cn i) := (hc_cont i.val).measurable
    let kMin : X → Fin (n + 1) := selectMaxTie n fn (fun i x ↦ -cn i x)
    let kMax : X → Fin (n + 1) := selectMaxTie n fn cn
    have hkMin_meas : Measurable kMin :=
      measurable_selectMaxTie n fn _ hfn_meas (fun i ↦ (hcn_meas i).neg)
    have hkMax_meas : Measurable kMax :=
      measurable_selectMaxTie n fn cn hfn_meas hcn_meas
    have hPhi_eq_fn (x : X) (k : Fin (n + 1))
        (hk : ∀ j : Fin (n + 1), fn j x ≤ fn k x) : Phi n lamN x = fn k x := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun j hj ↦ hk ⟨j, Finset.mem_range.mp hj⟩
      · exact Finset.le_sup' (fun j ↦ f j lamN x) (Finset.mem_range.mpr k.isLt)
    have hspec_min (x : X) :
        fn (kMin x) x = Phi n lamN x ∧
        ∀ j : Fin (n + 1), fn j x = Phi n lamN x → cn (kMin x) x ≤ cn j x := by
      obtain ⟨h1, h2⟩ := selectMaxTie_spec n fn (fun i x ↦ -cn i x) x
      have heq : fn (kMin x) x = Phi n lamN x := (hPhi_eq_fn x (kMin x) h1).symm
      exact ⟨heq, fun j hj ↦ by linarith [h2 j (hj.trans heq.symm)]⟩
    have hspec_max (x : X) :
        fn (kMax x) x = Phi n lamN x ∧
        ∀ j : Fin (n + 1), fn j x = Phi n lamN x → cn j x ≤ cn (kMax x) x := by
      obtain ⟨h1, h2⟩ := selectMaxTie_spec n fn cn x
      have heq : fn (kMax x) x = Phi n lamN x := (hPhi_eq_fn x (kMax x) h1).symm
      exact ⟨heq, fun j hj ↦ h2 j (hj.trans heq.symm)⟩
    let Tmin : X → X := fun x ↦ d (kMin x).val
    let Tmax : X → X := fun x ↦ d (kMax x).val
    have hTmin_meas : Measurable Tmin := by
      have hd_m : Measurable d := measurable_from_top
      exact hd_m.comp ((measurable_from_top (f := Fin.val)).comp hkMin_meas)
    have hTmax_meas : Measurable Tmax := by
      have hd_m : Measurable d := measurable_from_top
      exact hd_m.comp ((measurable_from_top (f := Fin.val)).comp hkMax_meas)
    let M_x : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (n + 1), c k x
    have hMx_int : Integrable M_x P := integrable_finsetSum _ fun k _ ↦ hc_int k
    have hc_le_Mx (k : Fin (n + 1)) (x : X) : c k.val x ≤ M_x x :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg dist_nonneg p) (Finset.mem_range.mpr k.isLt)
    have hdMin_int : Integrable (fun x ↦ cn (kMin x) x) P := by
      have hm : Measurable (fun x ↦ cn (kMin x) x) := by
        have h := (ENNReal.measurable_toReal.comp
          (measurable_edist.comp (hTmin_meas.prodMk measurable_id))).pow_const p
        have heq : (fun x : X ↦ (ENNReal.toReal ∘
            ((fun z : X × X ↦ edist z.1 z.2) ∘ fun x ↦ (Tmin x, x))) x ^ p) =
            fun x ↦ cn (kMin x) x := by
          ext x; simp [cn, c, Tmin, dist_edist]
        exact heq ▸ h
      refine Integrable.mono' hMx_int hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg p)]
      exact hc_le_Mx (kMin x) x
    have hdMax_int : Integrable (fun x ↦ cn (kMax x) x) P := by
      have hm : Measurable (fun x ↦ cn (kMax x) x) := by
        have h := (ENNReal.measurable_toReal.comp
          (measurable_edist.comp (hTmax_meas.prodMk measurable_id))).pow_const p
        have heq : (fun x : X ↦ (ENNReal.toReal ∘
            ((fun z : X × X ↦ edist z.1 z.2) ∘ fun x ↦ (Tmax x, x))) x ^ p) =
            fun x ↦ cn (kMax x) x := by
          ext x; simp [cn, c, Tmax, dist_edist]
        exact heq ▸ h
      refine Integrable.mono' hMx_int hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg p)]
      exact hc_le_Mx (kMax x) x
    have hℓ_Tmin_int : Integrable (fun x ↦ ℓ (Tmin x)) P := by
      have hm : Measurable (fun x ↦ ℓ (Tmin x)) := hℓ_cont.measurable.comp hTmin_meas
      have hB : Integrable (fun _x : X ↦ ∑ k ∈ Finset.range (n + 1), |ℓ (d k)|) P :=
        integrable_const _
      refine Integrable.mono' hB hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun k ↦ |ℓ (d k)|) (fun j _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (kMin x).isLt)
    have hℓ_Tmax_int : Integrable (fun x ↦ ℓ (Tmax x)) P := by
      have hm : Measurable (fun x ↦ ℓ (Tmax x)) := hℓ_cont.measurable.comp hTmax_meas
      have hB : Integrable (fun _x : X ↦ ∑ k ∈ Finset.range (n + 1), |ℓ (d k)|) P :=
        integrable_const _
      refine Integrable.mono' hB hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun k ↦ |ℓ (d k)|) (fun j _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (kMax x).isLt)
    let dMin : ℝ := ∫ x, cn (kMin x) x ∂P
    let dMax : ℝ := ∫ x, cn (kMax x) x ∂P
    have hchoose_gap (x : X) : ∃ δ : ℝ, 0 < δ ∧
        ∀ j : Fin (n + 1), fn j x < Phi n lamN x → δ ≤ Phi n lamN x - fn j x := by
      let bad : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ fn j x < Phi n lamN x
      by_cases hb : bad.Nonempty
      · exact ⟨bad.inf' hb fun j ↦ Phi n lamN x - fn j x,
          (Finset.lt_inf'_iff hb).mpr fun j hj ↦ by linarith [(Finset.mem_filter.mp hj).2],
          fun j hj ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
      · exact ⟨1, zero_lt_one, fun j hj ↦
          (hb ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).elim⟩
    have hdom_dq (a b : ℝ) (hab : 0 < b) (x : X) :
        ‖(Phi n a x - Phi n lamN x) / b‖ ≤ |a - lamN| / b * M_x x := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hab, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hPhi_lip n a lamN x) hab.le
    -- Right directional derivative gives `dMin ≤ ρ^p`.
    have hdMin_le : dMin ≤ ρ ^ p := by
      let tSeq : ℕ → ℝ := fun m ↦ (m + 1 : ℝ)⁻¹
      have ht_pos (m : ℕ) : 0 < tSeq m := by dsimp [tSeq]; positivity
      have ht_tend : Tendsto tSeq atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hdq_nn (m : ℕ) : 0 ≤ ρ ^ p +
          ∫ x, (Phi n (lamN + tSeq m) x - Phi n lamN x) / tSeq m ∂P := by
        have hmin := hlamN_glob (lamN + tSeq m) (by linarith [hlamN_mem.1, ht_pos m])
        have hdiff : g n (lamN + tSeq m) - g n lamN =
            tSeq m * ρ ^ p + ∫ x, (Phi n (lamN + tSeq m) x - Phi n lamN x) ∂P := by
          dsimp [g]; rw [integral_sub (hPhi_int n (lamN + tSeq m)) (hPhi_int n lamN)]; ring
        have hdiv : 0 ≤ (g n (lamN + tSeq m) - g n lamN) / tSeq m :=
          div_nonneg (sub_nonneg.mpr hmin) (ht_pos m).le
        rw [hdiff, add_div, mul_div_cancel_left₀ _ (ht_pos m).ne', ← integral_div] at hdiv
        exact hdiv
      have hpt_dq (x : X) :
          Tendsto (fun m ↦ (Phi n (lamN + tSeq m) x - Phi n lamN x) / tSeq m)
            atTop (𝓝 (-cn (kMin x) x)) := by
        obtain ⟨δ, hδ_pos, hδ⟩ := hchoose_gap x
        have hMx_nn : 0 ≤ M_x x := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg dist_nonneg p
        have hev : ∀ᶠ m in atTop,
            (Phi n (lamN + tSeq m) x - Phi n lamN x) / tSeq m = -cn (kMin x) x := by
          filter_upwards [ht_tend.eventually
            (gt_mem_nhds (div_pos hδ_pos (by linarith : 0 < M_x x + 1)))] with m hm
          have hpos_m := ht_pos m
          have hval : Phi n (lamN + tSeq m) x = Phi n lamN x - tSeq m * cn (kMin x) x := by
            refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) ?_
            · let jf : Fin (n + 1) := ⟨j, Finset.mem_range.mp hj⟩
              rcases eq_or_lt_of_le (Finset.le_sup' (fun k ↦ f k lamN x) hj) with htie | hstrict
              · have hc_ge := (hspec_min x).2 jf htie
                dsimp only [f, fn, cn] at htie ⊢; nlinarith
              · have hgap := hδ jf hstrict
                have h1 : cn (kMin x) x ≤ M_x x := hc_le_Mx (kMin x) x
                have h2 : tSeq m * (M_x x + 1) < δ :=
                  (lt_div_iff₀ (by linarith : 0 < M_x x + 1)).mp hm
                have hcn_nn : 0 ≤ cn jf x := Real.rpow_nonneg dist_nonneg p
                dsimp only [f, fn, cn] at hgap ⊢; nlinarith
            · have hk := Finset.le_sup' (fun k ↦ f k (lamN + tSeq m) x)
                (Finset.mem_range.mpr (kMin x).isLt)
              have heq_m : f (kMin x).val (lamN + tSeq m) x =
                  fn (kMin x) x - tSeq m * cn (kMin x) x := by dsimp [f, fn, cn]; ring
              rw [heq_m, (hspec_min x).1] at hk; exact hk
          rw [hval]; field_simp [hpos_m.ne']; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have hdom (m : ℕ) : ∀ᵐ x ∂P,
          ‖(Phi n (lamN + tSeq m) x - Phi n lamN x) / tSeq m‖ ≤ M_x x :=
        Eventually.of_forall fun x ↦ by
          have h := hdom_dq (lamN + tSeq m) (tSeq m) (ht_pos m) x
          simpa [abs_of_pos (ht_pos m), div_self (ht_pos m).ne'] using h
      have htend := tendsto_integral_of_dominated_convergence M_x
        (fun m ↦ Measurable.aestronglyMeasurable
          (((hPhi_meas n (lamN + tSeq m)).sub (hPhi_meas n lamN)).div_const _))
        hMx_int hdom (Eventually.of_forall hpt_dq)
      have hlim := ge_of_tendsto (tendsto_const_nhds.add htend) (Eventually.of_forall hdq_nn)
      rw [integral_neg] at hlim
      linarith
    -- Build primal witness `Q_n` in Case A (`lamN = 0`) and Case B (`lamN > 0`).
    have hmem_primal_of_mix : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 →
        (1 - α) * dMin + α * dMax ≤ ρ ^ p →
        (1 - α) * dMin + α * dMax = ρ ^ p ∨ lamN = 0 →
        g n lamN ≤ vPrimal := by
      intro α hα0 hα1 hcost_le hcomp_slack
      let π₁ : Measure (X × X) := P.map fun x ↦ (x, Tmin x)
      let π₂ : Measure (X × X) := P.map fun x ↦ (x, Tmax x)
      let π : Measure (X × X) :=
        ENNReal.ofReal (1 - α) • π₁ + ENNReal.ofReal α • π₂
      let Q₁ : Measure X := P.map Tmin
      let Q₂ : Measure X := P.map Tmax
      let Q : Measure X := ENNReal.ofReal (1 - α) • Q₁ + ENNReal.ofReal α • Q₂
      have hQ₁_prob : IsProbabilityMeasure Q₁ :=
        ⟨by rw [Measure.map_apply hTmin_meas MeasurableSet.univ, Set.preimage_univ,
          MeasureTheory.measure_univ]⟩
      have hQ₂_prob : IsProbabilityMeasure Q₂ :=
        ⟨by rw [Measure.map_apply hTmax_meas MeasurableSet.univ, Set.preimage_univ,
          MeasureTheory.measure_univ]⟩
      have hsum_w : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0]; simp
      have hQ_prob : IsProbabilityMeasure Q := ⟨by
        simp [Q, hQ₁_prob.measure_univ, hQ₂_prob.measure_univ, hsum_w]⟩
      have hcp₁ : IsCoupling π₁ P Q₁ := isCoupling_map_prodMk P hTmin_meas.aemeasurable
      have hcp₂ : IsCoupling π₂ P Q₂ := isCoupling_map_prodMk P hTmax_meas.aemeasurable
      have hcp : IsCoupling π P Q := by
        refine ⟨?_, ?_⟩
        · refine Measure.ext fun s hs ↦ ?_
          simp only [π, Measure.map_apply measurable_fst hs, Measure.add_apply, Measure.smul_apply,
            smul_eq_mul]
          rw [hcp₁.measure_preimage_fst hs, hcp₂.measure_preimage_fst hs, ← add_mul, hsum_w,
            one_mul]
        · refine Measure.ext fun s hs ↦ ?_
          simp only [π, Q, Measure.map_apply measurable_snd hs, Measure.add_apply,
            Measure.smul_apply, smul_eq_mul]
          rw [hcp₁.measure_preimage_snd hs, hcp₂.measure_preimage_snd hs]
      have hcost_π₁ : ∫⁻ z, edist z.1 z.2 ^ p ∂π₁ = ENNReal.ofReal dMin := by
        have hpair : Measurable (fun x : X ↦ (x, Tmin x)) := measurable_id.prodMk hTmin_meas
        have hed : Measurable (fun z : X × X ↦ edist z.1 z.2 ^ p) :=
          measurable_edist.pow_const p
        rw [lintegral_map hed hpair]
        rw [ofReal_integral_eq_lintegral_ofReal hdMin_int
          (Eventually.of_forall fun x ↦ Real.rpow_nonneg dist_nonneg p)]
        refine lintegral_congr fun x ↦ ?_
        dsimp [cn, c, Tmin]
        rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le, edist_dist, dist_comm]
      have hcost_π₂ : ∫⁻ z, edist z.1 z.2 ^ p ∂π₂ = ENNReal.ofReal dMax := by
        have hpair : Measurable (fun x : X ↦ (x, Tmax x)) := measurable_id.prodMk hTmax_meas
        have hed : Measurable (fun z : X × X ↦ edist z.1 z.2 ^ p) :=
          measurable_edist.pow_const p
        rw [lintegral_map hed hpair]
        rw [ofReal_integral_eq_lintegral_ofReal hdMax_int
          (Eventually.of_forall fun x ↦ Real.rpow_nonneg dist_nonneg p)]
        refine lintegral_congr fun x ↦ ?_
        dsimp [cn, c, Tmax]
        rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le, edist_dist, dist_comm]
      have hQ_ball : InWassersteinPBall p P ρ Q := by
        refine ⟨hQ_prob, (wassersteinPCost_le_lintegral hcp).trans ?_⟩
        dsimp only [π]
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          hcost_π₁, hcost_π₂, smul_eq_mul, smul_eq_mul,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1),
          ← ENNReal.ofReal_mul hα0,
          ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα1) (integral_nonneg fun _ ↦
              Real.rpow_nonneg dist_nonneg p))
            (mul_nonneg hα0 (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p))]
        exact ENNReal.ofReal_le_ofReal hcost_le
      have hℓ_Q₁ : Integrable ℓ Q₁ :=
        (integrable_map_measure hℓ_cont.aestronglyMeasurable
          hTmin_meas.aemeasurable).mpr hℓ_Tmin_int
      have hℓ_Q₂ : Integrable ℓ Q₂ :=
        (integrable_map_measure hℓ_cont.aestronglyMeasurable
          hTmax_meas.aemeasurable).mpr hℓ_Tmax_int
      have hℓ_Q : Integrable ℓ Q :=
        (hℓ_Q₁.smul_measure ENNReal.ofReal_ne_top).add_measure
          (hℓ_Q₂.smul_measure ENNReal.ofReal_ne_top)
      have hQ_val : ∫ y, ℓ y ∂Q = (1 - α) * ∫ x, ℓ (Tmin x) ∂P + α * ∫ x, ℓ (Tmax x) ∂P := by
        rw [integral_add_measure (hℓ_Q₁.smul_measure ENNReal.ofReal_ne_top)
            (hℓ_Q₂.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure,
          integral_map hTmin_meas.aemeasurable hℓ_cont.aestronglyMeasurable,
          integral_map hTmax_meas.aemeasurable hℓ_cont.aestronglyMeasurable,
          smul_eq_mul, smul_eq_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0]
      have hℓ_min_eq : ∫ x, ℓ (Tmin x) ∂P = (∫ x, Phi n lamN x ∂P) + lamN * dMin := by
        have hpt (x : X) : ℓ (Tmin x) = Phi n lamN x + lamN * cn (kMin x) x := by
          have := (hspec_min x).1; dsimp [fn, cn, f, Tmin] at this ⊢; linarith
        simp_rw [hpt]
        rw [integral_add (hPhi_int n lamN) (hdMin_int.const_mul lamN), integral_const_mul]
      have hℓ_max_eq : ∫ x, ℓ (Tmax x) ∂P = (∫ x, Phi n lamN x ∂P) + lamN * dMax := by
        have hpt (x : X) : ℓ (Tmax x) = Phi n lamN x + lamN * cn (kMax x) x := by
          have := (hspec_max x).1; dsimp [fn, cn, f, Tmax] at this ⊢; linarith
        simp_rw [hpt]
        rw [integral_add (hPhi_int n lamN) (hdMax_int.const_mul lamN), integral_const_mul]
      have hg_eq : g n lamN = ∫ y, ℓ y ∂Q := by
        rw [hQ_val, hℓ_min_eq, hℓ_max_eq]
        dsimp [g]
        rcases hcomp_slack with heq | hlam0
        · linear_combination -lamN * heq
        · subst hlam0; ring
      rw [hg_eq]
      exact le_csSup hP_bdd ⟨Q, hQ_ball, hℓ_Q, rfl⟩
    by_cases hlam0 : lamN = 0
    · exact ⟨lamN, hlamN_mem, hmem_primal_of_mix 0 le_rfl zero_le_one (by linarith) (Or.inr hlam0)⟩
    · have hlam_pos : 0 < lamN := lt_of_le_of_ne hlamN_mem.1 (Ne.symm hlam0)
      -- Left directional derivative gives `ρ^p ≤ dMax`.
      have hdMax_ge : ρ ^ p ≤ dMax := by
        let tSeq : ℕ → ℝ := fun m ↦ lamN / (m + 2 : ℝ)
        have ht_pos (m : ℕ) : 0 < tSeq m := by dsimp [tSeq]; positivity
        have ht_le (m : ℕ) : tSeq m ≤ lamN := by
          dsimp [tSeq]; exact div_le_self hlam_pos.le (by linarith : (1 : ℝ) ≤ m + 2)
        have ht_tend : Tendsto tSeq atTop (𝓝 0) := by
          have h : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
          simpa [tSeq, div_eq_mul_inv] using (tendsto_const_nhds (x := lamN)).mul h
        have hdq_nn (m : ℕ) : 0 ≤ -ρ ^ p +
            ∫ x, (Phi n (lamN - tSeq m) x - Phi n lamN x) / tSeq m ∂P := by
          have hmin := hlamN_glob (lamN - tSeq m) (sub_nonneg.mpr (ht_le m))
          have hdiff : g n (lamN - tSeq m) - g n lamN =
              -tSeq m * ρ ^ p + ∫ x, (Phi n (lamN - tSeq m) x - Phi n lamN x) ∂P := by
            dsimp [g]
            rw [integral_sub (hPhi_int n (lamN - tSeq m)) (hPhi_int n lamN)]
            ring
          have hdiv : 0 ≤ (g n (lamN - tSeq m) - g n lamN) / tSeq m :=
            div_nonneg (sub_nonneg.mpr hmin) (ht_pos m).le
          rw [hdiff, add_div, neg_mul, neg_div, mul_div_cancel_left₀ _ (ht_pos m).ne',
            ← integral_div] at hdiv
          exact hdiv
        have hpt_dq (x : X) :
            Tendsto (fun m ↦ (Phi n (lamN - tSeq m) x - Phi n lamN x) / tSeq m)
              atTop (𝓝 (cn (kMax x) x)) := by
          obtain ⟨δ, hδ_pos, hδ⟩ := hchoose_gap x
          have hMx_nn : 0 ≤ M_x x := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg dist_nonneg p
          have hev : ∀ᶠ m in atTop,
              (Phi n (lamN - tSeq m) x - Phi n lamN x) / tSeq m = cn (kMax x) x := by
            filter_upwards [ht_tend.eventually (gt_mem_nhds
              (div_pos hδ_pos (by linarith : 0 < M_x x + 1)))] with m hm
            have hpos_m := ht_pos m
            have hval : Phi n (lamN - tSeq m) x = Phi n lamN x + tSeq m * cn (kMax x) x := by
              refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) ?_
              · let jf : Fin (n + 1) := ⟨j, Finset.mem_range.mp hj⟩
                rcases eq_or_lt_of_le (Finset.le_sup' (fun k ↦ f k lamN x) hj) with htie | hstrict
                · have hc_le := (hspec_max x).2 jf htie
                  dsimp only [f, fn, cn] at htie ⊢; nlinarith
                · have hgap := hδ jf hstrict
                  have h1 : cn jf x ≤ M_x x := hc_le_Mx jf x
                  have h2 : tSeq m * (M_x x + 1) < δ :=
                    (lt_div_iff₀ (by linarith : 0 < M_x x + 1)).mp hm
                  have hcn_nn : 0 ≤ cn (kMax x) x := Real.rpow_nonneg dist_nonneg p
                  dsimp only [f, fn, cn] at hgap ⊢; nlinarith
              · have hk := Finset.le_sup' (fun k ↦ f k (lamN - tSeq m) x)
                  (Finset.mem_range.mpr (kMax x).isLt)
                have heq_m : f (kMax x).val (lamN - tSeq m) x =
                    fn (kMax x) x + tSeq m * cn (kMax x) x := by dsimp [f, fn, cn]; ring
                rw [heq_m, (hspec_max x).1] at hk; exact hk
            rw [hval]; field_simp [hpos_m.ne']; ring
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        have hdom (m : ℕ) : ∀ᵐ x ∂P,
            ‖(Phi n (lamN - tSeq m) x - Phi n lamN x) / tSeq m‖ ≤ M_x x :=
          Eventually.of_forall fun x ↦ by
            have h := hdom_dq (lamN - tSeq m) (tSeq m) (ht_pos m) x
            simpa [sub_sub_cancel_left, abs_neg, abs_of_pos (ht_pos m),
              div_self (ht_pos m).ne'] using h
        have htend := tendsto_integral_of_dominated_convergence M_x
          (fun m ↦ Measurable.aestronglyMeasurable
            (((hPhi_meas n (lamN - tSeq m)).sub (hPhi_meas n lamN)).div_const _))
          hMx_int hdom (Eventually.of_forall hpt_dq)
        have hlim := ge_of_tendsto (tendsto_const_nhds.add htend) (Eventually.of_forall hdq_nn)
        linarith
      by_cases heq_d : dMax = dMin
      · exact ⟨lamN, hlamN_mem, hmem_primal_of_mix 0 le_rfl zero_le_one
          (by linarith) (Or.inl (by linarith))⟩
      · have hpos_diff : 0 < dMax - dMin :=
          lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq_d).symm
        let α : ℝ := (ρ ^ p - dMin) / (dMax - dMin)
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hdMin_le) hpos_diff.le
        have hα1 : α ≤ 1 := (div_le_one hpos_diff).mpr (by linarith)
        have hmix : (1 - α) * dMin + α * dMax = ρ ^ p := by
          dsimp [α]; field_simp [hpos_diff.ne']; ring
        exact ⟨lamN, hlamN_mem, hmem_primal_of_mix α hα0 hα1 hmix.le (Or.inl hmix)⟩
  -- Choose sequence `lamSeq n ∈ [0, M_lam]` with `g (N₀ + n) (lamSeq n) ≤ vPrimal`.
  choose lamSeq hlamSeq_mem hlamSeq_le using fun n : ℕ ↦ hex_seq (N₀ + n) (Nat.le_add_right _ _)
  obtain ⟨lamStar, hlamStar_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := M_lam)).tendsto_subseq hlamSeq_mem
  -- Uniform lower-bound minorant `-h(x)` for all `n` and `lam ∈ [0, M_lam + 1]`.
  let h : X → ℝ := fun x ↦ |ℓ (d 0)| + (M_lam + 1) * c 0 x
  have hh_int : Integrable h P := (integrable_const _).add ((hc_int 0).const_mul (M_lam + 1))
  have hPhi_ge_neg_h (n : ℕ) (lam : ℝ) (hlam : lam ∈ Icc 0 M_lam) (x : X) :
      0 ≤ Phi n lam x + h x := by
    have h0 : f 0 lam x ≤ Phi n lam x :=
      Finset.le_sup' (fun k ↦ f k lam x) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have hc0 : 0 ≤ c 0 x := Real.rpow_nonneg dist_nonneg p
    dsimp [f, h] at h0 ⊢
    nlinarith [neg_le_abs (ℓ (d 0)), hlam.2]
  -- Apply Fatou's lemma to `ENNReal.ofReal (Phi (N₀ + φ j) (lamSeq (φ j)) x + h x)`.
  let ψInf : X → ℝ≥0∞ := fun x ↦
    liminf (fun j ↦ ENNReal.ofReal (Phi (N₀ + φ j) (lamSeq (φ j)) x + h x)) atTop
  have hψInf_meas : Measurable ψInf :=
    Measurable.liminf fun j ↦
      ENNReal.measurable_ofReal.comp ((hPhi_meas _ _).add
        ((continuous_const.add (continuous_const.mul (hc_cont 0))).measurable))
  have hfatou : ∫⁻ x, ψInf x ∂P ≤ ENNReal.ofReal (vPrimal - lamStar * ρ ^ p + ∫ x, h x ∂P) := by
    have h1 : ∫⁻ x, ψInf x ∂P ≤
        liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (Phi (N₀ + φ j) (lamSeq (φ j)) x + h x) ∂P) atTop :=
      lintegral_liminf_le fun j ↦
        ENNReal.measurable_ofReal.comp ((hPhi_meas _ _).add
          ((continuous_const.add (continuous_const.mul (hc_cont 0))).measurable))
    have h2 (j : ℕ) :
        ∫⁻ x, ENNReal.ofReal (Phi (N₀ + φ j) (lamSeq (φ j)) x + h x) ∂P =
        ENNReal.ofReal (g (N₀ + φ j) (lamSeq (φ j)) - lamSeq (φ j) * ρ ^ p + ∫ x, h x ∂P) := by
      have hj_int : Integrable (fun x ↦ Phi (N₀ + φ j) (lamSeq (φ j)) x + h x) P :=
        (hPhi_int _ _).add hh_int
      rw [← ofReal_integral_eq_lintegral_ofReal hj_int
        (Eventually.of_forall (hPhi_ge_neg_h _ _ (hlamSeq_mem _)))]
      congr 1
      rw [integral_add (hPhi_int _ _) hh_int]
      dsimp [g]; ring
    simp_rw [h2] at h1
    have hbd_ev : ∀ j : ℕ,
        ENNReal.ofReal (g (N₀ + φ j) (lamSeq (φ j)) - lamSeq (φ j) * ρ ^ p + ∫ x, h x ∂P) ≤
        ENNReal.ofReal (vPrimal - lamSeq (φ j) * ρ ^ p + ∫ x, h x ∂P) := fun j ↦
      ENNReal.ofReal_le_ofReal (by linarith [hlamSeq_le (φ j)])
    have htend_rhs : Tendsto (fun j ↦ ENNReal.ofReal (vPrimal - lamSeq (φ j) * ρ ^ p + ∫ x, h x ∂P))
        atTop (𝓝 (ENNReal.ofReal (vPrimal - lamStar * ρ ^ p + ∫ x, h x ∂P))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds.sub (hφ_tend.mul tendsto_const_nhds)).add tendsto_const_nhds)
    calc ∫⁻ x, ψInf x ∂P
        ≤ liminf (fun j ↦ ENNReal.ofReal (vPrimal - lamSeq (φ j) * ρ ^ p + ∫ x, h x ∂P)) atTop :=
          h1.trans (liminf_le_liminf (Eventually.of_forall hbd_ev))
      _ = ENNReal.ofReal (vPrimal - lamStar * ρ ^ p + ∫ x, h x ∂P) := htend_rhs.liminf_eq
  have hψInf_fin : ∫⁻ x, ψInf x ∂P < ⊤ := hfatou.trans_lt ENNReal.ofReal_lt_top
  -- Pick one point `x₁` where `ψInf x₁ < ⊤` to certify boundedness for every `lamStar + δ`.
  have hae_fin : ∀ᵐ x ∂P, ψInf x < ⊤ := ae_lt_top hψInf_meas hψInf_fin.ne
  obtain ⟨x₁, hx₁_fin⟩ := (hae_fin.exists : ∃ x₁, ψInf x₁ < ⊤)
  -- For every `k` and every `x`, `ENNReal.ofReal (f k lamStar x + h x) ≤ ψInf x`.
  have hf_le_ψInf (k : ℕ) (x : X) : ENNReal.ofReal (f k lamStar x + h x) ≤ ψInf x := by
    have htend_k : Tendsto (fun j ↦ ENNReal.ofReal (f k (lamSeq (φ j)) x + h x))
        atTop (𝓝 (ENNReal.ofReal (f k lamStar x + h x))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds.sub (hφ_tend.mul tendsto_const_nhds)).add tendsto_const_nhds)
    have hev_k : ∀ᶠ j in atTop,
        ENNReal.ofReal (f k (lamSeq (φ j)) x + h x) ≤
        ENNReal.ofReal (Phi (N₀ + φ j) (lamSeq (φ j)) x + h x) := by
      filter_upwards [eventually_ge_atTop k] with j hj
      refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
      have hj_le : j ≤ φ j := hφ_mono.id_le j
      exact Finset.le_sup' (fun m ↦ f m (lamSeq (φ j)) x) (Finset.mem_range.mpr (by omega))
    calc ENNReal.ofReal (f k lamStar x + h x)
        = liminf (fun j ↦ ENNReal.ofReal (f k (lamSeq (φ j)) x + h x)) atTop :=
          htend_k.liminf_eq.symm
      _ ≤ ψInf x := liminf_le_liminf hev_k
  -- Transfer bound from dense sequence `range d` to all `y : X` at `x₁`.
  let B₁ : ℝ := (ψInf x₁).toReal - h x₁
  have hbound_x₁ (y : X) : ℓ y - lamStar * dist x₁ y ^ p ≤ B₁ := by
    have hdk (k : ℕ) : ℓ (d k) - lamStar * dist x₁ (d k) ^ p ≤ B₁ := by
      have hle := hf_le_ψInf k x₁
      have hle' := (ENNReal.ofReal_le_iff_le_toReal hx₁_fin.ne).mp hle
      dsimp [f, c, B₁] at hle' ⊢
      rw [dist_comm] at hle'
      linarith
    have hcl : IsClosed {y : X | ℓ y - lamStar * dist x₁ y ^ p ≤ B₁} :=
      isClosed_le (hℓ_cont.sub (continuous_const.mul (hcont_dist x₁))) continuous_const
    exact hcl.closure_subset_iff.mpr (by rintro _ ⟨k, rfl⟩; exact hdk k) (hd_dense y)
  -- For every `δ ∈ (0, 1]`, construct a feasible dual pair `(lamStar + δ, ψ_δ)` with value
  -- `≤ vPrimal + δ * ρ^p`.
  have hvDual_le_add : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → vDual ≤ vPrimal + δ * ρ ^ p := by
    intro δ hδ hδ1
    have hcoeff : ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ x y : X,
        ℓ y - (lamStar + δ) * dist x y ^ p ≤ B₁ + Cδ * dist x₁ x ^ p := by
      rcases eq_or_lt_of_le hlamStar_mem.1 with h0 | hpos
      · refine ⟨0, le_rfl, fun x y ↦ ?_⟩
        have hy := hbound_x₁ y
        rw [← h0, zero_mul, sub_zero] at hy
        have hdist : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg p
        rw [← h0, zero_add, zero_mul, add_zero]
        nlinarith
      · rcases eq_or_lt_of_le hp with hp1 | hp_gt
        · refine ⟨lamStar, hpos.le, fun x y ↦ ?_⟩
          have hy := hbound_x₁ y
          have htri : dist x₁ y ≤ dist x₁ x + dist x y := dist_triangle x₁ x y
          have hmul := mul_le_mul_of_nonneg_left htri hpos.le
          rw [← hp1] at hy ⊢
          simp only [Real.rpow_one] at hy ⊢
          have hδd : 0 ≤ δ * dist x y := mul_nonneg hδ.le dist_nonneg
          linarith
        · let ratio : ℝ := lamStar / (lamStar + δ)
          have hratio_pos : 0 < ratio := div_pos hpos (by linarith)
          have hratio_lt1 : ratio < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let θ : ℝ := ratio ^ (1 / (p - 1))
          have hθ0 : 0 < θ := Real.rpow_pos_of_pos hratio_pos _
          have hθ1 : θ < 1 := Real.rpow_lt_one hratio_pos.le hratio_lt1
            (div_pos zero_lt_one (sub_pos.mpr hp_gt))
          have hθ_pow : lamStar * θ ^ (1 - p) = lamStar + δ := by
            dsimp [θ]
            rw [← Real.rpow_mul hratio_pos.le]
            have hexp : 1 / (p - 1) * (1 - p) = -1 := by
              field_simp [(sub_pos.mpr hp_gt).ne']; ring
            rw [hexp, Real.rpow_neg_one]
            dsimp [ratio]
            field_simp [hpos.ne', (by linarith : lamStar + δ ≠ 0)]
          refine ⟨lamStar * (1 - θ) ^ (1 - p), by positivity, fun x y ↦ ?_⟩
          have htri := (Real.rpow_le_rpow dist_nonneg (dist_triangle x₁ x y) hp_pos.le).trans
            (rpow_add_le_weighted hp dist_nonneg dist_nonneg hθ0 hθ1)
          have hmul := mul_le_mul_of_nonneg_left htri hpos.le
          rw [mul_add, ← mul_assoc, ← mul_assoc, hθ_pow] at hmul
          have hy := hbound_x₁ y
          linarith
    obtain ⟨Cδ, hCδ_nn, hCδ⟩ := hcoeff
    let ψδ : X → ℝ := fun x ↦ ⨆ k : ℕ, f k (lamStar + δ) x
    have hψδ_bdd (x : X) : BddAbove (range fun k : ℕ ↦ f k (lamStar + δ) x) :=
      ⟨B₁ + Cδ * dist x₁ x ^ p, fun _ ⟨k, hk⟩ ↦ by
        rw [← hk]; dsimp [f, c]; rw [dist_comm]; exact hCδ x (d k)⟩
    have hψδ_meas : Measurable ψδ :=
      Measurable.iSup fun k ↦ (continuous_const.sub (continuous_const.mul (hc_cont k))).measurable
    have hψδ_ge (x y : X) : ℓ y - (lamStar + δ) * dist x y ^ p ≤ ψδ x := by
      have hdk (k : ℕ) : ℓ (d k) - (lamStar + δ) * dist x (d k) ^ p ≤ ψδ x := by
        have := le_ciSup (hψδ_bdd x) k
        dsimp [f, c] at this
        rwa [dist_comm] at this
      have hcl : IsClosed {y : X | ℓ y - (lamStar + δ) * dist x y ^ p ≤ ψδ x} :=
        isClosed_le (hℓ_cont.sub (continuous_const.mul (hcont_dist x))) continuous_const
      exact hcl.closure_subset_iff.mpr (by rintro _ ⟨k, rfl⟩; exact hdk k) (hd_dense y)
    have hψδ_le_cap (x : X) : ψδ x ≤ B₁ + Cδ * dist x₁ x ^ p :=
      ciSup_le fun k ↦ by dsimp [f, c]; rw [dist_comm]; exact hCδ x (d k)
    have hψδ_int : Integrable ψδ P := by
      have hlo : Integrable ℓ P := hℓ_int
      have hhi : Integrable (fun x ↦ B₁ + Cδ * dist x₁ x ^ p) P :=
        (integrable_const B₁).add ((hmom_int x₁).const_mul Cδ)
      refine Integrable.mono' (hlo.abs.add hhi.abs) hψδ_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      have h1 : ℓ x ≤ ψδ x := by simpa [Real.zero_rpow hp_pos.ne'] using hψδ_ge x x
      have h2 : ψδ x ≤ B₁ + Cδ * dist x₁ x ^ p := hψδ_le_cap x
      rw [Real.norm_eq_abs, abs_le]
      change -(|ℓ x| + |B₁ + Cδ * dist x₁ x ^ p|) ≤ ψδ x ∧
        ψδ x ≤ |ℓ x| + |B₁ + Cδ * dist x₁ x ^ p|
      exact ⟨by linarith [neg_le_abs (ℓ x), abs_nonneg (B₁ + Cδ * dist x₁ x ^ p)],
        by linarith [le_abs_self (B₁ + Cδ * dist x₁ x ^ p), abs_nonneg (ℓ x)]⟩
    have hψδ_dual : (lamStar + δ) * ρ ^ p + ∫ x, ψδ x ∂P ∈ wassersteinDualSet p P ℓ ρ :=
      ⟨lamStar + δ, by linarith [hlamStar_mem.1], ψδ, hψδ_int, hψδ_ge, rfl⟩
    -- Compare `ψδ + h` with `ψInf` almost everywhere.
    have hψδ_le_ψInf : ∀ᵐ x ∂P, ENNReal.ofReal (ψδ x + h x) ≤ ψInf x :=
      Eventually.of_forall fun x ↦ by
        by_cases hxfin : ψInf x < ⊤
        · have hk (k : ℕ) : f k (lamStar + δ) x ≤ (ψInf x).toReal - h x := by
            have h1 : f k (lamStar + δ) x ≤ f k lamStar x := by
              have hc_nn : 0 ≤ c k x := Real.rpow_nonneg dist_nonneg p
              dsimp [f]; nlinarith
            have h2 := (ENNReal.ofReal_le_iff_le_toReal hxfin.ne).mp (hf_le_ψInf k x)
            linarith
          have hsup : ψδ x ≤ (ψInf x).toReal - h x := ciSup_le hk
          exact (ENNReal.ofReal_le_iff_le_toReal hxfin.ne).mpr (by linarith)
        · rw [top_le_iff.mp (not_lt.mp hxfin)]; exact le_top
    have hint_ψδ_le : ∫ x, ψδ x ∂P + ∫ x, h x ∂P ≤ vPrimal - lamStar * ρ ^ p + ∫ x, h x ∂P := by
      have hnn : ∀ x : X, 0 ≤ ψδ x + h x := fun x ↦ by
        have h0 : f 0 (lamStar + δ) x ≤ ψδ x := le_ciSup (hψδ_bdd x) 0
        have hc0 : 0 ≤ c 0 x := Real.rpow_nonneg dist_nonneg p
        dsimp [f, h] at h0 ⊢
        nlinarith [neg_le_abs (ℓ (d 0)), hlamStar_mem.2]
      have hsum_int : Integrable (fun x ↦ ψδ x + h x) P := hψδ_int.add hh_int
      have hl_le : ∫⁻ x, ENNReal.ofReal (ψδ x + h x) ∂P ≤
          ENNReal.ofReal (vPrimal - lamStar * ρ ^ p + ∫ x, h x ∂P) :=
        (lintegral_mono_ae hψδ_le_ψInf).trans hfatou
      rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall hnn)] at hl_le
      have hsum_eq : ∫ x, (ψδ x + h x) ∂P = ∫ x, ψδ x ∂P + ∫ x, h x ∂P :=
        integral_add hψδ_int hh_int
      rw [hsum_eq] at hl_le
      have hrhs_nn : 0 ≤ vPrimal - lamStar * ρ ^ p + ∫ x, h x ∂P := by
        have hpos_j (j : ℕ) :
            0 ≤ g (N₀ + φ j) (lamSeq (φ j)) - lamSeq (φ j) * ρ ^ p + ∫ x, h x ∂P := by
          have hnn_j : 0 ≤ ∫ x, (Phi (N₀ + φ j) (lamSeq (φ j)) x + h x) ∂P :=
            integral_nonneg (fun x ↦
              hPhi_ge_neg_h (N₀ + φ j) (lamSeq (φ j)) (hlamSeq_mem (φ j)) x)
          rw [integral_add (hPhi_int _ _) hh_int] at hnn_j
          dsimp [g]; linarith
        exact ge_of_tendsto ((tendsto_const_nhds.sub (hφ_tend.mul tendsto_const_nhds)).add
          tendsto_const_nhds)
          (Eventually.of_forall fun j ↦ by
            dsimp only [Function.comp_apply]
            linarith [hpos_j j, hlamSeq_le (φ j)])
      exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hl_le
    calc vDual ≤ (lamStar + δ) * ρ ^ p + ∫ x, ψδ x ∂P := csInf_le hD_bdd hψδ_dual
      _ ≤ vPrimal + δ * ρ ^ p := by linarith
  exact le_of_forall_pos_lt_add fun ε hε ↦ by
    let δ : ℝ := min 1 (ε / (2 * ρ ^ p))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have h := hvDual_le_add δ hδ_pos hδ_le1
    have hsimp : δ * ρ ^ p ≤ ε / 2 := by
      calc δ * ρ ^ p ≤ (ε / (2 * ρ ^ p)) * ρ ^ p :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hρp_pos.le
        _ = ε / 2 := by field_simp [hρp_pos.ne']
    linarith

end StrongDualityPolish

section HilbertW2Regularization

/-- **Hilbert-space `W₂` gradient-norm regularization bound (`5.24`, `[esfahani2018]`).**
Let `E` be a real inner product space, `ℓ : E → ℝ` differentiable with `L`-Lipschitz gradient
(`L ≥ 0`), `P, Q` probability measures on `E` with `Q ∈ B_{W₂}(P, ρ)` (`ρ ≥ 0`), and
`ℓ ∈ L¹(P) ∩ L¹(Q)` with `‖∇ℓ‖ ∈ L²(P)`. Then
`∫ y, ℓ y ∂Q ≤ ∫ x, ℓ x ∂P + ρ * √(∫ x, ‖∇ℓ x‖² ∂P) + (L / 2) * ρ²`.

This differs from `[esfahani2018]` Theorem 6.3 by proving a sharp second-order `W₂`
gradient-norm regularization bound on arbitrary real Hilbert spaces (no finite dimension or
compact support). -/
@[main_result, cite esfahani2018 "Theorem 6.3 (Wasserstein-2 gradient regularization)"
    (relation := adapted)]
theorem wasserstein_two_dro_lipschitz_regularization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E]
    {ℓ : E → ℝ} {g : E → E} {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hderiv : ∀ x, HasFDerivAt ℓ (innerSL ℝ (g x)) x)
    (hLsmooth : ∀ x y : E, ℓ y ≤ ℓ x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2)
    {P Q : Measure E} [IsProbabilityMeasure P] (hQ_ball : InWassersteinPBall 2 P ρ Q)
    (hℓP : Integrable ℓ P) (hℓQ : Integrable ℓ Q)
    (hg_int : Integrable (fun x : E ↦ ‖g x‖ ^ 2) P) :
    ∫ y, ℓ y ∂Q ≤ ∫ x, ℓ x ∂P + ρ * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P) + (L / 2) * ρ ^ 2 := by
  have _ := hderiv
  let G : ℝ := Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P)
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hG_sq : G ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  -- Reduce to `W₂` weak duality with `lam = t + L / 2` for every `t > 0`!
  have hquad_bound (t : ℝ) (ht : 0 < t) :
      ∫ y, ℓ y ∂Q ≤ ∫ x, ℓ x ∂P + (t + L / 2) * ρ ^ 2 + (4 * t)⁻¹ * G ^ 2 := by
    let φ : E → ℝ := fun x ↦ ℓ x + (4 * t)⁻¹ * ‖g x‖ ^ 2
    have hφ_int : Integrable φ P := hℓP.add (hg_int.const_mul (4 * t)⁻¹)
    have hφ_le : ∀ x y : E, ℓ y - (t + L / 2) * dist x y ^ (2 : ℝ) ≤ φ x := by
      intro x y
      have hcs : ⟪g x, y - x⟫ ≤ ‖g x‖ * ‖y - x‖ := real_inner_le_norm _ _
      have hyoung : ‖g x‖ * ‖y - x‖ ≤ (4 * t)⁻¹ * ‖g x‖ ^ 2 + t * ‖y - x‖ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt t * ‖y - x‖ - (2 * Real.sqrt t)⁻¹ * ‖g x‖) ^ 2 :=
          sq_nonneg _
        have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have h1 : (Real.sqrt t * ‖y - x‖) ^ 2 = t * ‖y - x‖ ^ 2 := by rw [mul_pow, hs]
        have h2 : ((2 * Real.sqrt t)⁻¹ * ‖g x‖) ^ 2 = (4 * t)⁻¹ * ‖g x‖ ^ 2 := by
          rw [mul_pow, inv_pow, mul_pow, hs]; ring
        have h3 : 2 * (Real.sqrt t * ‖y - x‖) * ((2 * Real.sqrt t)⁻¹ * ‖g x‖) =
            ‖g x‖ * ‖y - x‖ := by field_simp [hne]
        linarith [hsq, h1, h2, h3, sub_sq (Real.sqrt t * ‖y - x‖)
          ((2 * Real.sqrt t)⁻¹ * ‖g x‖)]
      have hsm := hLsmooth x y
      have hd : dist x y ^ (2 : ℝ) = ‖y - x‖ ^ 2 := by
        rw [Real.rpow_two, dist_comm, dist_eq_norm]
      rw [hd]; dsimp [φ]; linarith
    have hw := wasserstein_p_dro_weak_duality (by norm_num : (0 : ℝ) ≤ 2) hρ (by positivity)
      hφ_int hφ_le hQ_ball hℓQ
    rw [Real.rpow_two] at hw
    dsimp [φ] at hw
    rw [integral_add hℓP (hg_int.const_mul (4 * t)⁻¹), integral_const_mul, ← hG_sq] at hw
    linarith
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have h0 (ε : ℝ) (hε : 0 < ε) : ∫ y, ℓ y ∂Q ≤ ∫ x, ℓ x ∂P + ε := by
      let t : ℝ := G ^ 2 / (4 * ε) + 1
      have ht : 0 < t := by positivity
      have hb := hquad_bound t ht
      have hrem : (4 * t)⁻¹ * G ^ 2 ≤ ε := by
        have h1 : G ^ 2 ≤ 4 * ε * t := by
          dsimp [t]; field_simp [hε.ne']; nlinarith
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      linarith
    exact le_of_forall_pos_lt_add fun ε hε ↦ by linarith [h0 (ε / 2) (by linarith)]
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
  by_cases hG0 : G = 0
  · change ∫ y, ℓ y ∂Q ≤ ∫ x, ℓ x ∂P + ρ * G + (L / 2) * ρ ^ 2
    rw [hG0, mul_zero, add_zero]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t : ℝ := ε / (2 * ρ ^ 2)
    have hb := hquad_bound t (by positivity)
    rw [hG0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hb
    have ht_eq : t * ρ ^ 2 = ε / 2 := by dsimp [t]; field_simp [hρ_pos.ne']
    linarith
  have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
  have hb := hquad_bound (G / (2 * ρ)) (by positivity)
  have heq : (G / (2 * ρ) + L / 2) * ρ ^ 2 + (4 * (G / (2 * ρ)))⁻¹ * G ^ 2 =
      ρ * G + (L / 2) * ρ ^ 2 := by
    field_simp [hρ_pos.ne', hG_pos.ne']; ring
  linarith

end HilbertW2Regularization

section StatisticalOutOfSample

/-- **Statistical Hoeffding out-of-sample guarantee for empirical DRO (`5.24`, `[hoeffding1963]`).**
Let `X_1, …, X_n` be i.i.d. random variables with common law `P` and bounded loss `ℓ(X_i) ∈ [a, b]`
almost surely (`a < b`). For every `ε ≥ 0`, with probability at least
`1 - 2 exp(-2 n ε² / (b - a)²)`, the true expected loss `∫ ℓ dP` is bounded by the empirical loss
plus `ε` (and hence by every Wasserstein-`p` DRO value of radius `ρ ≥ 0` around the empirical
measure plus `ε`). This differs from [hoeffding1963] by composing Hoeffding's tail bound with the
empirical Wasserstein-`p` DRO ball inequality for arbitrary measurable bounded losses. -/
@[main_result, cite hoeffding1963 "Theorem 2, (2.6) (out-of-sample DRO guarantee)"
    (relation := adapted)]
theorem empirical_dro_hoeffding_out_of_sample
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → S} {P : Measure S}
    (hind : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = P)
    {ℓ : S → ℝ} (hℓ_meas : Measurable ℓ) {a b : ℝ} (hab : a < b)
    (hℓ_bdd : ∀ s : S, ℓ s ∈ Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) ≤
      μ.real {ω | ∫ s, ℓ s ∂P ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (X i ω) + ε} := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let Y : Fin n → Ω → ℝ := fun i ω ↦ ℓ (X i ω)
  have hY_ind : iIndepFun Y μ := hind.comp (fun _ ↦ ℓ) (fun _ ↦ hℓ_meas)
  have hY_meas (i : Fin n) : AEMeasurable (Y i) μ := (hℓ_meas.comp (hX_meas i)).aemeasurable
  have hY_bdd : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, Y i ω ∈ Icc a b :=
    fun i _ ↦ Eventually.of_forall fun ω ↦ hℓ_bdd (X i ω)
  have hY_mean (i : Fin n) : ∫ ω, Y i ω ∂μ = ∫ s, ℓ s ∂P := by
    rw [← hX_law i]
    exact (integral_map (hX_meas i).aemeasurable hℓ_meas.aestronglyMeasurable).symm
  have hhoeff := ProbabilityTheory.hoeffding_twoSided hY_ind (fun i _ ↦ hY_meas i) hY_bdd
    (mul_nonneg hn_pos.le hε)
  have hsimp_exp :
      -2 * ((n : ℝ) * ε) ^ 2 / ∑ _i : Fin n, (b - a) ^ 2 =
      -2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hba_pos.ne']
  rw [hsimp_exp] at hhoeff
  let bad : Set Ω := {ω | (n : ℝ) * ε ≤ |∑ i : Fin n, (Y i ω - ∫ x, Y i x ∂μ)|}
  let good : Set Ω := {ω | ∫ s, ℓ s ∂P ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (X i ω) + ε}
  have hbad_meas : MeasurableSet bad := by
    have hm : Measurable (fun ω ↦ |∑ i : Fin n, (Y i ω - ∫ x, Y i x ∂μ)|) :=
      continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ (hℓ_meas.comp (hX_meas i)).sub measurable_const)
    exact measurableSet_le measurable_const hm
  have hsub : badᶜ ⊆ good := by
    intro ω hω
    have hlt : |∑ i : Fin n, (Y i ω - ∫ x, Y i x ∂μ)| < (n : ℝ) * ε := not_le.mp hω
    have hsum : ∑ i : Fin n, (Y i ω - ∫ x, Y i x ∂μ) =
        (∑ i : Fin n, ℓ (X i ω)) - (n : ℝ) * ∫ s, ℓ s ∂P := by
      simp_rw [hY_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rfl
    rw [hsum] at hlt
    have hlow : -((n : ℝ) * ε) < (∑ i : Fin n, ℓ (X i ω)) - (n : ℝ) * ∫ s, ℓ s ∂P :=
      (abs_lt.mp hlt).1
    have : (n : ℝ) * ∫ s, ℓ s ∂P ≤ (∑ i : Fin n, ℓ (X i ω)) + (n : ℝ) * ε := by linarith
    have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hn_pos.le)
    rw [inv_mul_cancel_left₀ hn_pos.ne', mul_add, inv_mul_cancel_left₀ hn_pos.ne'] at this
    exact this
  have hcompl : μ.real badᶜ = 1 - μ.real bad := by
    rw [probReal_compl_eq_one_sub hbad_meas]
  calc 1 - 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2)
      ≤ 1 - μ.real bad := sub_le_sub_left hhoeff 1
    _ = μ.real badᶜ := hcompl.symm
    _ ≤ μ.real good := measureReal_mono hsub

/-- **Uniform finite-sample out-of-sample guarantee for TV-divergence DRO (`5.24`,
`[hoeffding1963]`).** On any finite measurable space `S` with i.i.d. samples `X_1, …, X_n ~ P`,
the empirical TV ball `{Q | (1/2) ∑_s |Q({s}) - P_n({s})| ≤ ρ}` contains the true law `P` with
probability at least `1 - 2 |S| exp(-2 n (2 ρ / |S|)²)`, guaranteeing
`∫ ℓ dP ≤ sup_{TV(P_n, Q) ≤ ρ} ∫ ℓ dQ` simultaneously for ALL loss functions `ℓ : S → ℝ`.
This differs from [hoeffding1963] by applying a union bound over a finite space to yield uniform
TV-ball out-of-sample coverage simultaneously over all loss functions. -/
@[main_result, cite hoeffding1963 "Theorem 2, (2.6) (uniform TV-DRO out-of-sample coverage)"
    (relation := adapted)]
theorem tv_dro_out_of_sample_finite
    {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → S} {P : Measure S} [IsProbabilityMeasure P]
    (hind : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = P)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    1 - 2 * (Fintype.card S : ℝ) *
        Real.exp (-8 * (n : ℝ) * (ρ / (Fintype.card S : ℝ)) ^ 2) ≤
      μ.real {ω | ∀ ℓ : S → ℝ,
        ∑ s : S, P.real {s} * ℓ s ≤
          sSup {v | ∃ q : S → ℝ, (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 ∧
            (1 / 2 : ℝ) * ∑ s, |q s - (n : ℝ)⁻¹ * ∑ i : Fin n, if X i ω = s then 1 else 0| ≤ ρ ∧
            v = ∑ s, q s * ℓ s}} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  let t : ℝ := 2 * ρ / (Fintype.card S : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  let pEmp (ω : Ω) (s : S) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, if X i ω = s then (1 : ℝ) else 0
  let badS (s : S) : Set Ω := {ω | t ≤ |pEmp ω s - P.real {s}|}
  have hbadS_le (s : S) : μ.real (badS s) ≤
      2 * Real.exp (-8 * (n : ℝ) * (ρ / (Fintype.card S : ℝ)) ^ 2) := by
    let Y : Fin n → Ω → ℝ := fun i ω ↦ if X i ω = s then (1 : ℝ) else 0
    have h1_meas : Measurable (Set.indicator ({s} : Set S) fun _ ↦ (1 : ℝ)) :=
      measurable_const.indicator (measurableSet_singleton s)
    have hY_eq (i : Fin n) : Y i = (Set.indicator ({s} : Set S) fun _ ↦ (1 : ℝ)) ∘ X i := by
      ext ω
      dsimp only [Y, Function.comp_apply]
      by_cases h : X i ω = s <;> simp [h]
    have hY_ind : iIndepFun Y μ := by
      have heq : Y = fun i ↦ (Set.indicator ({s} : Set S) fun _ ↦ (1 : ℝ)) ∘ X i := funext hY_eq
      rw [heq]
      exact hind.comp (fun _ ↦ _) (fun _ ↦ h1_meas)
    have hY_meas (i : Fin n) : AEMeasurable (Y i) μ := by
      rw [hY_eq i]; exact (h1_meas.comp (hX_meas i)).aemeasurable
    have hY_bdd : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, Y i ω ∈ Icc (0 : ℝ) 1 :=
      fun i _ ↦ Eventually.of_forall fun ω ↦ by
        dsimp [Y]; split_ifs <;> norm_num
    have hY_mean (i : Fin n) : ∫ ω, Y i ω ∂μ = P.real {s} := by
      rw [hY_eq i]
      have := integral_map (μ := μ) (hX_meas i).aemeasurable h1_meas.aestronglyMeasurable
      rw [hX_law i] at this
      simp only [Function.comp_apply]
      rw [← this, integral_indicator (measurableSet_singleton s), setIntegral_const, smul_eq_mul,
        mul_one]
    have hhoeff := ProbabilityTheory.hoeffding_twoSided hY_ind (fun i _ ↦ hY_meas i) hY_bdd
      (mul_nonneg hn_pos.le ht_nn)
    have hsub : badS s ⊆ {ω | (n : ℝ) * t ≤ |∑ i : Fin n, (Y i ω - ∫ x, Y i x ∂μ)|} := by
      intro ω hω
      have hsum : ∑ i : Fin n, (Y i ω - ∫ x, Y i x ∂μ) = (n : ℝ) * (pEmp ω s - P.real {s}) := by
        simp_rw [hY_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        dsimp [pEmp, Y]; field_simp [hn_pos.ne']
      change (n : ℝ) * t ≤ |∑ i : Fin n, (Y i ω - ∫ x, Y i x ∂μ)|
      rw [hsum, abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left hω hn_pos.le
    have hexp_eq :
        -2 * ((n : ℝ) * t) ^ 2 / ∑ _i : Fin n, ((1 : ℝ) - 0) ^ 2 =
        -8 * (n : ℝ) * (ρ / (Fintype.card S : ℝ)) ^ 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [t]; field_simp [hn_pos.ne', hc_pos.ne']; ring
    rw [hexp_eq] at hhoeff
    exact (measureReal_mono hsub).trans hhoeff
  let badAll : Set Ω := ⋃ s : S, badS s
  have hbadAll_le : μ.real badAll ≤
      2 * (Fintype.card S : ℝ) * Real.exp (-8 * (n : ℝ) * (ρ / (Fintype.card S : ℝ)) ^ 2) := by
    calc μ.real (⋃ s : S, badS s)
        ≤ ∑ s : S, μ.real (badS s) := measureReal_iUnion_fintype_le badS
      _ ≤ ∑ _s : S, 2 * Real.exp (-8 * (n : ℝ) * (ρ / (Fintype.card S : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ hbadS_le s
      _ = 2 * (Fintype.card S : ℝ) *
          Real.exp (-8 * (n : ℝ) * (ρ / (Fintype.card S : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hbadAll_meas : MeasurableSet badAll := by
    refine MeasurableSet.iUnion fun s ↦ ?_
    have hm : Measurable (fun ω ↦ |pEmp ω s - P.real {s}|) := by
      refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
      have h1 : Measurable (Set.indicator ({s} : Set S) fun _ ↦ (1 : ℝ)) :=
        measurable_const.indicator (measurableSet_singleton s)
      convert h1.comp (hX_meas i) using 1
      ext ω
      dsimp only [Function.comp_apply]
      by_cases h : X i ω = s <;> simp [h]
    exact measurableSet_le measurable_const hm
  let good : Set Ω := {ω | ∀ ℓ : S → ℝ,
    ∑ s : S, P.real {s} * ℓ s ≤
      sSup {v | ∃ q : S → ℝ, (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 ∧
        (1 / 2 : ℝ) * ∑ s, |q s - pEmp ω s| ≤ ρ ∧ v = ∑ s, q s * ℓ s}}
  have hsub : badAllᶜ ⊆ good := by
    intro ω hω ℓ
    have htv : (1 / 2 : ℝ) * ∑ s : S, |P.real {s} - pEmp ω s| ≤ ρ := by
      have hall : ∀ s : S, |P.real {s} - pEmp ω s| < t := fun s ↦ by
        have hns : ω ∉ badS s := fun hs ↦ hω (Set.mem_iUnion.mpr ⟨s, hs⟩)
        rw [abs_sub_comm]; exact not_le.mp hns
      calc (1 / 2 : ℝ) * ∑ s : S, |P.real {s} - pEmp ω s|
          ≤ (1 / 2 : ℝ) * ∑ _s : S, t :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ (hall s).le) (by norm_num)
        _ = (1 / 2 : ℝ) * ((Fintype.card S : ℝ) * t) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ρ := by dsimp [t]; field_simp [hc_pos.ne']
    have hP_sum : ∑ s : S, P.real {s} = 1 := by
      rw [← probReal_univ (μ := P)]
      rw [← show (⋃ s : S, ({s} : Set S)) = Set.univ by ext x; simp]
      exact (measureReal_iUnion_fintype (fun a b hab ↦ Set.disjoint_singleton.mpr hab)
        (fun s ↦ measurableSet_singleton s)).symm
    have hbdd : BddAbove {v | ∃ q : S → ℝ, (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 ∧
        (1 / 2 : ℝ) * ∑ s, |q s - pEmp ω s| ≤ ρ ∧ v = ∑ s, q s * ℓ s} := by
      refine ⟨∑ s : S, |ℓ s|, ?_⟩
      rintro _ ⟨q, hq_nn, hq_sum, _, rfl⟩
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hqs : q s ≤ 1 := by
        calc q s ≤ ∑ s' : S, q s' := Finset.single_le_sum (fun j _ ↦ hq_nn j) (Finset.mem_univ s)
          _ = 1 := hq_sum
      nlinarith [le_abs_self (ℓ s), abs_nonneg (ℓ s), hq_nn s]
    exact le_csSup hbdd ⟨fun s ↦ P.real {s}, fun s ↦ measureReal_nonneg, hP_sum, htv, rfl⟩
  calc 1 - 2 * (Fintype.card S : ℝ) *
        Real.exp (-8 * (n : ℝ) * (ρ / (Fintype.card S : ℝ)) ^ 2)
      ≤ 1 - μ.real badAll := sub_le_sub_left hbadAll_le 1
    _ = μ.real badAllᶜ := (probReal_compl_eq_one_sub hbadAll_meas).symm
    _ ≤ μ.real good := measureReal_mono hsub

end StatisticalOutOfSample

end OptimizationDynamics.GeneralWassersteinDRO
