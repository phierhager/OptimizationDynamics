/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.HamiltonJacobi.MultidimHomogenization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Compactness.Compact

/-!
# `d`-Dimensional Fathi Weak KAM Theory on the Flat Torus `𝕋^d`

This module formalizes **Fathi's Weak KAM Theorem** in arbitrary dimension `d : ℕ` on the flat
`d`-torus `𝕋^d` (represented by `ℤ^d`-periodic functions `(Fin d → ℝ) → ℝ`), directly extending
the `1`-dimensional development in `WeakKAMExistence.lean` and connecting unconditionally to the
Lions–Papanicolaou–Varadhan (LPV) effective Hamiltonian `lpvEffHam` in
`MultidimHomogenization.lean`.

## Main results

* `IsQuadTonelliLag`: quadratic-growth periodic Tonelli Lagrangians `L : ℝ^d × ℝ^d → ℝ`
  (covering every periodic mechanical Lagrangian `L(x, v) = ½|v|² - V(x)` and magnetic/drift
  perturbations `L(x, v) = ½|v|² + ⟨b(x), v⟩ - V(x)`).
* `legendreHam`: Legendre–Fenchel Hamiltonian `H(x, p) = sup_v (⟨p, v⟩ - L(x, v))`, proved
  continuous, `ℤ^d`-periodic, and coercive.
* `PWC1Curve`, `actionKernel`, `laxOleinik`: exact minimal action kernel and continuous-time
  Lax–Oleinik semigroup `T_t : C(𝕋^d) → C(𝕋^d)` (`t ≥ 0`), with proved:
  - periodicity preservation (`laxOleinik_isPeriodicZd`),
  - monotonicity (`laxOleinik_mono`),
  - constant equivariance (`laxOleinik_add_const`),
  - `L^∞` non-expansiveness (`laxOleinik_nonexpansive`),
  - exact semigroup property `T_{s+t} = T_t ∘ T_s` (`laxOleinik_semigroup`),
  - uniform Lipschitz regularization for all `t ≥ 1` (`laxOleinik_lip_uniform`).
* `mane_critical_value_multidim`: existence and uniqueness of the Mañé critical value `c(L)`
  via Fekete subadditivity, with uniform bound `|T_t 0 x + c * t| ≤ C₀` for all `t ≥ 1`.
* `fathi_weakKAM_multidim`: **Fathi's Weak KAM Theorem on `𝕋^d`** — constructs a `ℤ^d`-periodic,
  uniformly Lipschitz backward weak KAM solution `u_- ∈ C(𝕋^d)` via `u_-(x) = liminf_{t→∞}
  (T_t 0 x + c * t)` (using uniform monotone convergence on compact `unitCube d`), proving
  `∀ t ≥ 0, ∀ x, T_t u_- x + c * t = u_- x`!
* `weakKAM_isViscSub`, `weakKAM_isViscSuper`, `weakKAM_isViscSol`: equivalence between weak KAM
  fixed points and viscosity solutions of `H(x, Du_-) - c = 0` on `𝕋^d`.
* `mane_const_eq_lpvEffHam`: exact equality **`c(L) = lpvEffHam (legendreHam L) 0`** linking
  Fathi's Mañé critical value to the LPV ergodic constant `H̄(0)`.
* `weakKAM_backward_calibrated_orbit`: existence of infinite backward calibrated orbits on `𝕋^d`.

## Sign convention

With `H(x, p) = sup_v (⟨p, v⟩ - L(x, v))`, a backward weak KAM solution `u_-` satisfies
`T_t u_- x + c * t = u_- x` for all `t ≥ 0` and solves `H(x, Du_-) = c` in the viscosity sense,
so `c = c(H) = lpvEffHam H 0` (matching `WeakKAMExistence.lean`).

## References

* [bardi1997], Chapter II & Chapter VI (ergodic Hamilton–Jacobi equations and LPV theory).
* [evans2010], §3.3 & §10.3 (Hopf–Lax and Weak KAM variational methods).
* Note: primary reference Fathi (2008), *Weak KAM Theorem in Lagrangian Dynamics*, is not yet
  in `docs/references.bib`; cited attributes use existing valid keys `evans2010` / `bardi1997`.
-/

@[expose] public section

set_option linter.style.longFile 2700

namespace OptimizationDynamics.PDE.HamiltonJacobi.WeakKAM

open Set Filter Topology MeasureTheory
open OptimizationDynamics.PDE.HamiltonJacobi

variable {d : ℕ}

/-! ## Section 1: Periodic Quadratic Tonelli Lagrangians & Legendre Hamiltonian -/

/-- A continuous `ℤ^d`-periodic **quadratic Tonelli Lagrangian** `L : ℝ^d × ℝ^d → ℝ`:
satisfies two-sided quadratic velocity bounds, local velocity Lipschitz continuity, and
spatial Lipschitz continuity with quadratic velocity growth. -/
structure IsQuadTonelliLag (L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (c₁ c₂ C₁ C₂ K_x K_v : ℝ) : Prop where
  hc₁ : 0 < c₁
  hc₂ : 0 ≤ c₂
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  hKx : 0 ≤ K_x
  hKv : 0 ≤ K_v
  cont : Continuous (Function.uncurry L)
  per : ∀ v, IsPeriodicZd (fun x ↦ L x v)
  quad_lo : ∀ x v, c₁ * hjNormSq v - C₁ ≤ L x v
  quad_hi : ∀ x v, L x v ≤ c₂ * hjNormSq v + C₂
  lip_x : ∀ x y v, |L x v - L y v| ≤ K_x * (1 + hjNormSq v) * hjNorm (x - y)
  lip_v : ∀ x v w, |L x (v + w) - L x v| ≤ K_v * (1 + hjNorm v + hjNorm w) * hjNorm w

/-- The **Legendre–Fenchel Hamiltonian** `H(x, p) = sup_v (⟨p, v⟩ - L(x, v))`. -/
noncomputable def legendreHam (L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x p : Fin d → ℝ) : ℝ :=
  sSup ((fun v ↦ dotProduct p v - L x v) '' univ)

private theorem bddAbove_legendre {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    (x p : Fin d → ℝ) :
    BddAbove ((fun v ↦ dotProduct p v - L x v) '' univ) := by
  refine ⟨hjNormSq p / (4 * c₁) + C₁, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  dsimp only
  have hcs : dotProduct p v ≤ hjNorm p * hjNorm v :=
    (le_abs_self _).trans (by simpa only [dotProduct] using abs_dotProduct_le_hjNorm p v)
  have hlo := hL.quad_lo x v
  have hsq : 0 ≤ (hjNorm p - 2 * c₁ * hjNorm v) ^ 2 := sq_nonneg _
  have hc₁ : 0 < c₁ := hL.hc₁
  have h1 : hjNorm p * hjNorm v - c₁ * hjNormSq v ≤ hjNormSq p / (4 * c₁) := by
    rw [← hjNorm_sq p, ← hjNorm_sq v]
    have h4 : 0 < 4 * c₁ := by positivity
    rw [le_div_iff₀ h4]; nlinarith only [hsq, hc₁]
  linarith only [hcs, hlo, h1]

/-- Fenchel–Young inequality: `⟨p, v⟩ - L(x, v) ≤ H(x, p)` for all `x, p, v`. -/
theorem fenchel_young_le {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    (x p v : Fin d → ℝ) :
    dotProduct p v - L x v ≤ legendreHam L x p :=
  le_csSup (bddAbove_legendre hL x p) ⟨v, mem_univ v, rfl⟩

/-- `legendreHam L` is `ℤ^d`-periodic in `x`. -/
theorem legendreHam_isPeriodicZd {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    (p : Fin d → ℝ) : IsPeriodicZd (fun x ↦ legendreHam L x p) := fun x m ↦ by
  dsimp only [legendreHam]
  exact congrArg sSup (Set.image_congr fun v _ ↦ by
    have h := hL.per v x m; exact congrArg (dotProduct p v - ·) h)

/-- `legendreHam L` is bounded above by `hjNormSq p / (4 c₁) + C₁` and below by `-C₂`. -/
theorem legendreHam_bounds {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    (x p : Fin d → ℝ) :
    -C₂ ≤ legendreHam L x p ∧ legendreHam L x p ≤ hjNormSq p / (4 * c₁) + C₁ := by
  refine ⟨?_, csSup_le ⟨_, 0, mem_univ _, rfl⟩ ?_⟩
  · have h0 := fenchel_young_le hL x p 0
    have hhi := hL.quad_hi x 0
    simp only [dotProduct_zero, zero_sub, hjNormSq_zero, mul_zero, zero_add] at h0 hhi
    linarith only [h0, hhi]
  · rintro _ ⟨v, _, rfl⟩
    dsimp only
    have hcs : dotProduct p v ≤ hjNorm p * hjNorm v :=
      (le_abs_self _).trans (by simpa only [dotProduct] using abs_dotProduct_le_hjNorm p v)
    have hlo := hL.quad_lo x v
    have hc₁ : 0 < c₁ := hL.hc₁
    have h1 : hjNorm p * hjNorm v - c₁ * hjNormSq v ≤ hjNormSq p / (4 * c₁) := by
      rw [← hjNorm_sq p, ← hjNorm_sq v]
      rw [le_div_iff₀ (by positivity : 0 < 4 * c₁)]
      nlinarith only [sq_nonneg (hjNorm p - 2 * c₁ * hjNorm v), hc₁]
    linarith only [hcs, hlo, h1]

/-- For `hjNorm p ≤ R`, the Legendre supremum is achieved on a uniform ball `hjNorm v ≤ V_R`. -/
private theorem legendreHam_eq_sSup_ball {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {R : ℝ} (hR : 0 ≤ R) {x p : Fin d → ℝ} (hp : hjNorm p ≤ R) :
    let V_R := (R + Real.sqrt (R ^ 2 + 4 * c₁ * (C₁ + C₂))) / (2 * c₁) + 1
    legendreHam L x p =
      sSup ((fun v ↦ dotProduct p v - L x v) '' {v | hjNorm v ≤ V_R}) := by
  intro V_R
  have hc₁ : 0 < c₁ := hL.hc₁
  have hC₁ : 0 ≤ C₁ := hL.hC₁
  have hC₂ : 0 ≤ C₂ := hL.hC₂
  have hVR : 0 ≤ V_R := by dsimp [V_R]; positivity
  have hbdd_all := bddAbove_legendre hL x p
  have hbdd_b : BddAbove ((fun v ↦ dotProduct p v - L x v) '' {v | hjNorm v ≤ V_R}) :=
    hbdd_all.mono (image_mono (subset_univ _))
  refine le_antisymm ?_ (csSup_le_csSup hbdd_all ⟨_, 0, by simp [hVR], rfl⟩
    (image_mono (subset_univ _)))
  refine csSup_le ⟨_, 0, mem_univ _, rfl⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  dsimp only
  by_cases hv : hjNorm v ≤ V_R
  · exact le_csSup hbdd_b ⟨v, hv, rfl⟩
  · push Not at hv
    have h0_le : -C₂ ≤ sSup ((fun v ↦ dotProduct p v - L x v) '' {v | hjNorm v ≤ V_R}) := by
      have h1 := le_csSup hbdd_b ⟨0, by simp [hVR], rfl⟩
      have h2 := hL.quad_hi x 0
      simp only [dotProduct_zero, zero_sub, hjNormSq_zero, mul_zero, zero_add] at h1 h2
      linarith only [h1, h2]
    have hcs : dotProduct p v ≤ hjNorm p * hjNorm v :=
      (le_abs_self _).trans (by simpa only [dotProduct] using abs_dotProduct_le_hjNorm p v)
    have hlo := hL.quad_lo x v
    have hquad_neg : R * hjNorm v - c₁ * hjNorm v ^ 2 + C₁ ≤ -C₂ := by
      have hdisc : (2 * c₁ * hjNorm v - R) ^ 2 > R ^ 2 + 4 * c₁ * (C₁ + C₂) := by
        have hv1 : R + Real.sqrt (R ^ 2 + 4 * c₁ * (C₁ + C₂)) < 2 * c₁ * hjNorm v := by
          dsimp [V_R] at hv
          have := mul_lt_mul_of_pos_left hv (by positivity : 0 < 2 * c₁)
          have hcan : 2 * c₁ * ((R + Real.sqrt (R ^ 2 + 4 * c₁ * (C₁ + C₂))) / (2 * c₁) + 1) =
              R + Real.sqrt (R ^ 2 + 4 * c₁ * (C₁ + C₂)) + 2 * c₁ := by field_simp [hc₁.ne']
          linarith only [this, hcan, hc₁]
        have hgt : Real.sqrt (R ^ 2 + 4 * c₁ * (C₁ + C₂)) < 2 * c₁ * hjNorm v - R := by
          linarith only [hv1]
        have hsq := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at hsq
      nlinarith only [hdisc, hc₁]
    have hpv := mul_le_mul_of_nonneg_right hp (hjNorm_nonneg v)
    rw [← hjNorm_sq v] at hlo
    linarith only [hcs, hlo, hpv, hquad_neg, h0_le]

/-- `legendreHam L` is jointly continuous on `ℝ^d × ℝ^d`. -/
theorem legendreHam_continuous {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v) :
    Continuous (Function.uncurry (legendreHam L)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, p₀⟩
  let R := hjNorm p₀ + 1
  have hR : 0 ≤ R := by have := hjNorm_nonneg p₀; positivity
  let V_R := (R + Real.sqrt (R ^ 2 + 4 * c₁ * (C₁ + C₂))) / (2 * c₁) + 1
  have hc₁ : 0 < c₁ := hL.hc₁
  have hC₁ : 0 ≤ C₁ := hL.hC₁
  have hC₂ : 0 ≤ C₂ := hL.hC₂
  have hVR : 0 ≤ V_R := by dsimp [V_R]; positivity
  let B : Set (Fin d → ℝ) := {v | hjNorm v ≤ V_R}
  have hKx := hL.hKx
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min (1 / (Real.sqrt (d : ℝ) + 1))
    (ε / (2 * (K_x * (1 + V_R ^ 2) + V_R + 1) * (Real.sqrt (d : ℝ) + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
  rcases z with ⟨x, p⟩
  rw [Prod.dist_eq, max_lt_iff] at hz
  have hx_hj : hjNorm (x - x₀) < δ * (Real.sqrt (d : ℝ) + 1) := by
    have h1 := hjNorm_le_sqrt_d_mul_norm (x - x₀)
    have h2 : Real.sqrt (d : ℝ) * ‖x - x₀‖ ≤ (Real.sqrt (d : ℝ) + 1) * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h3 : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hz.1
    nlinarith only [h1, h2, h3, Real.sqrt_nonneg (d : ℝ)]
  have hp_hj : hjNorm (p - p₀) < δ * (Real.sqrt (d : ℝ) + 1) := by
    have h1 := hjNorm_le_sqrt_d_mul_norm (p - p₀)
    have h2 : Real.sqrt (d : ℝ) * ‖p - p₀‖ ≤ (Real.sqrt (d : ℝ) + 1) * ‖p - p₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h3 : ‖p - p₀‖ < δ := by simpa [dist_eq_norm] using hz.2
    nlinarith only [h1, h2, h3, Real.sqrt_nonneg (d : ℝ)]
  have hδ_le1 : δ * (Real.sqrt (d : ℝ) + 1) ≤ 1 := by
    have h1 : δ ≤ 1 / (Real.sqrt (d : ℝ) + 1) := min_le_left _ _
    have hm := (le_div_iff₀ (by positivity : 0 < Real.sqrt (d : ℝ) + 1)).mp h1
    linarith only [hm]
  have hp_R : hjNorm p ≤ R := by
    have htri := hjNorm_add_le (p - p₀) p₀; rw [sub_add_cancel] at htri
    dsimp [R]; linarith only [htri, hp_hj, hδ_le1]
  have hp₀_R : hjNorm p₀ ≤ R := by dsimp [R]; linarith
  have hdiff_le : ∀ {x₁ p₁ x₂ p₂ : Fin d → ℝ},
      hjNorm p₁ ≤ R → hjNorm p₂ ≤ R →
      hjNorm (x₁ - x₂) < δ * (Real.sqrt (d : ℝ) + 1) →
      hjNorm (p₁ - p₂) < δ * (Real.sqrt (d : ℝ) + 1) →
      legendreHam L x₁ p₁ - legendreHam L x₂ p₂ ≤ ε / 2 := by
    intro x₁ p₁ x₂ p₂ hp₁ hp₂ hx₁₂ hp₁₂
    rw [legendreHam_eq_sSup_ball hL hR hp₁, legendreHam_eq_sSup_ball hL hR hp₂]
    have hbdd₂ := (bddAbove_legendre hL x₂ p₂).mono (image_mono (subset_univ B))
    have hle : sSup ((fun v ↦ dotProduct p₁ v - L x₁ v) '' B) ≤
        sSup ((fun v ↦ dotProduct p₂ v - L x₂ v) '' B) + ε / 2 := by
      refine csSup_le ⟨_, 0, by simp [B, hVR], rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      have hsub_v : (dotProduct p₁ v - L x₁ v) - (dotProduct p₂ v - L x₂ v) ≤ ε / 2 := by
        have heq : (dotProduct p₁ v - L x₁ v) - (dotProduct p₂ v - L x₂ v) =
            dotProduct (p₁ - p₂) v + (L x₂ v - L x₁ v) := by
          simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
        rw [heq]
        have hd1 : dotProduct (p₁ - p₂) v ≤ hjNorm (p₁ - p₂) * hjNorm v :=
          (le_abs_self _).trans (by simpa only [dotProduct] using abs_dotProduct_le_hjNorm _ v)
        have hd2 := (le_abs_self _).trans (hL.lip_x x₂ x₁ v)
        rw [hjNorm_sub_comm x₂ x₁] at hd2
        have hv_sq : hjNormSq v ≤ V_R ^ 2 := by
          rw [← hjNorm_sq]; exact pow_le_pow_left₀ (hjNorm_nonneg v) hv 2
        have hm1 : hjNorm (p₁ - p₂) * hjNorm v ≤ (δ * (Real.sqrt (d : ℝ) + 1)) * V_R :=
          mul_le_mul hp₁₂.le hv (hjNorm_nonneg v) (by positivity)
        have hm2 : K_x * (1 + hjNormSq v) * hjNorm (x₁ - x₂) ≤
            K_x * (1 + V_R ^ 2) * (δ * (Real.sqrt (d : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hv_sq]) hKx) hx₁₂.le
            (hjNorm_nonneg _) (by positivity)
        have hδ_ε : (K_x * (1 + V_R ^ 2) + V_R + 1) * (δ * (Real.sqrt (d : ℝ) + 1)) ≤ ε / 2 := by
          have hle2 : δ ≤ ε / (2 * (K_x * (1 + V_R ^ 2) + V_R + 1) * (Real.sqrt (d : ℝ) + 1)) :=
            min_le_right _ _
          have hm := (le_div_iff₀ (by positivity :
            0 < 2 * (K_x * (1 + V_R ^ 2) + V_R + 1) * (Real.sqrt (d : ℝ) + 1))).mp hle2
          linarith only [hm]
        have hnn : 0 ≤ δ * (Real.sqrt (d : ℝ) + 1) := by positivity
        linarith only [hd1, hd2, hm1, hm2, hδ_ε, hnn]
      linarith only [le_csSup hbdd₂ ⟨v, hv, rfl⟩, hsub_v]
    linarith only [hle]
  rw [Real.dist_eq, abs_lt]
  dsimp only [Function.uncurry]
  have h1 : legendreHam L x p - legendreHam L x₀ p₀ ≤ ε / 2 := hdiff_le hp_R hp₀_R hx_hj hp_hj
  have h2 : legendreHam L x₀ p₀ - legendreHam L x p ≤ ε / 2 :=
    hdiff_le hp₀_R hp_R (by rwa [hjNorm_sub_comm]) (by rwa [hjNorm_sub_comm])
  exact ⟨by linarith only [h2, hε], by linarith only [h1, hε]⟩

/-! ## Section 2: Piecewise-`C¹` Curves, Minimal Action Kernel & Lax–Oleinik Semigroup `T_t` -/

/-- A piecewise-`C¹` (bounded-velocity absolutely continuous) curve `γ : [0, t] → ℝ^d` from `y`
to `x`. Closed under exact concatenation and translation. -/
structure PWC1Curve (t : ℝ) (y x : Fin d → ℝ) where
  /-- State curve along the trajectory. -/
  γ : ℝ → (Fin d → ℝ)
  /-- Velocity curve along the trajectory. -/
  v : ℝ → (Fin d → ℝ)
  cont_γ : ContinuousOn γ (Icc 0 t)
  meas_v : AEStronglyMeasurable v (volume.restrict (Icc 0 t))
  bdd_v : ∃ M : ℝ, ∀ s ∈ Icc 0 t, hjNorm (v s) ≤ M
  init : γ 0 = y
  term : γ t = x
  integral_eq : ∀ s ∈ Icc 0 t, γ s = y + ∫ u in Ioc 0 s, v u ∂volume

/-- Constant curve `γ(s) ≡ x` on `[0, 0]`. -/
noncomputable def PWC1Curve.zero (x : Fin d → ℝ) : PWC1Curve 0 x x where
  γ := fun _ ↦ x
  v := fun _ ↦ 0
  cont_γ := continuousOn_const
  meas_v := aestronglyMeasurable_const
  bdd_v := ⟨0, fun _ _ ↦ by simp [hjNorm_zero]⟩
  init := rfl
  term := rfl
  integral_eq := fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0; simp

/-- Straight-line curve `γ(s) = y + (s / t) • (x - y)` on `[0, t]` for `t > 0`. -/
noncomputable def PWC1Curve.line {t : ℝ} (ht : 0 < t) (y x : Fin d → ℝ) : PWC1Curve t y x where
  γ := fun s ↦ y + (s / t) • (x - y)
  v := fun _ ↦ t⁻¹ • (x - y)
  cont_γ := (continuous_const.add ((continuous_id.div_const t).smul continuous_const)).continuousOn
  meas_v := aestronglyMeasurable_const
  bdd_v := ⟨hjNorm (t⁻¹ • (x - y)), fun _ _ ↦ le_rfl⟩
  init := by simp
  term := by simp [div_self ht.ne']
  integral_eq := fun s hs ↦ by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hs.1, smul_smul, div_eq_mul_inv]

/-- Translate a curve by a vector `a : Fin d → ℝ`. -/
noncomputable def PWC1Curve.translate {t : ℝ} {y x : Fin d → ℝ}
    (c : PWC1Curve t y x) (a : Fin d → ℝ) : PWC1Curve t (y + a) (x + a) where
  γ := fun s ↦ c.γ s + a
  v := c.v
  cont_γ := c.cont_γ.add continuousOn_const
  meas_v := c.meas_v
  bdd_v := c.bdd_v
  init := by rw [c.init]
  term := by rw [c.term]
  integral_eq := fun s hs ↦ by rw [c.integral_eq s hs]; abel

/-- Concatenation of `c₁ : PWC1Curve s z y` and `c₂ : PWC1Curve t y x`. -/
noncomputable def PWC1Curve.concat {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {z y x : Fin d → ℝ} (c₁ : PWC1Curve s z y) (c₂ : PWC1Curve t y x) :
    PWC1Curve (s + t) z x where
  γ := fun u ↦ if u ≤ s then c₁.γ u else c₂.γ (u - s)
  v := fun u ↦ if u ≤ s then c₁.v u else c₂.v (u - s)
  cont_γ := by
    refine ContinuousOn.if ?_
      (c₁.cont_γ.mono fun u hu ↦ ⟨hu.1.1, isClosed_Iic.closure_subset_iff.mpr Subset.rfl hu.2⟩)
      (c₂.cont_γ.comp (continuous_id.sub continuous_const).continuousOn
        fun u hu ↦ by
          have hlo : s ≤ u := isClosed_Ici.closure_subset_iff.mpr
            (fun r hr ↦ le_of_lt (not_le.mp hr)) hu.2
          exact ⟨sub_nonneg.mpr hlo, by linarith [hu.1.2]⟩)
    intro u hu
    have h1 : u ∈ frontier (Iic s) := by
      simpa only [show {r : ℝ | r ≤ s} = Iic s from rfl] using hu.2
    have hueq : u = s := le_antisymm
      (isClosed_Iic.closure_subset_iff.mpr Subset.rfl h1.1)
      (isClosed_Ici.closure_subset_iff.mpr (fun r hr ↦ le_of_lt (not_le.mp hr))
        (by have h1' : u ∈ frontier (Iic s)ᶜ := by rwa [frontier_compl]
            exact h1'.1))
    subst hueq; simp only [sub_self, c₁.term, c₂.init]
  meas_v := by
    have hsplit : (volume.restrict (Icc (0 : ℝ) (s + t))) =
        volume.restrict (Icc 0 s) + volume.restrict (Ioc s (s + t)) := by
      rw [← Measure.restrict_union (Iic_disjoint_Ioc le_rfl |>.mono_left Icc_subset_Iic_self)
        measurableSet_Ioc, Icc_union_Ioc_eq_Icc hs (by linarith)]
    rw [hsplit]
    refine AEStronglyMeasurable.add_measure ?_ ?_
    · refine c₁.meas_v.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simp only [hu.2, ↓reduceIte]
    · have hqmp : Measure.QuasiMeasurePreserving (fun u : ℝ ↦ u - s)
          (volume.restrict (Ioc s (s + t))) (volume.restrict (Icc 0 t)) := by
        have hmp := measurePreserving_sub_right volume s
        refine ⟨measurable_sub_const s, Measure.AbsolutelyContinuous.mk fun E hE hz ↦ ?_⟩
        rw [Measure.map_apply (measurable_sub_const s) hE,
          Measure.restrict_apply (hE.preimage (measurable_sub_const s))]
        rw [Measure.restrict_apply hE] at hz
        have hsub : (fun u : ℝ ↦ u - s) ⁻¹' E ∩ Ioc s (s + t) ⊆
            (fun u : ℝ ↦ u - s) ⁻¹' (E ∩ Icc 0 t) :=
          fun u ⟨a, b⟩ ↦ ⟨a, ⟨by linarith [b.1], by linarith [b.2]⟩⟩
        exact measure_mono_null hsub
          ((hmp.measure_preimage (hE.inter measurableSet_Icc).nullMeasurableSet).symm ▸ hz)
      refine (c₂.meas_v.comp_quasiMeasurePreserving hqmp).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simp only [not_le.mpr hu.1, ↓reduceIte]; rfl
  bdd_v := by
    obtain ⟨M₁, hM₁⟩ := c₁.bdd_v
    obtain ⟨M₂, hM₂⟩ := c₂.bdd_v
    refine ⟨max M₁ M₂, fun u hu ↦ ?_⟩
    by_cases hus : u ≤ s
    · simp only [hus, ↓reduceIte]; exact (hM₁ u ⟨hu.1, hus⟩).trans (le_max_left _ _)
    · simp only [hus, ↓reduceIte]
      exact (hM₂ (u - s) ⟨by linarith, by linarith [hu.2]⟩).trans (le_max_right _ _)
  init := by simp [hs, c₁.init]
  term := by
    by_cases ht0 : t = 0
    · subst ht0; simp [c₁.term, c₂.init.symm.trans c₂.term]
    · have hgt : s < s + t := by linarith [lt_of_le_of_ne ht (Ne.symm ht0)]
      simp only [not_le.mpr hgt, ↓reduceIte, add_sub_cancel_left, c₂.term]
  integral_eq := fun u hu ↦ by
    by_cases hus : u ≤ s
    · simp only [hus, ↓reduceIte]
      rw [c₁.integral_eq u ⟨hu.1, hus⟩]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        simp only [hr.2.trans hus, ↓reduceIte]
    · push Not at hus
      simp only [not_le.mpr hus, ↓reduceIte]
      obtain ⟨M₁, hM₁⟩ := c₁.bdd_v
      obtain ⟨M₂, hM₂⟩ := c₂.bdd_v
      have h1_int : IntegrableOn c₁.v (Ioc 0 s) volume :=
        (integrableOn_const (C := M₁) (by exact measure_Ioc_lt_top.ne)).mono'
          (c₁.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              exact (norm_le_hjNorm _).trans (hM₁ r (Ioc_subset_Icc_self hr)))
      have h2_int : IntegrableOn (fun r ↦ c₂.v (r - s)) (Ioc s u) volume := by
        have hqmp : Measure.QuasiMeasurePreserving (fun r : ℝ ↦ r - s)
            (volume.restrict (Ioc s u)) (volume.restrict (Icc 0 t)) := by
          have hmp := measurePreserving_sub_right volume s
          refine ⟨measurable_sub_const s, Measure.AbsolutelyContinuous.mk fun E hE hz ↦ ?_⟩
          rw [Measure.map_apply (measurable_sub_const s) hE,
            Measure.restrict_apply (hE.preimage (measurable_sub_const s))]
          rw [Measure.restrict_apply hE] at hz
          have hsub : (fun r : ℝ ↦ r - s) ⁻¹' E ∩ Ioc s u ⊆
              (fun r : ℝ ↦ r - s) ⁻¹' (E ∩ Icc 0 t) :=
            fun r ⟨a, b⟩ ↦ ⟨a, ⟨by linarith [b.1], by linarith [b.2, hu.2]⟩⟩
          exact measure_mono_null hsub
            ((hmp.measure_preimage (hE.inter measurableSet_Icc).nullMeasurableSet).symm ▸ hz)
        refine (integrableOn_const (C := M₂) (by exact measure_Ioc_lt_top.ne)).mono'
          (c₂.meas_v.comp_quasiMeasurePreserving hqmp) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact (norm_le_hjNorm _).trans (hM₂ (r - s) ⟨by linarith [hr.1], by linarith [hr.2, hu.2]⟩)
      have hunion : Ioc (0 : ℝ) u = Ioc 0 s ∪ Ioc s u :=
        (Ioc_union_Ioc_eq_Ioc hs hus.le).symm
      have hright : ∫ r in Ioc s u, c₂.v (r - s) ∂volume =
          ∫ r in Ioc 0 (u - s), c₂.v r ∂volume := by
        have hsh := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun r ↦ (Ioc s u).indicator (fun q ↦ c₂.v (q - s)) r) s
        have hind : (fun r : ℝ ↦ (Ioc s u).indicator (fun q ↦ c₂.v (q - s)) (r + s)) =
            (Ioc 0 (u - s)).indicator c₂.v := by
          ext r; by_cases hr : r ∈ Ioc 0 (u - s)
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem
              (show r + s ∈ Ioc s u from ⟨by linarith [hr.1], by linarith [hr.2]⟩),
              add_sub_cancel_right]
          · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem
              (show r + s ∉ Ioc s u from fun ⟨a, b⟩ ↦ hr ⟨by linarith, by linarith⟩)]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
          ← hsh, hind]
      have h1_eq : ∫ r in Ioc (0 : ℝ) s, (if r ≤ s then c₁.v r else c₂.v (r - s)) ∂volume =
          ∫ r in Ioc 0 s, c₁.v r ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp only [hr.2, ↓reduceIte]
      have h2_eq : ∫ r in Ioc s u, (if r ≤ s then c₁.v r else c₂.v (r - s)) ∂volume =
          ∫ r in Ioc s u, c₂.v (r - s) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          simp only [not_le.mpr hr.1, ↓reduceIte]
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (h1_int.congr_fun (fun r hr ↦ by simp only [hr.2, ↓reduceIte]) measurableSet_Ioc)
        (h2_int.congr_fun (fun r hr ↦ by simp only [not_le.mpr hr.1, ↓reduceIte])
          measurableSet_Ioc),
        h1_eq, h2_eq, hright, ← add_assoc, ← c₁.integral_eq s ⟨hs, le_rfl⟩, c₁.term,
        c₂.integral_eq (u - s) ⟨by linarith, by linarith [hu.2]⟩]

/-- Action of a curve `c : PWC1Curve t y x` under Lagrangian `L`. -/
noncomputable def curveAction (L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    {t : ℝ} {y x : Fin d → ℝ} (c : PWC1Curve t y x) : ℝ :=
  ∫ s in Ioc 0 t, L (c.γ s) (c.v s) ∂volume

/-- Continuity/integrability of `s ↦ L (c.γ s) (c.v s)` along any `PWC1Curve`. -/
theorem integrable_curveAction {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {t : ℝ} {y x : Fin d → ℝ} (c : PWC1Curve t y x) :
    IntegrableOn (fun s ↦ L (c.γ s) (c.v s)) (Ioc 0 t) volume := by
  obtain ⟨M, hM⟩ := c.bdd_v
  have hmeas : AEStronglyMeasurable (fun s ↦ L (c.γ s) (c.v s)) (volume.restrict (Ioc 0 t)) := by
    have hp : AEStronglyMeasurable (fun s ↦ (c.γ s, c.v s)) (volume.restrict (Ioc 0 t)) :=
      ((c.cont_γ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).prodMk
        (c.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    exact hL.cont.comp_aestronglyMeasurable hp
  let hbound : ℝ := max (c₂ * M ^ 2 + C₂) C₁
  refine (integrableOn_const (C := hbound) (by exact measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hv_sq : hjNormSq (c.v s) ≤ M ^ 2 := by
    rw [← hjNorm_sq]; exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2
  have hhi : L (c.γ s) (c.v s) ≤ hbound := by
    have h1 := hL.quad_hi (c.γ s) (c.v s)
    have h2 : c₂ * hjNormSq (c.v s) ≤ c₂ * M ^ 2 := mul_le_mul_of_nonneg_left hv_sq hL.hc₂
    have h3 : c₂ * M ^ 2 + C₂ ≤ hbound := le_max_left _ _
    linarith only [h1, h2, h3]
  have hlo : -hbound ≤ L (c.γ s) (c.v s) := by
    have h1 := hL.quad_lo (c.γ s) (c.v s)
    have h2 : 0 ≤ c₁ * hjNormSq (c.v s) := mul_nonneg hL.hc₁.le (hjNormSq_nonneg (c.v s))
    have h3 : C₁ ≤ hbound := le_max_right (c₂ * M ^ 2 + C₂) C₁
    linarith only [h1, h2, h3]
  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hlo, hhi⟩

/-- Action lower bound from quadratic coercivity. -/
theorem curveAction_ge {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {t : ℝ} (ht : 0 ≤ t) {y x : Fin d → ℝ} (c : PWC1Curve t y x) :
    c₁ * (∫ s in Ioc 0 t, hjNormSq (c.v s) ∂volume) - C₁ * t ≤ curveAction L c := by
  obtain ⟨M, hM⟩ := c.bdd_v
  have hv_int : IntegrableOn (fun s ↦ hjNormSq (c.v s)) (Ioc 0 t) volume :=
    (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
      ((continuous_hjNormSq.comp_aestronglyMeasurable c.meas_v).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hjNormSq_nonneg _), ← hjNorm_sq]
          exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2)
  have h1 : ∫ s in Ioc 0 t, (c₁ * hjNormSq (c.v s) - C₁) ∂volume ≤ curveAction L c :=
    setIntegral_mono_on ((hv_int.const_mul c₁).sub (integrableOn_const
      (by exact measure_Ioc_lt_top.ne))) (integrable_curveAction hL c) measurableSet_Ioc
      fun s _ ↦ hL.quad_lo _ _
  have h2 : ∫ s in Ioc 0 t, (c₁ * hjNormSq (c.v s) - C₁) ∂volume =
      c₁ * (∫ s in Ioc 0 t, hjNormSq (c.v s) ∂volume) - C₁ * t := by
    rw [integral_sub (hv_int.const_mul c₁) (integrableOn_const (by exact measure_Ioc_lt_top.ne)),
      integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm t C₁]
  linarith only [h1, h2]

/-- Additivity of `curveAction` under `PWC1Curve.concat`. -/
theorem curveAction_concat {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {z y x : Fin d → ℝ}
    (γ₁ : PWC1Curve s z y) (γ₂ : PWC1Curve t y x) :
    curveAction L (γ₁.concat hs ht γ₂) = curveAction L γ₁ + curveAction L γ₂ := by
  have hint := integrable_curveAction hL (γ₁.concat hs ht γ₂)
  have hunion : Ioc (0 : ℝ) (s + t) = Ioc 0 s ∪ Ioc s (s + t) :=
    (Ioc_union_Ioc_eq_Ioc hs (by linarith)).symm
  unfold curveAction
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint.mono_set (Ioc_subset_Ioc_right (by linarith)))
    (hint.mono_set (Ioc_subset_Ioc_left hs))]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      simp only [PWC1Curve.concat, hu.2, ↓reduceIte]
  · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun u ↦ L (γ₂.γ (u - s)) (γ₂.v (u - s)))
      (fun u hu ↦ by simp only [PWC1Curve.concat, not_le.mpr hu.1, ↓reduceIte])]
    have hsh := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u ↦ (Ioc s (s + t)).indicator (fun r ↦ L (γ₂.γ (r - s)) (γ₂.v (r - s))) u) s
    have hind : (fun u : ℝ ↦ (Ioc s (s + t)).indicator
          (fun r ↦ L (γ₂.γ (r - s)) (γ₂.v (r - s))) (u + s)) =
        (Ioc 0 t).indicator (fun u ↦ L (γ₂.γ u) (γ₂.v u)) := by
      ext u; by_cases hu : u ∈ Ioc 0 t
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem
          (show u + s ∈ Ioc s (s + t) from ⟨by linarith [hu.1], by linarith [hu.2]⟩),
          add_sub_cancel_right]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem
          (show u + s ∉ Ioc s (s + t) from fun ⟨a, b⟩ ↦ hu ⟨by linarith, by linarith⟩)]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← hsh, hind]

/-- The **minimal action kernel** `h_t(y, x) = inf { ∫_0^t L(γ, v) | γ : PWC1Curve t y x }`. -/
noncomputable def minAction (L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (t : ℝ) (y x : Fin d → ℝ) : ℝ :=
  sInf (curveAction L '' (univ : Set (PWC1Curve t y x)))

/-- The **continuous-time Lax–Oleinik semigroup** on `ℝ^d`:
`(T_t u)(x) = inf_y (u(y) + minAction L t y x)` for `t > 0`, and `T_0 u = u`. -/
noncomputable def laxOleinik (L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (t : ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  if t ≤ 0 then u x
  else sInf (range fun y : Fin d → ℝ ↦ u y + minAction L t y x)

theorem bddBelow_minAction {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {t : ℝ} (ht : 0 ≤ t) (y x : Fin d → ℝ) :
    BddBelow (curveAction L '' (univ : Set (PWC1Curve t y x))) :=
  ⟨-C₁ * t, by
    rintro _ ⟨c, _, rfl⟩
    have hge := curveAction_ge hL ht c
    have hnn : 0 ≤ ∫ s in Ioc 0 t, hjNormSq (c.v s) ∂volume :=
      integral_nonneg fun _ ↦ hjNormSq_nonneg _
    linarith [mul_nonneg hL.hc₁.le hnn]⟩

/-- Elementary Jensen lower bound: `c₁ * hjNormSq (x - y) / t - C₁ * t ≤ minAction L t y x`. -/
theorem minAction_ge_quad {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {t : ℝ} (ht : 0 < t) (y x : Fin d → ℝ) :
    c₁ * hjNormSq (x - y) / t - C₁ * t ≤ minAction L t y x := by
  refine le_csInf ⟨_, PWC1Curve.line ht y x, mem_univ _, rfl⟩ ?_
  rintro _ ⟨c, _, rfl⟩
  have hge := curveAction_ge hL ht.le c
  obtain ⟨M, hM⟩ := c.bdd_v
  have hv_int : IntegrableOn c.v (Ioc 0 t) volume :=
    (integrableOn_const (C := M) (by exact measure_Ioc_lt_top.ne)).mono'
      (c.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (norm_le_hjNorm _).trans (hM s (Ioc_subset_Icc_self hs)))
  have hv_sq_int : IntegrableOn (fun s ↦ hjNormSq (c.v s)) (Ioc 0 t) volume :=
    (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
      ((continuous_hjNormSq.comp_aestronglyMeasurable c.meas_v).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hjNormSq_nonneg _), ← hjNorm_sq]
          exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2)
  have hdiff : x - y = ∫ s in Ioc 0 t, c.v s ∂volume := by
    have h := c.integral_eq t ⟨ht.le, le_rfl⟩; rw [c.term] at h
    exact (eq_sub_of_add_eq' h.symm).symm
  -- Cauchy–Schwarz in `L²([0, t])`: `hjNormSq (∫ v) ≤ t * ∫ hjNormSq v`.
  have hjensen : hjNormSq (x - y) / t ≤ ∫ s in Ioc 0 t, hjNormSq (c.v s) ∂volume := by
    rw [div_le_iff₀ ht, hdiff]
    have hcoord : ∀ i : Fin d, ((∫ s in Ioc 0 t, c.v s ∂volume) i) ^ 2 ≤
        t * ∫ s in Ioc 0 t, (c.v s i) ^ 2 ∂volume := fun i ↦ by
      have hi_eq : (∫ s in Ioc 0 t, c.v s ∂volume) i = ∫ s in Ioc 0 t, c.v s i ∂volume :=
        ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hv_int).symm
      rw [hi_eq]
      let a := (∫ s in Ioc 0 t, c.v s i ∂volume) / t
      have hi_int : Integrable (fun s ↦ c.v s i) (volume.restrict (Ioc 0 t)) :=
        (ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hv_int
      have hi2_int : Integrable (fun s ↦ (c.v s i) ^ 2) (volume.restrict (Ioc 0 t)) :=
        (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
          (((continuous_apply i).pow 2).comp_aestronglyMeasurable
            (c.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 := (abs_le_norm_pi (c.v s) i).trans
                ((norm_le_hjNorm _).trans (hM s (Ioc_subset_Icc_self hs)))
              exact (sq_abs (c.v s i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h1 2))
      have hnn : 0 ≤ ∫ s in Ioc 0 t, (c.v s i - a) ^ 2 ∂volume :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ s in Ioc 0 t, (c.v s i - a) ^ 2 ∂volume =
          (∫ s in Ioc 0 t, (c.v s i) ^ 2 ∂volume) - 2 * a * (∫ s in Ioc 0 t, c.v s i ∂volume) +
            a ^ 2 * t := by
        have hf : (fun s ↦ (c.v s i - a) ^ 2) =
            fun s ↦ (c.v s i) ^ 2 - (2 * a) * c.v s i + a ^ 2 := funext fun _ ↦ by ring
        have hsub_int : Integrable (fun s ↦ (c.v s i) ^ 2 - (2 * a) * c.v s i)
            (volume.restrict (Ioc 0 t)) := hi2_int.sub (hi_int.const_mul (2 * a))
        rw [hf, integral_add hsub_int (integrableOn_const (by exact measure_Ioc_lt_top.ne)),
          integral_sub hi2_int (hi_int.const_mul (2 * a)),
          integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht.le, smul_eq_mul, mul_comm t (a ^ 2)]
      rw [hexp] at hnn
      have hmul := mul_le_mul_of_nonneg_left hnn ht.le
      have hsimp : t * (-2 * a * (∫ s in Ioc 0 t, c.v s i ∂volume) + a ^ 2 * t) =
          -(∫ s in Ioc 0 t, c.v s i ∂volume) ^ 2 := by
        dsimp only [a]; field_simp [ht.ne']; ring
      linarith only [hmul, hsimp]
    calc hjNormSq (∫ s in Ioc 0 t, c.v s ∂volume)
        = ∑ i : Fin d, ((∫ s in Ioc 0 t, c.v s ∂volume) i) ^ 2 := rfl
      _ ≤ ∑ i : Fin d, (t * ∫ s in Ioc 0 t, (c.v s i) ^ 2 ∂volume) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = t * ∑ i : Fin d, ∫ s in Ioc 0 t, (c.v s i) ^ 2 ∂volume := by rw [← Finset.mul_sum]
      _ = t * ∫ s in Ioc 0 t, hjNormSq (c.v s) ∂volume := by
          congr 1; exact (integral_finsetSum _ fun i _ ↦
            (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
              (((continuous_apply i).pow 2).comp_aestronglyMeasurable
                (c.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  have h1 := (abs_le_norm_pi (c.v s) i).trans
                    ((norm_le_hjNorm _).trans (hM s (Ioc_subset_Icc_self hs)))
                  exact (sq_abs (c.v s i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h1 2))
            ).symm
      _ = (∫ s in Ioc 0 t, hjNormSq (c.v s) ∂volume) * t := mul_comm _ _
  have hm := mul_le_mul_of_nonneg_left hjensen hL.hc₁.le
  rw [mul_div_assoc'] at hm
  linarith only [hge, hm]

/-- Straight-line upper bound: `minAction L t y x ≤ c₂ * hjNormSq (x - y) / t + C₂ * t`. -/
theorem minAction_le_quad {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {t : ℝ} (ht : 0 < t) (y x : Fin d → ℝ) :
    minAction L t y x ≤ c₂ * hjNormSq (x - y) / t + C₂ * t := by
  have h1 := csInf_le (bddBelow_minAction hL ht.le y x) ⟨PWC1Curve.line ht y x, mem_univ _, rfl⟩
  have h2 : curveAction L (PWC1Curve.line ht y x) ≤ c₂ * hjNormSq (x - y) / t + C₂ * t := by
    have hpt : ∀ s ∈ Ioc (0 : ℝ) t,
        L ((PWC1Curve.line ht y x).γ s) ((PWC1Curve.line ht y x).v s) ≤
          c₂ * (hjNormSq (x - y) / t ^ 2) + C₂ := fun s _ ↦ by
      have hv : hjNormSq ((PWC1Curve.line ht y x).v s) = hjNormSq (x - y) / t ^ 2 := by
        dsimp only [PWC1Curve.line]
        rw [← hjNorm_sq, hjNorm_smul, abs_of_pos (inv_pos.mpr ht), mul_pow, hjNorm_sq]; ring
      exact (hL.quad_hi _ _).trans_eq (by rw [hv])
    have hm := setIntegral_mono_on (integrable_curveAction hL (PWC1Curve.line ht y x))
      (integrableOn_const (by exact measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht.le, smul_eq_mul] at hm
    exact hm.trans_eq (by field_simp [ht.ne'])
  exact h1.trans h2

/-- Diagonal `ℤ^d`-periodicity: `minAction L t (y + m) (x + m) = minAction L t y x`. -/
theorem minAction_per_diag {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {t : ℝ} (ht : 0 ≤ t) (y x : Fin d → ℝ) (m : Fin d → ℤ) :
    minAction L t (y + fun i ↦ (m i : ℝ)) (x + fun i ↦ (m i : ℝ)) = minAction L t y x := by
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : ∀ a b : Fin d → ℝ, minAction L 0 a b = if a = b then 0 else sInf ∅ := by
      intro a b; by_cases hab : a = b
      · subst hab; unfold minAction
        have heq : curveAction L '' (univ : Set (PWC1Curve 0 a a)) = {0} := by
          ext r; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
          exact ⟨fun ⟨c, hc⟩ ↦ by rw [← hc]; simp [curveAction],
            fun hr ↦ ⟨PWC1Curve.zero a, by simp [curveAction, hr]⟩⟩
        rw [heq, csInf_singleton, ite_eq_left rfl]
      · unfold minAction
        have heq : curveAction L '' (univ : Set (PWC1Curve 0 a b)) = ∅ := by
          ext r; simp only [mem_image, mem_univ, true_and, mem_empty_iff_false, iff_false]
          rintro ⟨c, _⟩; exact hab (c.init.symm.trans c.term)
        rw [heq, ite_eq_right hab]
    rw [h0, h0]; simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hle : ∀ (a b : Fin d → ℝ) (k : Fin d → ℤ),
        minAction L t (a + fun i ↦ (k i : ℝ)) (b + fun i ↦ (k i : ℝ)) ≤ minAction L t a b := by
      intro a b k
      refine le_csInf ⟨_, PWC1Curve.line ht_pos a b, mem_univ _, rfl⟩ ?_
      rintro _ ⟨c, _, rfl⟩
      have hact : curveAction L (c.translate (fun i ↦ (k i : ℝ))) = curveAction L c :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hL.per (c.v s) (c.γ s) k
      exact (csInf_le (bddBelow_minAction hL ht _ _)
        ⟨c.translate (fun i ↦ (k i : ℝ)), mem_univ _, rfl⟩).trans_eq hact
    refine le_antisymm (hle y x m) ?_
    have h2 := hle (y + fun i ↦ (m i : ℝ)) (x + fun i ↦ (m i : ℝ)) (-m)
    have hy : (y + fun i ↦ (m i : ℝ)) + (fun i ↦ ((-m) i : ℝ)) = y := by funext i; simp
    have hx : (x + fun i ↦ (m i : ℝ)) + (fun i ↦ ((-m) i : ℝ)) = x := by funext i; simp
    rwa [hy, hx] at h2

/-- Triangle inequality for `minAction`: `minAction L (s + t) z x ≤ minAction L s z y +
minAction L t y x`. -/
theorem minAction_add_le {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z y x : Fin d → ℝ) :
    minAction L (s + t) z x ≤ minAction L s z y + minAction L t y x := by
  have h1 : ∀ c₁' : PWC1Curve s z y, ∀ c₂' : PWC1Curve t y x,
      minAction L (s + t) z x ≤ curveAction L c₁' + curveAction L c₂' := fun c₁' c₂' ↦
    (csInf_le (bddBelow_minAction hL (by linarith) z x)
      ⟨c₁'.concat hs.le ht.le c₂', mem_univ _, rfl⟩).trans_eq
      (curveAction_concat hL hs.le ht.le c₁' c₂')
  have h2 : ∀ c₁' : PWC1Curve s z y,
      minAction L (s + t) z x - curveAction L c₁' ≤ minAction L t y x := fun c₁' ↦
    le_csInf ⟨_, PWC1Curve.line ht y x, mem_univ _, rfl⟩ (by
      rintro _ ⟨c₂', _, rfl⟩; linarith only [h1 c₁' c₂'])
  have h3 : minAction L (s + t) z x - minAction L t y x ≤ minAction L s z y :=
    le_csInf ⟨_, PWC1Curve.line hs z y, mem_univ _, rfl⟩ (by
      rintro _ ⟨c₁', _, rfl⟩; linarith only [h2 c₁'])
  linarith only [h3]

/-- **Subadditivity of `laxOleinik`:** `T_{s+t} u x ≤ T_t (T_s u) x` (and equality!). -/
theorem bddBelow_laxOleinik {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hu_bdd : ∀ y, |u y| ≤ B_u)
    {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    BddBelow (range fun y : Fin d → ℝ ↦ u y + minAction L t y x) :=
  ⟨-B_u - C₁ * t, by
    rintro _ ⟨y, rfl⟩
    have h1 := (abs_le.mp (hu_bdd y)).1
    have h2 := minAction_ge_quad hL ht y x
    have hnn : 0 ≤ c₁ * hjNormSq (x - y) / t :=
      div_nonneg (mul_nonneg hL.hc₁.le (hjNormSq_nonneg _)) ht.le
    linarith only [h1, h2, hnn]⟩

/-- **Periodicity preservation:** `T_t u` is `ℤ^d`-periodic whenever `u` is. -/
theorem laxOleinik_isPeriodicZd {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} (hu_per : IsPeriodicZd u) (t : ℝ) :
    IsPeriodicZd (laxOleinik L t u) := fun x m ↦ by
  unfold laxOleinik
  split_ifs with ht
  · exact hu_per x m
  · push Not at ht
    have hrange : range (fun y : Fin d → ℝ ↦ u y + minAction L t y (x + fun i ↦ (m i : ℝ))) =
        range (fun y : Fin d → ℝ ↦ u y + minAction L t y x) := by
      ext r; constructor
      · rintro ⟨y, rfl⟩
        refine ⟨y - fun i ↦ (m i : ℝ), ?_⟩
        dsimp only
        have hper := minAction_per_diag hL ht.le (y - fun i ↦ (m i : ℝ)) x m
        have heq : (y - fun i ↦ (m i : ℝ)) + (fun i ↦ (m i : ℝ)) = y := by funext i; simp
        rw [heq] at hper
        have hu_eq : u (y - fun i ↦ (m i : ℝ)) = u y := by
          have := hu_per (y - fun i ↦ (m i : ℝ)) m; rw [heq] at this; exact this.symm
        rw [hper, hu_eq]
      · rintro ⟨y, rfl⟩
        refine ⟨y + fun i ↦ (m i : ℝ), ?_⟩
        dsimp only
        rw [hu_per y m, minAction_per_diag hL ht.le y x m]
    rw [hrange]

/-- **Monotonicity:** `u ≤ v → T_t u ≤ T_t v`. -/
theorem laxOleinik_mono {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u v : (Fin d → ℝ) → ℝ} {B_u B_v : ℝ}
    (hu_bdd : ∀ y, |u y| ≤ B_u) (_hv_bdd : ∀ y, |v y| ≤ B_v)
    (hle : ∀ y, u y ≤ v y) (t : ℝ) (x : Fin d → ℝ) :
    laxOleinik L t u x ≤ laxOleinik L t v x := by
  unfold laxOleinik
  split_ifs with ht
  · exact hle x
  · push Not at ht
    refine le_csInf ⟨_, x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact (csInf_le (bddBelow_laxOleinik hL hu_bdd ht x) ⟨y, rfl⟩).trans (by linarith [hle y])

/-- **Constant equivariance:** `T_t (u + a) = T_t u + a`. -/
theorem laxOleinik_add_const {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hu_bdd : ∀ y, |u y| ≤ B_u)
    (a t : ℝ) (x : Fin d → ℝ) :
    laxOleinik L t (fun y ↦ u y + a) x = laxOleinik L t u x + a := by
  unfold laxOleinik
  split_ifs with ht
  · rfl
  · push Not at ht
    have hbdd := bddBelow_laxOleinik hL hu_bdd ht x
    have hbdd_a : BddBelow (range fun y ↦ (u y + a) + minAction L t y x) := by
      have : ∀ y, |u y + a| ≤ B_u + |a| := fun y ↦
        (abs_add_le _ _).trans (add_le_add (hu_bdd y) le_rfl)
      exact bddBelow_laxOleinik hL this ht x
    refine le_antisymm ?_ ?_
    · have h1 : sInf (range fun y ↦ (u y + a) + minAction L t y x) - a ≤
          sInf (range fun y ↦ u y + minAction L t y x) := by
        refine le_csInf ⟨_, x, rfl⟩ ?_
        rintro _ ⟨y, rfl⟩
        linarith [csInf_le hbdd_a ⟨y, rfl⟩]
      linarith only [h1]
    · refine le_csInf ⟨_, x, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      linarith [csInf_le hbdd ⟨y, rfl⟩]

/-- **`L^∞` non-expansiveness:** if `|u y - v y| ≤ M` everywhere, then
`|T_t u x - T_t v x| ≤ M`. -/
theorem laxOleinik_nonexpansive {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u v : (Fin d → ℝ) → ℝ} {B_u B_v M : ℝ}
    (hu_bdd : ∀ y, |u y| ≤ B_u) (hv_bdd : ∀ y, |v y| ≤ B_v)
    (hdiff : ∀ y, |u y - v y| ≤ M) (t : ℝ) (x : Fin d → ℝ) :
    |laxOleinik L t u x - laxOleinik L t v x| ≤ M := by
  have h1 : laxOleinik L t u x ≤ laxOleinik L t v x + M := by
    rw [← laxOleinik_add_const hL hv_bdd M t x]
    exact laxOleinik_mono hL hu_bdd
      (fun y ↦ (abs_add_le _ _).trans (add_le_add (hv_bdd y) le_rfl))
      (fun y ↦ by linarith [(abs_le.mp (hdiff y)).2]) t x
  have h2 : laxOleinik L t v x ≤ laxOleinik L t u x + M := by
    rw [← laxOleinik_add_const hL hu_bdd M t x]
    exact laxOleinik_mono hL hv_bdd
      (fun y ↦ (abs_add_le _ _).trans (add_le_add (hu_bdd y) le_rfl))
      (fun y ↦ by linarith [(abs_le.mp (hdiff y)).1]) t x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `L^∞` bound on `T_t u` for any bounded `u`. -/
theorem laxOleinik_bdd {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hu_bdd : ∀ y, |u y| ≤ B_u)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℝ) :
    |laxOleinik L t u x| ≤ B_u + max C₁ C₂ * t := by
  unfold laxOleinik
  split_ifs with h0
  · have hC : 0 ≤ max C₁ C₂ := hL.hC₁.trans (le_max_left C₁ C₂)
    exact (hu_bdd x).trans (le_add_of_nonneg_right (mul_nonneg hC ht))
  · push Not at h0
    refine abs_le.mpr ⟨?_, ?_⟩
    · refine le_csInf ⟨_, x, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      dsimp only
      have h1 := (abs_le.mp (hu_bdd y)).1
      have h2 := minAction_ge_quad hL h0 y x
      have hnn : 0 ≤ c₁ * hjNormSq (x - y) / t :=
        div_nonneg (mul_nonneg hL.hc₁.le (hjNormSq_nonneg _)) h0.le
      linarith [mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) ht]
    · have h1 := csInf_le (bddBelow_laxOleinik hL hu_bdd h0 x) ⟨x, rfl⟩
      have h2 := minAction_le_quad hL h0 x x
      rw [sub_self, hjNormSq_zero, mul_zero, zero_div, zero_add] at h2
      linarith [(abs_le.mp (hu_bdd x)).2, mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) ht]

/-- **Exact Semigroup Property (Bellman Principle):**
`T_{s + t} u x = T_t (T_s u) x` for all `s, t ≥ 0` and all bounded `u`.
Adapted from [fathi2008]; differs from the cited statement in formalization scope. -/
@[main_result, cite fathi2008 "Section 3.3, Lax-Oleinik semigroup property" (relation := adapted)]
theorem laxOleinik_semigroup {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hu_bdd : ∀ y, |u y| ≤ B_u)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Fin d → ℝ) :
    laxOleinik L (s + t) u x = laxOleinik L t (laxOleinik L s u) x := by
  by_cases hs0 : s = 0
  · subst hs0; simp [laxOleinik]
  by_cases ht0 : t = 0
  · subst ht0; simp [laxOleinik]
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hst_pos : 0 < s + t := add_pos hs_pos ht_pos
  have hTs_bdd : ∀ y, |laxOleinik L s u y| ≤ B_u + max C₁ C₂ * s :=
    fun y ↦ laxOleinik_bdd hL hu_bdd hs y
  rw [show laxOleinik L (s + t) u x = sInf (range fun z ↦ u z + minAction L (s + t) z x) by
        unfold laxOleinik; rw [ite_eq_right (not_le.mpr hst_pos)],
      show laxOleinik L t (laxOleinik L s u) x =
          sInf (range fun y ↦ laxOleinik L s u y + minAction L t y x) by
        unfold laxOleinik; rw [ite_eq_right (not_le.mpr ht_pos)]]
  refine le_antisymm ?_ ?_
  · -- `T_{s+t} u x ≤ T_t (T_s u) x` via `minAction_add_le`.
    refine le_csInf ⟨_, x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    have h1 : sInf (range fun z ↦ u z + minAction L (s + t) z x) - minAction L t y x ≤
        laxOleinik L s u y := by
      unfold laxOleinik; rw [ite_eq_right (not_le.mpr hs_pos)]
      refine le_csInf ⟨_, y, rfl⟩ ?_
      rintro _ ⟨z, rfl⟩
      have hle := csInf_le (bddBelow_laxOleinik hL hu_bdd hst_pos x) ⟨z, rfl⟩
      linarith only [hle, minAction_add_le hL hs_pos ht_pos z y x]
    linarith only [h1]
  · -- `T_t (T_s u) x ≤ T_{s+t} u x` by splitting every `γ : PWC1Curve (s + t) z x` at `y = γ s`.
    refine le_csInf ⟨_, x, rfl⟩ ?_
    rintro _ ⟨z, rfl⟩
    have hle_cur : ∀ c : PWC1Curve (s + t) z x,
        sInf (range fun y ↦ laxOleinik L s u y + minAction L t y x) ≤ u z + curveAction L c := by
      intro c
      let y := c.γ s
      obtain ⟨M, hM⟩ := c.bdd_v
      let c₁' : PWC1Curve s z y :=
        { γ := c.γ, v := c.v
          cont_γ := c.cont_γ.mono (Icc_subset_Icc_right (by linarith))
          meas_v := c.meas_v.mono_measure
            (Measure.restrict_mono (Icc_subset_Icc_right (by linarith)) le_rfl)
          bdd_v := ⟨M, fun r hr ↦ hM r ⟨hr.1, hr.2.trans (by linarith)⟩⟩
          init := c.init, term := rfl
          integral_eq := fun r hr ↦ c.integral_eq r ⟨hr.1, hr.2.trans (by linarith)⟩ }
      have hqmp : Measure.QuasiMeasurePreserving (fun r : ℝ ↦ r + s)
          (volume.restrict (Icc 0 t)) (volume.restrict (Icc 0 (s + t))) := by
        have hmp := measurePreserving_add_right volume s
        refine ⟨measurable_add_const s, Measure.AbsolutelyContinuous.mk fun E hE hz ↦ ?_⟩
        rw [Measure.map_apply (measurable_add_const s) hE,
          Measure.restrict_apply (hE.preimage (measurable_add_const s))]
        rw [Measure.restrict_apply hE] at hz
        have hsub : (fun r : ℝ ↦ r + s) ⁻¹' E ∩ Icc 0 t ⊆
            (fun r : ℝ ↦ r + s) ⁻¹' (E ∩ Icc 0 (s + t)) :=
          fun r ⟨a, b⟩ ↦ ⟨a, ⟨by linarith [b.1], by linarith [b.2]⟩⟩
        exact measure_mono_null hsub
          ((hmp.measure_preimage (hE.inter measurableSet_Icc).nullMeasurableSet).symm ▸ hz)
      let c₂' : PWC1Curve t y x :=
        { γ := fun r ↦ c.γ (r + s), v := fun r ↦ c.v (r + s)
          cont_γ := c.cont_γ.comp (continuous_id.add continuous_const).continuousOn
            fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
          meas_v := c.meas_v.comp_quasiMeasurePreserving hqmp
          bdd_v := ⟨M, fun r hr ↦ hM (r + s) ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
          init := by simp [y]
          term := (congrArg c.γ (add_comm t s)).trans c.term
          integral_eq := fun r hr ↦ by
            have h1 := c.integral_eq (r + s) ⟨by linarith [hr.1], by linarith [hr.2]⟩
            have h2 := c.integral_eq s ⟨hs_pos.le, by linarith⟩
            have hM_int : ∀ b : ℝ, b ≤ s + t → IntegrableOn c.v (Ioc 0 b) volume := fun b hb ↦
              (integrableOn_const (C := M) (by exact measure_Ioc_lt_top.ne)).mono'
                (c.meas_v.mono_measure (Measure.restrict_mono
                  (show Ioc 0 b ⊆ Icc 0 (s + t) from fun q hq ↦ ⟨hq.1.le, hq.2.trans hb⟩) le_rfl))
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
                    exact (norm_le_hjNorm _).trans (hM q ⟨hq.1.le, hq.2.trans hb⟩))
            have hunion : Ioc (0 : ℝ) (r + s) = Ioc 0 s ∪ Ioc s (r + s) :=
              (Ioc_union_Ioc_eq_Ioc hs_pos.le (by linarith [hr.1])).symm
            have hchg : ∫ q in Ioc s (r + s), c.v q ∂volume =
                ∫ q in Ioc 0 r, c.v (q + s) ∂volume := by
              have hsh := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
                (fun q ↦ (Ioc s (r + s)).indicator c.v q) s
              have hind : (fun q : ℝ ↦ (Ioc s (r + s)).indicator c.v (q + s)) =
                  (Ioc 0 r).indicator (fun q ↦ c.v (q + s)) := by
                ext q; by_cases hq : q ∈ Ioc 0 r
                · rw [Set.indicator_of_mem hq, Set.indicator_of_mem
                    (show q + s ∈ Ioc s (r + s) from ⟨by linarith [hq.1], by linarith [hq.2]⟩)]
                · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem
                    (show q + s ∉ Ioc s (r + s) from fun ⟨a, b⟩ ↦ hq ⟨by linarith, by linarith⟩)]
              rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
                ← hsh, hind]
            rw [h1, hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hM_int s (by linarith))
              ((hM_int (r + s) (by linarith [hr.2])).mono_set (Ioc_subset_Ioc_left hs_pos.le)),
              hchg, ← add_assoc, ← h2] }
      have hact : curveAction L c = curveAction L c₁' + curveAction L c₂' := by
        have hint := integrable_curveAction hL c
        have hunion : Ioc (0 : ℝ) (s + t) = Ioc 0 s ∪ Ioc s (s + t) :=
          (Ioc_union_Ioc_eq_Ioc hs_pos.le (by linarith)).symm
        unfold curveAction
        rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint.mono_set (Ioc_subset_Ioc_right (by linarith)))
          (hint.mono_set (Ioc_subset_Ioc_left hs_pos.le))]
        congr 1
        have hsh := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun q ↦ (Ioc s (s + t)).indicator (fun r ↦ L (c.γ r) (c.v r)) q) s
        have hind : (fun q : ℝ ↦ (Ioc s (s + t)).indicator (fun r ↦ L (c.γ r) (c.v r)) (q + s)) =
            (Ioc 0 t).indicator (fun q ↦ L (c.γ (q + s)) (c.v (q + s))) := by
          ext q; by_cases hq : q ∈ Ioc 0 t
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem
              (show q + s ∈ Ioc s (s + t) from ⟨by linarith [hq.1], by linarith [hq.2]⟩)]
          · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem
              (show q + s ∉ Ioc s (s + t) from fun ⟨a, b⟩ ↦ hq ⟨by linarith, by linarith⟩)]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
          ← hsh, hind]
      have hle1 : laxOleinik L s u y ≤ u z + curveAction L c₁' := by
        unfold laxOleinik; rw [ite_eq_right (not_le.mpr hs_pos)]
        exact (csInf_le (bddBelow_laxOleinik hL hu_bdd hs_pos y) ⟨z, rfl⟩).trans
          (add_le_add le_rfl (csInf_le (bddBelow_minAction hL hs_pos.le z y)
            ⟨c₁', mem_univ _, rfl⟩))
      have hle2 : minAction L t y x ≤ curveAction L c₂' :=
        csInf_le (bddBelow_minAction hL ht_pos.le y x) ⟨c₂', mem_univ _, rfl⟩
      have hle3 : sInf (range fun y ↦ laxOleinik L s u y + minAction L t y x) ≤
          laxOleinik L s u y + minAction L t y x :=
        csInf_le (bddBelow_laxOleinik hL hTs_bdd ht_pos x) ⟨y, rfl⟩
      linarith only [hle1, hle2, hle3, hact]
    have hinf : sInf (range fun y ↦ laxOleinik L s u y + minAction L t y x) - u z ≤
        minAction L (s + t) z x :=
      le_csInf ⟨_, PWC1Curve.line hst_pos z x, mem_univ _, rfl⟩ (by
        rintro _ ⟨c, _, rfl⟩; linarith only [hle_cur c])
    linarith only [hinf]

/-! ## Section 3: Uniform Lipschitz Regularization of `T_t u` (`t ≥ 1`) -/

/-- **Endpoint-Perturbation Lipschitz Bound for `minAction L 1`:**
for any quadratic Tonelli Lagrangian `L`, there is a universal constant `K_lip ≥ 0` such that
whenever `c : PWC1Curve 1 y x₁` has energy `∫₀¹ hjNormSq (c.v) ≤ E₀` and `hjNorm (x₂ - x₁) ≤ 1`,
shifting `c` by `s • (x₂ - x₁)` changes its action by at most `K_lip * hjNorm (x₂ - x₁)`. -/
private theorem minAction_one_lip_of_energy {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    {y x₁ x₂ : Fin d → ℝ} (c : PWC1Curve 1 y x₁)
    (hE : ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume ≤ E₀)
    (hw : hjNorm (x₂ - x₁) ≤ 1) :
    minAction L 1 y x₂ ≤ curveAction L c +
      (K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)) * hjNorm (x₂ - x₁) := by
  let w := x₂ - x₁
  obtain ⟨M, hM⟩ := c.bdd_v
  let c' : PWC1Curve 1 y x₂ :=
    { γ := fun s ↦ c.γ s + s • w
      v := fun s ↦ c.v s + w
      cont_γ := c.cont_γ.add (continuous_id.smul continuous_const).continuousOn
      meas_v := c.meas_v.add aestronglyMeasurable_const
      bdd_v := ⟨M + hjNorm w, fun s hs ↦ (hjNorm_add_le _ _).trans (add_le_add (hM s hs) le_rfl)⟩
      init := by simp [c.init]
      term := by simp [c.term, w]
      integral_eq := fun s hs ↦ by
        have hv_int : IntegrableOn c.v (Ioc 0 s) volume :=
          (integrableOn_const (C := M) (by exact measure_Ioc_lt_top.ne)).mono'
            (c.meas_v.mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc_right hs.2)) le_rfl))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                exact (norm_le_hjNorm _).trans (hM r ⟨hr.1.le, hr.2.trans hs.2⟩))
        rw [integral_add hv_int (integrableOn_const (by exact measure_Ioc_lt_top.ne)),
          setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hs.1, c.integral_eq s ⟨hs.1, hs.2⟩]
        abel }
  have hle : minAction L 1 y x₂ ≤ curveAction L c' :=
    csInf_le (bddBelow_minAction hL zero_le_one y x₂) ⟨c', mem_univ _, rfl⟩
  have hsq_int : IntegrableOn (fun s ↦ hjNormSq (c.v s)) (Ioc 0 1) volume :=
    (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
      ((continuous_hjNormSq.comp_aestronglyMeasurable c.meas_v).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hjNormSq_nonneg _), ← hjNorm_sq]
          exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2)
  have hnorm_int : IntegrableOn (fun s ↦ hjNorm (c.v s)) (Ioc 0 1) volume :=
    (integrableOn_const (C := M) (by exact measure_Ioc_lt_top.ne)).mono'
      ((continuous_hjNorm.comp_aestronglyMeasurable c.meas_v).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hjNorm_nonneg _)]
          exact hM s (Ioc_subset_Icc_self hs))
  have hnorm_bd : ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume ≤ Real.sqrt E₀ := by
    by_cases hE0 : E₀ = 0
    · subst hE0
      have h0 := integral_nonneg (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (f := fun s ↦ hjNormSq (c.v s)) (fun _ ↦ hjNormSq_nonneg _)
      have heq0 : ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume = 0 := le_antisymm hE h0
      have hpt : ∀ s : ℝ, hjNorm (c.v s) ≤ hjNormSq (c.v s) + 1 := fun s ↦ by
        rw [← hjNorm_sq]; nlinarith [sq_nonneg (hjNorm (c.v s) - 1)]
      -- Use Cauchy–Schwarz with arbitrary `ε > 0`.
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hq : ∀ s : ℝ, hjNorm (c.v s) ≤ hjNormSq (c.v s) / (4 * ε) + ε := fun s ↦ by
        rw [← hjNorm_sq]
        have h4 : 0 < 4 * ε := by positivity
        have hsq' : 4 * ε * hjNorm (c.v s) ≤ hjNorm (c.v s) ^ 2 + 4 * ε ^ 2 := by
          nlinarith [sq_nonneg (hjNorm (c.v s) - 2 * ε)]
        have hdiv : hjNorm (c.v s) - ε ≤ hjNorm (c.v s) ^ 2 / (4 * ε) :=
          (le_div_iff₀ h4).mpr (by linarith only [hsq'])
        linarith only [hdiv]
      have hsq_d : Integrable (fun s ↦ hjNormSq (c.v s) / (4 * ε)) (volume.restrict (Ioc 0 1)) :=
        hsq_int.div_const (4 * ε)
      have hc_e : Integrable (fun _ : ℝ ↦ ε) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const (by exact measure_Ioc_lt_top.ne)
      have hm := setIntegral_mono_on hnorm_int (hsq_d.add hc_e) measurableSet_Ioc (fun s _ ↦ hq s)
      have hrhs : ∫ s in Ioc (0 : ℝ) 1, (hjNormSq (c.v s) / (4 * ε) + ε) ∂volume =
          (∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) / (4 * ε) + ε := by
        calc ∫ s in Ioc (0 : ℝ) 1, (hjNormSq (c.v s) / (4 * ε) + ε) ∂volume
            = ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) / (4 * ε) ∂volume +
              ∫ _s in Ioc (0 : ℝ) 1, ε ∂volume := integral_add hsq_d hc_e
          _ = (∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) / (4 * ε) + ε := by
              rw [integral_div, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
      have hm' := hm.trans_eq hrhs
      rw [heq0, zero_div, zero_add] at hm'
      simpa only [Real.sqrt_zero, zero_add] using hm'
    · have hEpos : 0 < E₀ := lt_of_le_of_ne hE₀ (Ne.symm hE0)
      have hrt : 0 < Real.sqrt E₀ := Real.sqrt_pos.mpr hEpos
      have hpt : ∀ s : ℝ, hjNorm (c.v s) ≤
          (hjNormSq (c.v s) / (2 * Real.sqrt E₀) + Real.sqrt E₀ / 2) := fun s ↦ by
        rw [← hjNorm_sq]
        have h1 : 0 ≤ (hjNorm (c.v s) - Real.sqrt E₀) ^ 2 := sq_nonneg _
        have h2 : Real.sqrt E₀ ^ 2 = E₀ := Real.sq_sqrt hE₀
        have hd : 0 < 2 * Real.sqrt E₀ := by positivity
        rw [div_add_div _ _ hd.ne' (by norm_num)]
        rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt E₀ * 2)]
        nlinarith only [h1, h2, hrt]
      have hsq_d : Integrable (fun s ↦ hjNormSq (c.v s) / (2 * Real.sqrt E₀))
          (volume.restrict (Ioc 0 1)) := hsq_int.div_const _
      have hc_e : Integrable (fun _ : ℝ ↦ Real.sqrt E₀ / 2) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const (by exact measure_Ioc_lt_top.ne)
      have hm := setIntegral_mono_on hnorm_int (hsq_d.add hc_e) measurableSet_Ioc fun s _ ↦ hpt s
      have hrhs : ∫ s in Ioc (0 : ℝ) 1,
            (hjNormSq (c.v s) / (2 * Real.sqrt E₀) + Real.sqrt E₀ / 2) ∂volume =
          (∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) / (2 * Real.sqrt E₀) +
            Real.sqrt E₀ / 2 := by
        calc _ = ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) / (2 * Real.sqrt E₀) ∂volume +
                 ∫ _s in Ioc (0 : ℝ) 1, (Real.sqrt E₀ / 2) ∂volume := integral_add hsq_d hc_e
          _ = _ := by
              rw [integral_div, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
      have hm' := hm.trans_eq hrhs
      have hE_div : (∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) / (2 * Real.sqrt E₀) ≤
          Real.sqrt E₀ / 2 := by
        calc _ ≤ E₀ / (2 * Real.sqrt E₀) := div_le_div_of_nonneg_right hE (by positivity)
          _ = Real.sqrt E₀ / 2 := by
              field_simp [hrt.ne']; exact (Real.sq_sqrt hE₀).symm
      linarith only [hm', hE_div]
  have hdiff_pt : ∀ s ∈ Ioc (0 : ℝ) 1,
      L (c'.γ s) (c'.v s) - L (c.γ s) (c.v s) ≤
        (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) * hjNorm w := fun s hs ↦ by
    have hsplit2 : L (c'.γ s) (c'.v s) - L (c.γ s) (c.v s) =
        (L (c.γ s + s • w) (c.v s + w) - L (c.γ s + s • w) (c.v s)) +
        (L (c.γ s + s • w) (c.v s) - L (c.γ s) (c.v s)) := by dsimp [c']; ring
    rw [hsplit2]
    have ha := (le_abs_self _).trans (hL.lip_v (c.γ s + s • w) (c.v s) w)
    have ha' : K_v * (1 + hjNorm (c.v s) + hjNorm w) * hjNorm w ≤
        K_v * (2 + hjNorm (c.v s)) * hjNorm w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hw]) hL.hKv)
        (hjNorm_nonneg w)
    have hb := (le_abs_self _).trans (hL.lip_x (c.γ s + s • w) (c.γ s) (c.v s))
    rw [add_sub_cancel_left, hjNorm_smul, abs_of_pos hs.1] at hb
    have hb' : K_x * (1 + hjNormSq (c.v s)) * (s * hjNorm w) ≤
        K_x * (1 + hjNormSq (c.v s)) * hjNorm w :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hjNorm_nonneg w) hs.2)
        (mul_nonneg hL.hKx (by linarith [hjNormSq_nonneg (c.v s)]))
    linarith only [ha, ha', hb, hb']
  have hint_rhs : IntegrableOn
      (fun s ↦ (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) * hjNorm w)
      (Ioc 0 1) volume :=
    ((((integrableOn_const (by exact measure_Ioc_lt_top.ne)).add hsq_int).const_mul K_x).add
      (((integrableOn_const (by exact measure_Ioc_lt_top.ne)).add hnorm_int).const_mul K_v))
      |>.mul_const _
  have hact_diff : curveAction L c' - curveAction L c ≤
      (K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)) * hjNorm w := by
    unfold curveAction
    rw [← integral_sub (integrable_curveAction hL c') (integrable_curveAction hL c)]
    have hm := setIntegral_mono_on
      ((integrable_curveAction hL c').sub (integrable_curveAction hL c))
      hint_rhs measurableSet_Ioc hdiff_pt
    have hrhs_eq : ∫ s in Ioc (0 : ℝ) 1,
          (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) * hjNorm w ∂volume =
        (K_x * (1 + ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) +
         K_v * (2 + ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume)) * hjNorm w := by
      have hi1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const (by exact measure_Ioc_lt_top.ne)
      have hi2 : Integrable (fun _ : ℝ ↦ (2 : ℝ)) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const (by exact measure_Ioc_lt_top.ne)
      have hsq_i : Integrable (fun s : ℝ ↦ hjNormSq (c.v s)) (volume.restrict (Ioc 0 1)) := hsq_int
      have hnm_i : Integrable (fun s : ℝ ↦ hjNorm (c.v s)) (volume.restrict (Ioc 0 1)) := hnorm_int
      have hA : ∫ s in Ioc (0 : ℝ) 1, K_x * (1 + hjNormSq (c.v s)) ∂volume =
          K_x * (1 + ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) := by
        rw [integral_const_mul, integral_add hi1 hsq_i, setIntegral_const, Measure.real,
          Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
      have hB : ∫ s in Ioc (0 : ℝ) 1, K_v * (2 + hjNorm (c.v s)) ∂volume =
          K_v * (2 + ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume) := by
        rw [integral_const_mul, integral_add hi2 hnm_i, setIntegral_const, Measure.real,
          Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
      have hAB : ∫ s in Ioc (0 : ℝ) 1,
            (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) ∂volume =
          (∫ s in Ioc (0 : ℝ) 1, K_x * (1 + hjNormSq (c.v s)) ∂volume) +
          (∫ s in Ioc (0 : ℝ) 1, K_v * (2 + hjNorm (c.v s)) ∂volume) :=
        integral_add ((hi1.add hsq_i).const_mul K_x) ((hi2.add hnm_i).const_mul K_v)
      rw [integral_mul_const, hAB, hA, hB]
    rw [hrhs_eq] at hm
    have hbd_coef :
        (K_x * (1 + ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) +
         K_v * (2 + ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume)) * hjNorm w ≤
        (K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)) * hjNorm w :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hE]) hL.hKx)
          (mul_le_mul_of_nonneg_left (by linarith only [hnorm_bd]) hL.hKv))
        (hjNorm_nonneg w)
    exact hm.trans hbd_coef
  linarith only [hle, hact_diff]

/-- **Universal Lipschitz Constant for `T_t u` (`t ≥ 1`):**
there exists `K ≥ 0` (depending **only** on `d` and `L`, independent of `u` and `t`) such that
for EVERY bounded `ℤ^d`-periodic `u` and EVERY `t ≥ 1`, `T_t u` is `K`-Lipschitz on `ℝ^d`! -/
theorem laxOleinik_lip_uniform {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v) :
    ∃ K ≥ 0, ∀ {u : (Fin d → ℝ) → ℝ} {B_u : ℝ},
      (∀ y, |u y| ≤ B_u) → IsPeriodicZd u →
      ∀ {t : ℝ}, 1 ≤ t → ∀ x₁ x₂ : Fin d → ℝ,
        |laxOleinik L t u x₁ - laxOleinik L t u x₂| ≤ K * hjNorm (x₁ - x₂) := by
  have hc₁ : 0 < c₁ := hL.hc₁
  have hc₂ : 0 ≤ c₂ := hL.hc₂
  have hC₁ : 0 ≤ C₁ := hL.hC₁
  have hC₂ : 0 ≤ C₂ := hL.hC₂
  have hKx : 0 ≤ K_x := hL.hKx
  have hKv : 0 ≤ K_v := hL.hKv
  -- Energy ceiling for any `1`-step competitor beating the straight line inside `[-1, 1]^d`.
  let R_loc : ℝ := Real.sqrt (d : ℝ)
  let E_top : ℝ := c₂ * R_loc ^ 2 + C₂
  let E₀ : ℝ := (E_top + C₁ + 1) / c₁
  have hE₀_nn : 0 ≤ E₀ := by dsimp [E₀, E_top]; positivity
  let K : ℝ := K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK_nn, fun {u B_u} hu_bdd hu_per {t} ht x₁ x₂ ↦ ?_⟩
  have hhalf : ∀ a b : Fin d → ℝ, hjNorm (b - a) ≤ 1 →
      laxOleinik L t u b ≤ laxOleinik L t u a + K * hjNorm (b - a) := fun a b hba ↦ by
    have ht_pos : 0 < t := by linarith
    have ht1_nn : 0 ≤ t - 1 := by linarith
    rw [show laxOleinik L t u a = laxOleinik L 1 (laxOleinik L (t - 1) u) a by
          rw [← laxOleinik_semigroup hL hu_bdd ht1_nn zero_le_one a, sub_add_cancel],
        show laxOleinik L t u b = laxOleinik L 1 (laxOleinik L (t - 1) u) b by
          rw [← laxOleinik_semigroup hL hu_bdd ht1_nn zero_le_one b, sub_add_cancel]]
    set w := laxOleinik L (t - 1) u
    have hw_per : IsPeriodicZd w := laxOleinik_isPeriodicZd hL hu_per (t - 1)
    have hw_bdd : ∀ y, |w y| ≤ B_u + max C₁ C₂ * (t - 1) :=
      fun y ↦ laxOleinik_bdd hL hu_bdd ht1_nn y
    have hT1_a : laxOleinik L 1 w a = sInf (range fun y ↦ w y + minAction L 1 y a) := by
      unfold laxOleinik; rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
    have hT1_b : laxOleinik L 1 w b = sInf (range fun y ↦ w y + minAction L 1 y b) := by
      unfold laxOleinik; rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
    rw [hT1_a, hT1_b]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' := min ε 1
    have hε' : 0 < ε' := by positivity
    have hε'_le1 : ε' ≤ 1 := min_le_right _ _
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hbdd_a := bddBelow_laxOleinik hL hw_bdd zero_lt_one a
    have hbdd_b := bddBelow_laxOleinik hL hw_bdd zero_lt_one b
    -- Shift `y` and `a` together by `m` so `a - y ∈ [0, 1)^d`, keeping `w y` identical.
    obtain ⟨_, ⟨y, rfl⟩, hy_opt⟩ := exists_lt_of_csInf_lt
      (range_nonempty (fun z ↦ w z + minAction L 1 z a))
      (show sInf (range fun z ↦ w z + minAction L 1 z a) <
            sInf (range fun z ↦ w z + minAction L 1 z a) + ε' / 2 by linarith only [hε'])
    have hne_c : (curveAction L '' (univ : Set (PWC1Curve 1 y a))).Nonempty :=
      ⟨_, PWC1Curve.line zero_lt_one y a, mem_univ _, rfl⟩
    obtain ⟨_, ⟨c, _, rfl⟩, hc_opt⟩ := exists_lt_of_csInf_lt hne_c
      (show minAction L 1 y a < minAction L 1 y a + ε' / 2 by linarith only [hε'])
    -- Compare `c : PWC1Curve 1 y a` with the straight line from `y` to `y + fract(a - y)`!
    let m : Fin d → ℤ := fun i ↦ ⌊a i - y i⌋
    let a_near : Fin d → ℝ := a - fun i ↦ (m i : ℝ)
    have hdiff_near : a_near - y = fun i ↦ Int.fract (a i - y i) := by
      funext i; dsimp only [a_near, m, Pi.sub_apply, Int.fract]; ring
    have hsq_near : hjNormSq (a_near - y) ≤ R_loc ^ 2 := by
      rw [hdiff_near, ← hjNorm_sq]
      exact pow_le_pow_left₀ (hjNorm_nonneg _) (hjNorm_fract_le (a - y)) 2
    have hline_bd : minAction L 1 y a_near ≤ E_top := by
      have h1 := minAction_le_quad hL zero_lt_one y a_near
      rw [div_one, mul_one] at h1
      dsimp [E_top]; nlinarith only [h1, hL.hc₂, hsq_near]
    have hper_a : minAction L 1 (y + fun i ↦ (m i : ℝ)) a = minAction L 1 y a_near := by
      have := minAction_per_diag hL zero_le_one y a_near m
      have heq : a_near + (fun i ↦ (m i : ℝ)) = a := by funext i; dsimp [a_near]; ring
      rwa [heq] at this
    have hopt_near : w y + minAction L 1 y a < w y + E_top + ε' / 2 := by
      have hle_near : sInf (range fun z ↦ w z + minAction L 1 z a) ≤
          w (y + fun i ↦ (m i : ℝ)) + minAction L 1 (y + fun i ↦ (m i : ℝ)) a :=
        csInf_le hbdd_a ⟨y + fun i ↦ (m i : ℝ), rfl⟩
      rw [hw_per y m, hper_a] at hle_near
      linarith only [hy_opt, hle_near, hline_bd, hε']
    have hc_E : ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume ≤ E₀ := by
      have hge := curveAction_ge hL zero_le_one c
      rw [mul_one] at hge
      have hact_le : curveAction L c ≤ E_top + 1 := by
        linarith only [hc_opt, hopt_near, hε'_le1]
      dsimp only [E₀]
      rw [le_div_iff₀ hc₁]; nlinarith only [hge, hact_le]
    have hlip_c := minAction_one_lip_of_energy hL hE₀_nn c hc_E hba
    have hle_b := csInf_le hbdd_b ⟨y, rfl⟩
    linarith only [hle_b, hlip_c, hc_opt, hy_opt, hε'_le]
  -- Global Lipschitz bound for arbitrary `x₁, x₂` via integer subdivision along `x₁ → x₂`!
  have hglobal : ∀ a b : Fin d → ℝ,
      laxOleinik L t u b ≤ laxOleinik L t u a + K * hjNorm (b - a) := fun a b ↦ by
    let n : ℕ := Nat.ceil (hjNorm (b - a))
    by_cases hn0 : n = 0
    · have h0 : hjNorm (b - a) = 0 := le_antisymm
        (by have := Nat.le_ceil (hjNorm (b - a))
            dsimp only [n] at hn0; rw [hn0, Nat.cast_zero] at this; exact this)
        (hjNorm_nonneg _)
      have hab : b = a := sub_eq_zero.mp ((hjNorm_eq_zero_iff _).mp h0)
      subst hab; simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hstep_le : hjNorm (b - a) / n ≤ 1 :=
        (div_le_one hn_pos).mpr (Nat.le_ceil _)
      let p : ℕ → Fin d → ℝ := fun k ↦ a + ((k : ℝ) / n) • (b - a)
      have hind : ∀ k : ℕ,
          laxOleinik L t u (p k) ≤ laxOleinik L t u a + (k : ℝ) * (K * (hjNorm (b - a) / n)) := by
        intro k; induction k with
        | zero => simp [p]
        | succ k ih =>
          have hdiff : p (k + 1) - p k = ((n : ℝ)⁻¹) • (b - a) := by
            dsimp [p]; rw [← sub_sub]; funext i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            field_simp [hn_pos.ne']; ring
          have hd_norm : hjNorm (p (k + 1) - p k) = hjNorm (b - a) / n := by
            rw [hdiff, hjNorm_smul, abs_of_pos (inv_pos.mpr hn_pos), div_eq_inv_mul]
          have hst := hhalf (p k) (p (k + 1)) (hd_norm.symm ▸ hstep_le)
          rw [hd_norm] at hst
          push_cast; linarith only [ih, hst]
      have hn_eq : p n = b := by dsimp [p]; rw [div_self hn_pos.ne', one_smul, add_sub_cancel]
      have hfin := hind n
      rw [hn_eq] at hfin
      have hcan : (n : ℝ) * (K * (hjNorm (b - a) / n)) = K * hjNorm (b - a) := by
        field_simp [hn_pos.ne']
      linarith only [hfin, hcan]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hglobal x₁ x₂; rw [hjNorm_sub_comm x₂ x₁] at h; linarith only [h]
  · linarith only [hglobal x₂ x₁]

/-! ## Section 4: Mañé Critical Value & Fathi's Weak KAM Theorem on `𝕋^d` -/

/-- Uniform oscillation bound for `ℤ^d`-periodic `K`-Lipschitz functions. -/
private theorem osc_le_of_per_lip {f : (Fin d → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hper : IsPeriodicZd f) (hlip : ∀ x y, |f x - f y| ≤ K * hjNorm (x - y))
    (x y : Fin d → ℝ) : |f x - f y| ≤ K * Real.sqrt (d : ℝ) := by
  rw [← hper.eq_fract x, ← hper.eq_fract y]
  have hd : hjNorm ((fun i ↦ Int.fract (x i)) - fun i ↦ Int.fract (y i)) ≤ Real.sqrt (d : ℝ) := by
    have hcoord : ∀ i : Fin d, (Int.fract (x i) - Int.fract (y i)) ^ 2 ≤ 1 := fun i ↦ by
      have hx := Int.fract_nonneg (x i); have hx1 := (Int.fract_lt_one (x i)).le
      have hy := Int.fract_nonneg (y i); have hy1 := (Int.fract_lt_one (y i)).le
      nlinarith
    have hsum : hjNormSq ((fun i ↦ Int.fract (x i)) - fun i ↦ Int.fract (y i)) ≤ (d : ℝ) := by
      unfold hjNormSq
      calc ∑ i : Fin d, (Int.fract (x i) - Int.fract (y i)) ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) := by simp
    exact Real.sqrt_le_sqrt hsum
  exact (hlip _ _).trans (mul_le_mul_of_nonneg_left hd hK)

/-- **Existence of the Mañé Critical Value on `𝕋^d`** (via Fekete subadditivity):
for any quadratic Tonelli Lagrangian `L`, there exists a unique constant `c ∈ ℝ` and a uniform
constant `C₀ ≥ 0` such that `∀ t ≥ 1, ∀ x, |T_t 0 x + c * t| ≤ C₀`.
Adapted from [fathi2008]; differs from the cited statement in formalization scope. -/
@[main_result, cite fathi2008 "Section 10.3, Mane critical value on torus" (relation := adapted)]
theorem mane_critical_value_multidim {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v) :
    ∃ (c C₀ : ℝ), 0 ≤ C₀ ∧ ∀ t ≥ (1 : ℝ), ∀ x : Fin d → ℝ,
      |laxOleinik L t 0 x + c * t| ≤ C₀ := by
  obtain ⟨K, hK, hlip_all⟩ := laxOleinik_lip_uniform hL
  have h0_bdd : ∀ y : Fin d → ℝ, |(0 : (Fin d → ℝ) → ℝ) y| ≤ 0 := fun _ ↦ by simp
  have h0_per : IsPeriodicZd (0 : (Fin d → ℝ) → ℝ) := fun _ _ ↦ rfl
  let M_osc : ℝ := K * Real.sqrt (d : ℝ)
  have hMosc : 0 ≤ M_osc := by positivity
  -- `a(n) := laxOleinik L n 0 0 + M_osc` (subadditive), `b(n) := laxOleinik L n 0 0 - M_osc`.
  let u : ℕ → ℝ := fun n ↦ laxOleinik L (n : ℝ) 0 0
  have hu_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n + M_osc := by
    intro m n hm hn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsemi : u (m + n) = laxOleinik L n (laxOleinik L m 0) 0 := by
      dsimp [u]; push_cast
      exact laxOleinik_semigroup hL h0_bdd (by linarith) (by linarith) 0
    have hpt : ∀ y : Fin d → ℝ, laxOleinik L m 0 y ≤ u m + M_osc := fun y ↦ by
      have h := osc_le_of_per_lip hK (laxOleinik_isPeriodicZd hL h0_per m)
        (hlip_all h0_bdd h0_per hm1) y 0
      linarith [(abs_le.mp h).2]
    rw [hsemi]
    have hle := laxOleinik_mono hL
      (fun y ↦ laxOleinik_bdd hL h0_bdd (by linarith) y)
      (fun _ ↦ le_rfl)
      hpt n 0
    have hconst : laxOleinik L n (fun _ ↦ (0 : ℝ) + (u m + M_osc)) 0 =
        laxOleinik L n 0 0 + (u m + M_osc) :=
      laxOleinik_add_const hL h0_bdd (u m + M_osc) n 0
    simp only [zero_add] at hconst
    rw [hconst] at hle; linarith only [hle]
  have hu_sup : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → u m + u n - M_osc ≤ u (m + n) := by
    intro m n hm hn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsemi : u (m + n) = laxOleinik L n (laxOleinik L m 0) 0 := by
      dsimp [u]; push_cast
      exact laxOleinik_semigroup hL h0_bdd (by linarith) (by linarith) 0
    have hpt : ∀ y : Fin d → ℝ, u m - M_osc ≤ laxOleinik L m 0 y := fun y ↦ by
      have h := osc_le_of_per_lip hK (laxOleinik_isPeriodicZd hL h0_per m)
        (hlip_all h0_bdd h0_per hm1) y 0
      linarith [(abs_le.mp h).1]
    rw [hsemi]
    have hle := laxOleinik_mono hL
      (fun _ ↦ le_rfl)
      (fun y ↦ laxOleinik_bdd hL h0_bdd (by linarith) y)
      hpt n 0
    have hconst : laxOleinik L n (fun _ ↦ (0 : ℝ) + (u m - M_osc)) 0 =
        laxOleinik L n 0 0 + (u m - M_osc) :=
      laxOleinik_add_const hL h0_bdd (u m - M_osc) n 0
    simp only [zero_add] at hconst
    rw [hconst] at hle; linarith only [hle]
  -- Fekete's lemma on `a(n) := u n + M_osc` (subadditive for `n ≥ 1`).
  have ha_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (u (m + n) + M_osc) ≤ (u m + M_osc) + (u n + M_osc) :=
    fun m n hm hn ↦ by linarith only [hu_sub m n hm hn]
  have hb_sup : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (u m - M_osc) + (u n - M_osc) ≤ (u (m + n) - M_osc) :=
    fun m n hm hn ↦ by linarith only [hu_sup m n hm hn]
  have hu_lin : ∀ n : ℕ, 1 ≤ n → |u n| ≤ max C₁ C₂ * n := fun n _ ↦ by
    have h := laxOleinik_bdd hL h0_bdd (Nat.cast_nonneg n) 0
    simpa only [zero_add] using h
  -- Inductively: `k * (u m - M_osc) ≤ u (k * m) - M_osc` and upper counterpart.
  have hmul_sub : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
      u (k * m) + M_osc ≤ (k : ℝ) * (u m + M_osc) := by
    intro k m hk hm; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hstep := ha_sub (k * m) m (Nat.mul_pos hk1 hm) hm
        rw [Nat.succ_mul]; push_cast; linarith only [hstep, ih hk1]
  have hmul_sup : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
      (k : ℝ) * (u m - M_osc) ≤ u (k * m) - M_osc := by
    intro k m hk hm; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hstep := hb_sup (k * m) m (Nat.mul_pos hk1 hm) hm
        rw [Nat.succ_mul]; push_cast; linarith only [hstep, ih hk1]
  -- Define `c := -sInf { (u n + M_osc) / n | n ≥ 1 }`.
  let S_hi : Set ℝ := (fun n : ℕ ↦ (u n + M_osc) / (n : ℝ)) '' Ici 1
  have hS_ne : S_hi.Nonempty := ⟨_, 1, show (1 : ℕ) ≤ 1 from le_rfl, rfl⟩
  have hS_bdd : BddBelow S_hi := ⟨-max C₁ C₂, by
    rintro _ ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos]
    have := (abs_le.mp (hu_lin n hn)).1
    linarith only [this, hMosc]⟩
  let lam := sInf S_hi
  have hle_all : ∀ n : ℕ, 1 ≤ n → lam ≤ (u n + M_osc) / (n : ℝ) := fun n hn ↦
    csInf_le hS_bdd ⟨n, hn, rfl⟩
  have hge_all : ∀ n : ℕ, 1 ≤ n → (u n - M_osc) / (n : ℝ) ≤ lam := fun n hn ↦ by
    refine le_csInf hS_ne ?_
    rintro _ ⟨m, hm, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    -- Compare `m * n` from both sides!
    have h1 := hmul_sup m n hm hn
    have h2 := hmul_sub n m hn hm
    rw [mul_comm n m] at h2
    have h3 : (m : ℝ) * (u n - M_osc) ≤ (n : ℝ) * (u m + M_osc) := by linarith only [h1, h2, hMosc]
    rw [div_le_div_iff₀ hn_pos hm_pos]; linarith only [h3]
  -- Hence `∀ n ≥ 1, |u n - lam * n| ≤ M_osc`!
  have hun_bd : ∀ n : ℕ, 1 ≤ n → |u n - lam * n| ≤ M_osc := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := (le_div_iff₀ hn_pos).mp (hle_all n hn)
    have h2 := (div_le_iff₀ hn_pos).mp (hge_all n hn)
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  -- Extend to ALL real `t ≥ 1` via `t = n + s` with `n = ⌊t⌋ ≥ 1`, `s ∈ [0, 1)`!
  let c : ℝ := -lam
  let C_rem : ℝ := max C₁ C₂ + |c| + 2 * M_osc
  have hC₁_nn : 0 ≤ C₁ := hL.hC₁
  have hCrem : 0 ≤ C_rem := by dsimp [C_rem]; positivity
  refine ⟨c, C_rem, hCrem, fun t ht x ↦ ?_⟩
  let n : ℕ := Nat.floor t
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.lt_floor_add_one t
    dsimp only [n] at h0; rw [h0] at this; norm_num at this; linarith)
  have hnt_le : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hts_lt : t - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  let s : ℝ := t - (n : ℝ)
  have hs_nn : 0 ≤ s := sub_nonneg.mpr hnt_le
  have hsemi : laxOleinik L t 0 x = laxOleinik L s (laxOleinik L (n : ℝ) 0) x := by
    rw [show t = (n : ℝ) + s by dsimp [s]; ring]
    exact laxOleinik_semigroup hL h0_bdd (Nat.cast_nonneg n) hs_nn x
  have hosc_n : ∀ y : Fin d → ℝ, |laxOleinik L (n : ℝ) 0 y - u n| ≤ M_osc := fun y ↦
    osc_le_of_per_lip hK (laxOleinik_isPeriodicZd hL h0_per n)
      (hlip_all h0_bdd h0_per (by exact_mod_cast hn1)) y 0
  have hdiff_s : |laxOleinik L s (laxOleinik L (n : ℝ) 0) x - laxOleinik L s (fun _ ↦ u n) x| ≤
      M_osc :=
    laxOleinik_nonexpansive hL
      (fun y ↦ laxOleinik_bdd hL h0_bdd (Nat.cast_nonneg n) y)
      (fun _ ↦ le_rfl) hosc_n s x
  have hconst_s : laxOleinik L s (fun _ ↦ u n) x = laxOleinik L s 0 x + u n := by
    have := laxOleinik_add_const hL h0_bdd (u n) s x
    have hfun : (fun y : Fin d → ℝ ↦ (0 : (Fin d → ℝ) → ℝ) y + u n) = fun _ ↦ u n := by
      funext y; simp
    rwa [hfun] at this
  have hTs0 : |laxOleinik L s 0 x| ≤ max C₁ C₂ := by
    have h := laxOleinik_bdd hL h0_bdd hs_nn x
    have hm : max C₁ C₂ * s ≤ max C₁ C₂ * 1 :=
      mul_le_mul_of_nonneg_left hts_lt (hL.hC₁.trans (le_max_left _ _))
    linarith only [h, hm]
  have hn_err := hun_bd n hn1
  have hcs : |c * s| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg hs_nn]; exact mul_le_of_le_one_right (abs_nonneg c) hts_lt
  rw [hsemi, show laxOleinik L s (laxOleinik L (n : ℝ) 0) x + c * t =
      (laxOleinik L s (laxOleinik L (n : ℝ) 0) x - laxOleinik L s (fun _ ↦ u n) x) +
      laxOleinik L s 0 x + (u n - lam * n) + c * s by dsimp [c, s]; linarith [hconst_s]]
  calc _ ≤ |laxOleinik L s (laxOleinik L (n : ℝ) 0) x - laxOleinik L s (fun _ ↦ u n) x| +
           |laxOleinik L s 0 x| + |u n - lam * n| + |c * s| := by
            linarith [abs_add_le
              ((laxOleinik L s (laxOleinik L (n : ℝ) 0) x - laxOleinik L s (fun _ ↦ u n) x) +
                laxOleinik L s 0 x + (u n - lam * n)) (c * s),
              abs_add_le
                ((laxOleinik L s (laxOleinik L (n : ℝ) 0) x - laxOleinik L s (fun _ ↦ u n) x) +
                  laxOleinik L s 0 x) (u n - lam * n),
              abs_add_le
                (laxOleinik L s (laxOleinik L (n : ℝ) 0) x - laxOleinik L s (fun _ ↦ u n) x)
                (laxOleinik L s 0 x)]
    _ ≤ M_osc + max C₁ C₂ + M_osc + |c| := by linarith only [hdiff_s, hTs0, hn_err, hcs]
    _ = C_rem := by dsimp [C_rem]; ring

/-- **Fathi's Weak KAM Theorem on the `d`-Torus `𝕋^d`:**
for every quadratic Tonelli Lagrangian `L` on `𝕋^d`, there exist the Mañé critical value `c : ℝ`,
a uniform Lipschitz constant `K ≥ 0`, a bound `C₀ ≥ 0`, and a `ℤ^d`-periodic `K`-Lipschitz
**backward weak KAM solution** `u_- : (Fin d → ℝ) → ℝ` satisfying:
`∀ t ≥ 0, ∀ x : Fin d → ℝ, T_t u_- x + c * t = u_- x`!
Adapted from [fathi2008]; differs from the cited statement in formalization scope. -/
@[main_result, cite fathi2008 "Section 10.3, Fathi weak KAM theorem on d-torus"
  (relation := adapted)]
theorem fathi_weakKAM_multidim {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v) :
    ∃ (c K C₀ : ℝ) (u : (Fin d → ℝ) → ℝ),
      0 ≤ K ∧ 0 ≤ C₀ ∧ Continuous u ∧ IsPeriodicZd u ∧
      (∀ x, |u x| ≤ C₀) ∧
      (∀ x y, |u x - u y| ≤ K * hjNorm (x - y)) ∧
      (∀ t ≥ (0 : ℝ), ∀ x : Fin d → ℝ, laxOleinik L t u x + c * t = u x) := by
  obtain ⟨c, C₀, hC₀, hbd_all⟩ := mane_critical_value_multidim hL
  obtain ⟨K, hK, hlip_all⟩ := laxOleinik_lip_uniform hL
  have h0_bdd : ∀ y : Fin d → ℝ, |(0 : (Fin d → ℝ) → ℝ) y| ≤ 0 := fun _ ↦ by simp
  have h0_per : IsPeriodicZd (0 : (Fin d → ℝ) → ℝ) := fun _ _ ↦ rfl
  -- Define `f T x := inf_{t ≥ T} (T_t 0 x + c * t)` and `u x := sup_{T ≥ 1} f T x`.
  let f : ℝ → (Fin d → ℝ) → ℝ := fun T x ↦
    sInf ((fun t : ℝ ↦ laxOleinik L t 0 x + c * t) '' Ici T)
  have hf_bdd_below : ∀ T : ℝ, 1 ≤ T → ∀ x,
      BddBelow ((fun t : ℝ ↦ laxOleinik L t 0 x + c * t) '' Ici T) := fun T hT x ↦
    ⟨-C₀, by rintro _ ⟨t, ht, rfl⟩; exact (abs_le.mp (hbd_all t (hT.trans ht) x)).1⟩
  have hf_bdd : ∀ T : ℝ, 1 ≤ T → ∀ x, |f T x| ≤ C₀ := fun T hT x ↦
    abs_le.mpr
      ⟨le_csInf ⟨_, T, le_rfl, rfl⟩ (by
          rintro _ ⟨t, ht, rfl⟩; exact (abs_le.mp (hbd_all t (hT.trans ht) x)).1),
       (csInf_le (hf_bdd_below T hT x) ⟨T, le_rfl, rfl⟩).trans
          (abs_le.mp (hbd_all T hT x)).2⟩
  have hf_per : ∀ T : ℝ, IsPeriodicZd (f T) := fun T x m ↦ by
    dsimp only [f]
    exact congrArg sInf (Set.image_congr fun t _ ↦ by
      rw [laxOleinik_isPeriodicZd hL h0_per t x m])
  have hf_lip : ∀ T : ℝ, 1 ≤ T → ∀ x y, |f T x - f T y| ≤ K * hjNorm (x - y) := fun T hT x y ↦ by
    have hhalf : ∀ a b, f T a - f T b ≤ K * hjNorm (a - b) := fun a b ↦ by
      have h1 : f T a - K * hjNorm (a - b) ≤ f T b := by
        refine le_csInf ⟨_, T, le_rfl, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        have hle := csInf_le (hf_bdd_below T hT a) ⟨t, ht, rfl⟩
        have hlp := (abs_le.mp (hlip_all h0_bdd h0_per (hT.trans ht) a b)).2
        linarith only [hle, hlp]
      linarith only [h1]
    exact abs_le.mpr ⟨by have := hhalf y x; rw [hjNorm_sub_comm y x] at this; linarith, hhalf x y⟩
  have hf_mono : ∀ {T₁ T₂ : ℝ}, 1 ≤ T₁ → T₁ ≤ T₂ → ∀ x, f T₁ x ≤ f T₂ x :=
    fun {T₁ T₂} hT₁ h12 x ↦
      csInf_le_csInf (hf_bdd_below T₁ hT₁ x) ⟨_, T₂, (le_rfl : T₂ ≤ T₂), rfl⟩
        (image_mono (Ici_subset_Ici.mpr h12))
  let u : (Fin d → ℝ) → ℝ := fun x ↦ sSup ((fun T ↦ f T x) '' Ici 1)
  have hu_bdd_above : ∀ x, BddAbove ((fun T ↦ f T x) '' Ici 1) := fun x ↦
    ⟨C₀, by rintro _ ⟨T, hT, rfl⟩; exact (abs_le.mp (hf_bdd T hT x)).2⟩
  have hu_bdd : ∀ x, |u x| ≤ C₀ := fun x ↦
    abs_le.mpr
      ⟨(abs_le.mp (hf_bdd 1 le_rfl x)).1.trans (le_csSup (hu_bdd_above x) ⟨1, le_rfl, rfl⟩),
       csSup_le ⟨_, 1, le_rfl, rfl⟩ (by rintro _ ⟨T, hT, rfl⟩; exact (abs_le.mp (hf_bdd T hT x)).2)⟩
  have hu_per : IsPeriodicZd u := fun x m ↦ by
    dsimp only [u]
    exact congrArg sSup (Set.image_congr fun T _ ↦ hf_per T x m)
  have hu_lip : ∀ x y, |u x - u y| ≤ K * hjNorm (x - y) := fun x y ↦ by
    have hhalf : ∀ a b, u a - u b ≤ K * hjNorm (a - b) := fun a b ↦ by
      have h1 : u a ≤ u b + K * hjNorm (a - b) := by
        refine csSup_le ⟨_, 1, le_rfl, rfl⟩ ?_
        rintro _ ⟨T, hT, rfl⟩
        have hle := le_csSup (hu_bdd_above b) ⟨T, hT, rfl⟩
        have hlp := (abs_le.mp (hf_lip T hT a b)).2
        linarith only [hle, hlp]
      linarith only [h1]
    exact abs_le.mpr ⟨by have := hhalf y x; rw [hjNorm_sub_comm y x] at this; linarith, hhalf x y⟩
  have hu_cont : Continuous u := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    let S_d := K * Real.sqrt (d : ℝ) + 1
    refine ⟨ε / S_d, by positivity, fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (hu_lip y x).trans (mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hK)
    have h2 : ‖y - x‖ < ε / S_d := by simpa [dist_eq_norm] using hy
    have hm := (lt_div_iff₀ (by positivity : 0 < S_d)).mp h2
    nlinarith only [h1, hm, norm_nonneg (y - x), hK, Real.sqrt_nonneg (d : ℝ)]
  -- Uniform convergence `f T → u` on `ℝ^d` as `T → ∞` (Dini's theorem on compact `unitCube d`).
  have hf_unif : ∀ ε > 0, ∃ T₀ ≥ (1 : ℝ), ∀ T ≥ T₀, ∀ x : Fin d → ℝ, |u x - f T x| < ε := by
    intro ε hε
    let r_cov : ℝ := ε / (3 * (K * Real.sqrt (d : ℝ) + 1))
    have hr_cov : 0 < r_cov := by positivity
    obtain ⟨pts, hcov⟩ := (isCompact_unitCube d).elim_finite_subcover
      (fun x : Fin d → ℝ ↦ Metric.ball x r_cov) (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr_cov⟩)
    have hex_T : ∀ z : Fin d → ℝ, ∃ T ≥ (1 : ℝ), u z - f T z < ε / 3 := fun z ↦ by
      obtain ⟨_, ⟨T, hT, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
        (s := (fun T ↦ f T z) '' Ici 1) ⟨_, 1, (le_rfl : (1 : ℝ) ≤ 1), rfl⟩
        (show u z - ε / 3 < u z by linarith)
      exact ⟨T, hT, by linarith⟩
    choose Tf hTf_ge hTf_lt using hex_T
    let T₀ : ℝ := max 1 (pts.sup' (by
      by_contra hem; push Not at hem
      have hmem : (0 : Fin d → ℝ) ∈ unitCube d := fun _ ↦ ⟨le_rfl, zero_le_one⟩
      obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hcov hmem)
      exact absurd hz (by rw [hem]; simp)) Tf)
    refine ⟨T₀, le_max_left _ _, fun T hT x ↦ ?_⟩
    rw [← hu_per.eq_fract x, ← (hf_per T).eq_fract x]
    let xf : Fin d → ℝ := fun i ↦ Int.fract (x i)
    have hxf : xf ∈ unitCube d := fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcov hxf)
    have hT_ge_Tz : Tf z ≤ T := (Finset.le_sup' Tf hz).trans ((le_max_right _ _).trans hT)
    have hdist_lip : K * hjNorm (xf - z) < ε / 3 := by
      rw [Metric.mem_ball, dist_eq_norm] at hxz
      have h1 := mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm (xf - z)) hK
      have hm := (lt_div_iff₀ (by positivity : 0 < 3 * (K * Real.sqrt (d : ℝ) + 1))).mp hxz
      nlinarith only [h1, hm, norm_nonneg (xf - z), hK, Real.sqrt_nonneg (d : ℝ)]
    have hge0 : 0 ≤ u xf - f T xf :=
      sub_nonneg.mpr (le_csSup (hu_bdd_above xf) ⟨T, (le_max_left _ _).trans hT, rfl⟩)
    have h1 := (abs_le.mp (hu_lip xf z)).2
    have h2 : u z - f T z < ε / 3 := by
      linarith only [hTf_lt z, hf_mono (hTf_ge z) hT_ge_Tz z]
    have h3 := (abs_le.mp (hf_lip T ((le_max_left _ _).trans hT) z xf)).2
    rw [hjNorm_sub_comm z xf] at h3
    rw [abs_of_nonneg hge0]; linarith only [h1, h2, h3, hdist_lip]
  -- Exact identity: `T_s (f T) x = f (T + s) x - c * s` for all `s ≥ 0` and `T ≥ 1`!
  have hf_shift : ∀ {s T : ℝ}, 0 ≤ s → 1 ≤ T → ∀ x : Fin d → ℝ,
      laxOleinik L s (f T) x = f (T + s) x - c * s := fun {s T} hs hT x ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simp [laxOleinik]
    have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hTs_unfold : laxOleinik L s (f T) x = sInf (range fun y ↦ f T y + minAction L s y x) := by
      unfold laxOleinik; rw [ite_eq_right (not_le.mpr hs_pos)]
    rw [hTs_unfold]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have : f (T + s) x - c * s =
          sInf ((fun t : ℝ ↦ laxOleinik L (t + s) 0 x + c * t) '' Ici T) := by
        dsimp only [f]
        have hbdd1 := hf_bdd_below (T + s) (by linarith) x
        have hbdd2 : BddBelow ((fun t : ℝ ↦ laxOleinik L (t + s) 0 x + c * t) '' Ici T) :=
          ⟨-C₀ - c * s, by
            rintro _ ⟨t, ht, rfl⟩
            have hT_le_t : T ≤ t := ht
            have h := (abs_le.mp (hbd_all (t + s) (by linarith) x)).1
            linarith only [h]⟩
        refine le_antisymm ?_ ?_
        · have h1 : sInf ((fun t : ℝ ↦ laxOleinik L t 0 x + c * t) '' Ici (T + s)) - c * s ≤
              sInf ((fun t : ℝ ↦ laxOleinik L (t + s) 0 x + c * t) '' Ici T) := by
            refine le_csInf ((nonempty_Ici (a := T)).image _) ?_
            rintro _ ⟨t, ht, rfl⟩
            have hT_le_t : T ≤ t := ht
            have hle := csInf_le hbdd1
              ⟨t + s, show T + s ≤ t + s by linarith only [hT_le_t], rfl⟩
            dsimp only at hle ⊢; linarith only [hle]
          exact h1
        · have h2 : sInf ((fun t : ℝ ↦ laxOleinik L (t + s) 0 x + c * t) '' Ici T) + c * s ≤
              sInf ((fun t : ℝ ↦ laxOleinik L t 0 x + c * t) '' Ici (T + s)) := by
            refine le_csInf ((nonempty_Ici (a := T + s)).image _) ?_
            rintro _ ⟨t, ht, rfl⟩
            have hTs_le_t : T + s ≤ t := ht
            have hle := csInf_le hbdd2
              ⟨t - s, show T ≤ t - s by linarith only [hTs_le_t], rfl⟩
            dsimp only at hle ⊢; rw [sub_add_cancel] at hle; linarith only [hle]
          linarith only [h2]
      rw [this]
      rw [← sub_le_iff_le_add]
      refine le_csInf ((nonempty_Ici (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have hT_le_t : T ≤ t := ht
      dsimp only
      rw [laxOleinik_semigroup hL h0_bdd (by linarith only [hT, hT_le_t]) hs_pos.le x]
      have hTs' : laxOleinik L s (laxOleinik L t 0) x =
          sInf (range fun y ↦ laxOleinik L t 0 y + minAction L s y x) := by
        unfold laxOleinik; rw [ite_eq_right (not_le.mpr hs_pos)]
      rw [hTs']
      obtain ⟨_, ⟨y, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt
        (range_nonempty (fun y ↦ laxOleinik L t 0 y + minAction L s y x))
        (show sInf (range fun y ↦ laxOleinik L t 0 y + minAction L s y x) <
              sInf (range fun y ↦ laxOleinik L t 0 y + minAction L s y x) + ε by linarith)
      have h1 := csInf_le (bddBelow_laxOleinik hL (hf_bdd T hT) hs_pos x) ⟨y, rfl⟩
      have h2 := csInf_le (hf_bdd_below T hT y) ⟨t, ht, rfl⟩
      dsimp only at h1 h2 hy_lt; linarith only [h1, h2, hy_lt]
    · refine le_csInf ⟨_, x, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      have h1 : f (T + s) x - c * s - minAction L s y x ≤ f T y := by
        refine le_csInf ((nonempty_Ici (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hT_le_t : T ≤ t := ht
        have hle := csInf_le (hf_bdd_below (T + s) (by linarith) x)
          ⟨t + s, by change T + s ≤ t + s; linarith only [hT_le_t], rfl⟩
        have ht_nn : 0 ≤ t := by linarith only [hT, hT_le_t]
        have hsemi := laxOleinik_semigroup hL h0_bdd ht_nn hs_pos.le x
        have hlt : laxOleinik L s (laxOleinik L t 0) x ≤
            laxOleinik L t 0 y + minAction L s y x := by
          unfold laxOleinik; rw [ite_eq_right (not_le.mpr hs_pos)]
          exact csInf_le (bddBelow_laxOleinik hL
            (fun z ↦ laxOleinik_bdd hL h0_bdd ht_nn z) hs_pos x) ⟨y, rfl⟩
        dsimp only at hle ⊢
        rw [hsemi] at hle
        linarith only [hle, hlt]
      linarith only [h1]
  -- Pass to the limit `T → ∞` using uniform convergence `f T → u` and `L^∞` non-expansiveness!
  refine ⟨c, K, C₀, u, hK, hC₀, hu_cont, hu_per, hu_bdd, hu_lip, fun s hs x ↦ ?_⟩
  have heq : laxOleinik L s u x = u x - c * s := by
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨T₀, hT₀, hclose⟩ := hf_unif (ε / 2) (half_pos hε)
    have h1 := laxOleinik_nonexpansive hL hu_bdd (hf_bdd T₀ hT₀)
      (fun y ↦ (hclose T₀ le_rfl y).le) s x
    have h2 := hf_shift hs hT₀ x
    have h3 := (hclose (T₀ + s) (by linarith) x).le
    rw [h2] at h1
    have htri := abs_add_le (laxOleinik L s u x - (f (T₀ + s) x - c * s))
      (f (T₀ + s) x - u x)
    rw [show (laxOleinik L s u x - (f (T₀ + s) x - c * s)) + (f (T₀ + s) x - u x) =
        laxOleinik L s u x - (u x - c * s) by ring, abs_sub_comm (f (T₀ + s) x) (u x)] at htri
    linarith only [h1, h3, htri]
  linarith only [heq]

/-! ## Section 5: Viscosity Solution Equivalence & `c(L) = lpvEffHam H 0` -/

/-- Every dominated function (`u x ≤ T_t u x + c * t` for all `t > 0`) is a **viscosity
subsolution** of `H(x, Du) - c = 0` on `ℝ^d`! -/
theorem weakKAM_isViscSub {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v c : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hu_bdd : ∀ y, |u y| ≤ B_u)
    (hdom : ∀ t > (0 : ℝ), ∀ x, u x ≤ laxOleinik L t u x + c * t) :
    IsViscSub (fun x _ q ↦ legendreHam L x q - c) u := by
  intro x₀ φ q hφ hmax
  dsimp only
  suffices hsup : legendreHam L x₀ q ≤ c by linarith only [hsup]
  refine csSup_le ⟨_, 0, mem_univ _, rfl⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  -- Straight-line competitor `γ(s) = x₀ + (s - t) • v` from `y = x₀ - t • v` to `x₀`.
  have h1d : HasDerivAt (fun t : ℝ ↦ φ (x₀ - t • v)) (-dotProduct q v) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x₀ - t • v) (-v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        have h := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).hasFDerivAt (x := (0 : ℝ))
          |>.hasDerivAt
        have hf : (⇑(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) = fun t : ℝ ↦ t • v :=
          funext fun t ↦ by simp
        rw [hf] at h
        simpa [ContinuousLinearMap.smulRight_apply] using h
      exact ((hasDerivAt_const (0 : ℝ) x₀).sub h1).congr_deriv (by simp)
    have hφ0 : HasFDerivAt φ (dotCLM q) (x₀ - (0 : ℝ) • v) := by simpa using hφ
    exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ0 hlin).congr_deriv (by
      simp [dotCLM_apply, dotProduct])
  have hlim_φ : Tendsto (fun t : ℝ ↦ (φ x₀ - φ (x₀ - t • v)) / t)
      (𝓝[>] 0) (𝓝 (dotProduct q v)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp h1d).neg.mono_left
      (nhdsWithin_mono 0 (fun t (ht : 0 < t) ↦ ht.ne'))
    rw [neg_neg] at h
    refine h.congr fun t ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]; ring
  have hcont_L : Continuous (fun s : ℝ ↦ L (x₀ + s • v) v) :=
    hL.cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
      continuous_const)
  have hlim_L : Tendsto (fun t : ℝ ↦ (∫ s in Ioc (0 : ℝ) t, L (x₀ + (s - t) • v) v ∂volume) / t)
      (𝓝[>] 0) (𝓝 (L x₀ v)) := by
    have hchg : ∀ t : ℝ, 0 < t →
        ∫ s in Ioc (0 : ℝ) t, L (x₀ + (s - t) • v) v ∂volume =
        ∫ s in (-t : ℝ)..(0 : ℝ), L (x₀ + s • v) v := fun t ht ↦ by
      rw [intervalIntegral.integral_of_le (by linarith : -t ≤ 0)]
      have hsh := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun s ↦ (Ioc 0 t).indicator (fun r ↦ L (x₀ + (r - t) • v) v) s) t
      have hind : (fun s : ℝ ↦ (Ioc 0 t).indicator (fun r ↦ L (x₀ + (r - t) • v) v) (s + t)) =
          (Ioc (-t) 0).indicator (fun s ↦ L (x₀ + s • v) v) := by
        ext s; by_cases hs : s ∈ Ioc (-t) 0
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
            (show s + t ∈ Ioc 0 t from ⟨by linarith [hs.1], by linarith [hs.2]⟩),
            add_sub_cancel_right]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
            (show s + t ∉ Ioc 0 t from fun ⟨a, b⟩ ↦ hs ⟨by linarith, by linarith⟩)]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
        ← hsh, hind]
    have hftc : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(-t), L (x₀ + s • v) v) (-L x₀ v) 0 := by
      have h0 : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, L (x₀ + s • v) v) (L x₀ v) (-(0 : ℝ)) :=
        by
          simpa [zero_smul, add_zero] using intervalIntegral.integral_hasDerivAt_right
            (hcont_L.intervalIntegrable 0 0)
            (hcont_L.stronglyMeasurableAtFilter volume (𝓝 0))
            hcont_L.continuousAt
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      exact (HasDerivAt.comp (0 : ℝ) h0 hneg).congr_deriv (by ring)
    have hlim' := (hasDerivAt_iff_tendsto_slope_zero.mp hftc).neg.mono_left
      (nhdsWithin_mono 0 (fun t (ht : 0 < t) ↦ ht.ne'))
    rw [neg_neg] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hchg t ht, intervalIntegral.integral_symm 0 (-t)]
    simp [smul_eq_mul, div_eq_inv_mul]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (φ x₀ - φ (x₀ - t • v)) / t ≤
      (∫ s in Ioc (0 : ℝ) t, L (x₀ + (s - t) • v) v ∂volume) / t + c := by
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), u (x₀ - t • v) - φ (x₀ - t • v) ≤ u x₀ - φ x₀ := by
      have hc : Tendsto (fun t : ℝ ↦ x₀ - t • v) (𝓝[>] 0) (𝓝 x₀) := by
        have hcf : Continuous (fun t : ℝ ↦ x₀ - t • v) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        have := (hcf.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      exact hc.eventually hmax
    filter_upwards [self_mem_nhdsWithin, hnear] with t (ht : 0 < t) hm
    let line_c : PWC1Curve t (x₀ - t • v) x₀ :=
      { γ := fun s ↦ x₀ + (s - t) • v
        v := fun _ ↦ v
        cont_γ := (continuous_const.add ((continuous_id.sub continuous_const).smul
          continuous_const)).continuousOn
        meas_v := aestronglyMeasurable_const
        bdd_v := ⟨hjNorm v, fun _ _ ↦ le_rfl⟩
        init := by simp [sub_eq_add_neg, neg_smul]
        term := by simp
        integral_eq := fun s hs ↦ by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hs.1, sub_smul]
          abel }
    have hle_T : laxOleinik L t u x₀ ≤ u (x₀ - t • v) + curveAction L line_c := by
      unfold laxOleinik; rw [ite_eq_right (not_le.mpr ht)]
      exact (csInf_le (bddBelow_laxOleinik hL hu_bdd ht x₀) ⟨x₀ - t • v, rfl⟩).trans
        (add_le_add le_rfl (csInf_le (bddBelow_minAction hL ht.le _ _)
          ⟨line_c, mem_univ _, rfl⟩))
    have hineq : φ x₀ - φ (x₀ - t • v) ≤ curveAction L line_c + c * t := by
      linarith only [hm, hdom t ht x₀, hle_T]
    have hd := div_le_div_of_nonneg_right hineq ht.le
    rw [add_div, mul_div_cancel_right₀ c ht.ne'] at hd
    exact hd
  have hfinal := le_of_tendsto_of_tendsto hlim_φ (hlim_L.add_const c) hev
  linarith only [hfinal]

/-- Every backward weak KAM solution (`T_t u + c * t = u` for all `t ≥ 0`) with Lipschitz
constant `K` is a **viscosity supersolution** of `H(x, Du) - c = 0` on `ℝ^d`! -/
theorem weakKAM_isViscSuper {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v c K : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hK : 0 ≤ K) (hu_bdd : ∀ y, |u y| ≤ B_u)
    (hu_lip : ∀ x y, |u x - u y| ≤ K * hjNorm (x - y))
    (hfix : ∀ t ≥ (0 : ℝ), ∀ x, laxOleinik L t u x + c * t = u x) :
    IsViscSuper (fun x _ q ↦ legendreHam L x q - c) u := by
  intro x₀ φ q hφ hmin
  dsimp only
  suffices hge : c ≤ legendreHam L x₀ q by linarith only [hge]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc₁ : 0 < c₁ := hL.hc₁
  have hC₁ : 0 ≤ C₁ := hL.hC₁
  have hKx : 0 ≤ K_x := hL.hKx
  -- Energy constant for `ε`-optimal short-time curves of length `t ∈ (0, 1]`.
  let C_E : ℝ := (2 / c₁) * (K ^ 2 / (2 * c₁) + C₁ + |c| + 1)
  have hCE : 0 ≤ C_E := by dsimp [C_E]; positivity
  let R_v : ℝ := Real.sqrt (d : ℝ) * Real.sqrt C_E + 1
  have hRv : 0 < R_v := by positivity
  obtain ⟨ρ₁, hρ₁, hmin_ball⟩ := Metric.mem_nhds_iff.mp hmin
  obtain ⟨ρ₂, hρ₂, hφ_o⟩ := Metric.mem_nhds_iff.mp
    (hφ.isLittleO.bound (by positivity : 0 < ε / (4 * R_v)))
  let t : ℝ := min (min (1 / 2) (min (ρ₁ / (2 * R_v)) (ρ₂ / (2 * R_v))))
    (ε / (4 * (K_x * (1 + C_E) * Real.sqrt C_E + 1)))
  have ht : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num)
  -- Pick an `(ε * t / 4)`-optimal curve `γ : PWC1Curve t y x₀`!
  let δ_opt : ℝ := min (ε / 4) 1
  have hδ_opt : 0 < δ_opt := by positivity
  have hfx := hfix t ht.le x₀
  have hT_eq : laxOleinik L t u x₀ = sInf (range fun y ↦ u y + minAction L t y x₀) := by
    unfold laxOleinik; rw [ite_eq_right (not_le.mpr ht)]
  obtain ⟨_, ⟨y, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt
    (range_nonempty (fun y ↦ u y + minAction L t y x₀))
    (show sInf (range fun y ↦ u y + minAction L t y x₀) <
          sInf (range fun y ↦ u y + minAction L t y x₀) + (δ_opt / 2) * t by
      linarith [mul_pos (half_pos hδ_opt) ht])
  have hne_γ : (curveAction L '' (univ : Set (PWC1Curve t y x₀))).Nonempty :=
    ⟨_, PWC1Curve.line ht y x₀, mem_univ _, rfl⟩
  obtain ⟨_, ⟨γ, _, rfl⟩, hγ_lt⟩ := exists_lt_of_csInf_lt hne_γ
    (show minAction L t y x₀ < minAction L t y x₀ + (δ_opt / 2) * t by
      linarith [mul_pos (half_pos hδ_opt) ht])
  have hopt : u y + curveAction L γ + c * t ≤ u x₀ + δ_opt * t := by
    rw [hT_eq] at hfx; linarith only [hfx, hy_lt, hγ_lt]
  -- Bound the kinetic energy `I := ∫₀ᵗ hjNormSq (γ.v) ≤ C_E * t`!
  obtain ⟨M, hM⟩ := γ.bdd_v
  have hv_int : IntegrableOn γ.v (Ioc 0 t) volume :=
    (integrableOn_const (C := M) (by exact measure_Ioc_lt_top.ne)).mono'
      (γ.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (norm_le_hjNorm _).trans (hM s (Ioc_subset_Icc_self hs)))
  have hv_sq_int : IntegrableOn (fun s ↦ hjNormSq (γ.v s)) (Ioc 0 t) volume :=
    (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
      ((continuous_hjNormSq.comp_aestronglyMeasurable γ.meas_v).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hjNormSq_nonneg _), ← hjNorm_sq]
          exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2)
  have hdisp_bd : ∀ s ∈ Icc (0 : ℝ) t,
      hjNorm (x₀ - γ.γ s) ≤ Real.sqrt t * Real.sqrt (∫ u in Ioc 0 t, hjNormSq (γ.v u) ∂volume) :=
    fun s hs ↦ by
      have hsub_eq : x₀ - γ.γ s = ∫ u in Ioc s t, γ.v u ∂volume := by
        have h1 : x₀ = y + ∫ u in Ioc 0 t, γ.v u ∂volume := by
          have := γ.integral_eq t ⟨ht.le, le_rfl⟩; rwa [γ.term] at this
        have h2 := γ.integral_eq s hs
        have hunion : Ioc (0 : ℝ) t = Ioc 0 s ∪ Ioc s t :=
          (Ioc_union_Ioc_eq_Ioc hs.1 hs.2).symm
        have hsp : ∫ u in Ioc 0 t, γ.v u ∂volume =
            (∫ u in Ioc 0 s, γ.v u ∂volume) + (∫ u in Ioc s t, γ.v u ∂volume) := by
          rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hv_int.mono_set (Ioc_subset_Ioc_right hs.2))
            (hv_int.mono_set (Ioc_subset_Ioc_left hs.1))]
        calc x₀ - γ.γ s
            = (y + ∫ u in Ioc 0 t, γ.v u ∂volume) - (y + ∫ u in Ioc 0 s, γ.v u ∂volume) :=
                congrArg₂ (· - ·) h1 h2
          _ = ∫ u in Ioc s t, γ.v u ∂volume := by rw [hsp]; abel
      rw [hsub_eq]
      -- Cauchy–Schwarz on `Ioc s t ⊆ Ioc 0 t`.
      set I_val := ∫ u in Ioc 0 t, hjNormSq (γ.v u) ∂volume
      have hI_nn : 0 ≤ I_val := integral_nonneg fun _ ↦ hjNormSq_nonneg _
      have hcoord : ∀ i : Fin d, ((∫ u in Ioc s t, γ.v u ∂volume) i) ^ 2 ≤
          t * ∫ u in Ioc 0 t, (γ.v u i) ^ 2 ∂volume := fun i ↦ by
        have hi_eq : (∫ u in Ioc s t, γ.v u ∂volume) i = ∫ u in Ioc s t, γ.v u i ∂volume :=
          ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm
            (hv_int.mono_set (Ioc_subset_Ioc_left hs.1))).symm
        rw [hi_eq]
        have hi_int : Integrable (fun u ↦ γ.v u i) (volume.restrict (Ioc s t)) :=
          (ContinuousLinearMap.proj (R := ℝ) i).integrable_comp
            (hv_int.mono_set (Ioc_subset_Ioc_left hs.1))
        have hi2_int : IntegrableOn (fun u ↦ (γ.v u i) ^ 2) (Ioc 0 t) volume :=
          (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
            (((continuous_apply i).pow 2).comp_aestronglyMeasurable
              (γ.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have h1 := (abs_le_norm_pi (γ.v u) i).trans
                  ((norm_le_hjNorm _).trans (hM u (Ioc_subset_Icc_self hu)))
                exact (sq_abs (γ.v u i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h1 2))
        have hlen : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hst_bd : (∫ u in Ioc s t, γ.v u i ∂volume) ^ 2 ≤
            (t - s) * ∫ u in Ioc s t, (γ.v u i) ^ 2 ∂volume := by
          by_cases hst0 : t - s = 0
          · have heq : s = t := by linarith
            subst heq; simp
          · have hst_pos : 0 < t - s := lt_of_le_of_ne hlen (Ne.symm hst0)
            let a := (∫ u in Ioc s t, γ.v u i ∂volume) / (t - s)
            have hnn := integral_nonneg (μ := volume.restrict (Ioc s t))
              (f := fun u ↦ (γ.v u i - a) ^ 2) (fun _ ↦ sq_nonneg _)
            have hf : (fun u ↦ (γ.v u i - a) ^ 2) =
                fun u ↦ (γ.v u i) ^ 2 - (2 * a) * γ.v u i + a ^ 2 := funext fun _ ↦ by ring
            have hi2_st : Integrable (fun u ↦ (γ.v u i) ^ 2) (volume.restrict (Ioc s t)) :=
              hi2_int.mono_set (Ioc_subset_Ioc_left hs.1)
            have hsub_st : Integrable (fun u ↦ (γ.v u i) ^ 2 - (2 * a) * γ.v u i)
                (volume.restrict (Ioc s t)) := hi2_st.sub (hi_int.const_mul (2 * a))
            have hca : Integrable (fun _ : ℝ ↦ a ^ 2) (volume.restrict (Ioc s t)) :=
              integrableOn_const (by exact measure_Ioc_lt_top.ne)
            have hexp : ∫ u in Ioc s t, (γ.v u i - a) ^ 2 ∂volume =
                (∫ u in Ioc s t, (γ.v u i) ^ 2 ∂volume) -
                2 * a * (∫ u in Ioc s t, γ.v u i ∂volume) + a ^ 2 * (t - s) := by
              rw [hf, integral_add hsub_st hca,
                integral_sub hi2_st (hi_int.const_mul (2 * a)),
                integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal hlen, smul_eq_mul, mul_comm (t - s) (a ^ 2)]
            have hnn' := hnn.trans_eq hexp
            have hm := mul_le_mul_of_nonneg_left hnn' hst_pos.le
            have hsimp : (t - s) * (-2 * a * (∫ u in Ioc s t, γ.v u i ∂volume) + a ^ 2 * (t - s)) =
                -(∫ u in Ioc s t, γ.v u i ∂volume) ^ 2 := by
              dsimp only [a]; field_simp [hst_pos.ne']; ring
            linarith only [hm, hsimp]
        have hmono : ∫ u in Ioc s t, (γ.v u i) ^ 2 ∂volume ≤
            ∫ u in Ioc 0 t, (γ.v u i) ^ 2 ∂volume :=
          setIntegral_mono_set hi2_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (show Ioc s t ⊆ Ioc 0 t from Ioc_subset_Ioc_left hs.1).eventuallyLE
        exact hst_bd.trans (mul_le_mul (by linarith only [hs.1]) hmono
          (integral_nonneg fun _ ↦ sq_nonneg _) ht.le)
      have hsq_le : hjNormSq (∫ u in Ioc s t, γ.v u ∂volume) ≤ t * I_val := by
        calc hjNormSq (∫ u in Ioc s t, γ.v u ∂volume)
            = ∑ i : Fin d, ((∫ u in Ioc s t, γ.v u ∂volume) i) ^ 2 := rfl
          _ ≤ ∑ i : Fin d, (t * ∫ u in Ioc 0 t, (γ.v u i) ^ 2 ∂volume) :=
              Finset.sum_le_sum fun i _ ↦ hcoord i
          _ = t * I_val := by
              rw [← Finset.mul_sum]; congr 1
              exact (integral_finsetSum _ fun i _ ↦
                (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
                  (((continuous_apply i).pow 2).comp_aestronglyMeasurable
                    (γ.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                      have h1 := (abs_le_norm_pi (γ.v u) i).trans
                        ((norm_le_hjNorm _).trans (hM u (Ioc_subset_Icc_self hu)))
                      exact (sq_abs (γ.v u i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h1 2))
                ).symm
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_mul ht.le I_val)
  set I_val := ∫ u in Ioc 0 t, hjNormSq (γ.v u) ∂volume
  have hI_nn : 0 ≤ I_val := integral_nonneg fun _ ↦ hjNormSq_nonneg _
  have hI_bd : I_val ≤ C_E * t := by
    have hge := curveAction_ge hL ht.le γ
    have hlip_xy := (abs_le.mp (hu_lip x₀ y)).2
    have hdisp0 := hdisp_bd 0 ⟨le_rfl, ht.le⟩
    rw [γ.init] at hdisp0
    have hyoung : K * (Real.sqrt t * Real.sqrt I_val) ≤
        (c₁ / 2) * I_val + (K ^ 2 / (2 * c₁)) * t := by
      have hsq : 0 ≤ (c₁ * Real.sqrt I_val - K * Real.sqrt t) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt I_val ^ 2 = I_val := Real.sq_sqrt hI_nn
      have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hA : (c₁ / 2) * I_val = c₁ ^ 2 * I_val / (2 * c₁) := by field_simp [hc₁.ne']
      have hB : (K ^ 2 / (2 * c₁)) * t = K ^ 2 * t / (2 * c₁) := by ring
      rw [hA, hB, ← add_div, le_div_iff₀ (by positivity : 0 < 2 * c₁)]
      nlinarith only [hsq, h1, h2, hc₁]
    have hδ1 : δ_opt ≤ 1 := min_le_right _ _
    have hnegc : -c ≤ |c| := neg_le_abs c
    have h1 : c₁ * I_val ≤ (c₁ / 2) * I_val + (K ^ 2 / (2 * c₁) + C₁ + |c| + 1) * t := by
      nlinarith only [hge, hopt, hlip_xy, hdisp0, hyoung, hδ1, hnegc, ht, hK]
    dsimp only [C_E]
    have h2 : (c₁ / 2) * I_val ≤ (K ^ 2 / (2 * c₁) + C₁ + |c| + 1) * t := by linarith only [h1]
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / c₁)
    have hcan : (2 / c₁) * ((c₁ / 2) * I_val) = I_val := by field_simp [hc₁.ne']
    linarith only [hm, hcan]
  have hdisp_t : ∀ s ∈ Icc (0 : ℝ) t, hjNorm (x₀ - γ.γ s) ≤ Real.sqrt C_E * t := fun s hs ↦ by
    have h1 := hdisp_bd s hs
    have h2 : Real.sqrt I_val ≤ Real.sqrt C_E * Real.sqrt t :=
      (Real.sqrt_le_sqrt hI_bd).trans_eq (Real.sqrt_mul hCE t)
    have hm := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg t)
    have hcan : Real.sqrt t * (Real.sqrt C_E * Real.sqrt t) = Real.sqrt C_E * t := by
      calc _ = Real.sqrt C_E * (Real.sqrt t * Real.sqrt t) := by ring
        _ = Real.sqrt C_E * t := by rw [Real.mul_self_sqrt ht.le]
    linarith only [h1, hm, hcan]
  have hdist_y_lt : ∀ {ρ : ℝ}, t ≤ ρ / (2 * R_v) → dist y x₀ < ρ := fun {ρ} htr ↦ by
    by_cases hd0 : d = 0
    · subst hd0
      have heq : y = x₀ := Subsingleton.elim _ _
      subst heq; rw [dist_self]
      have hpos : 0 < ρ := by
        have hm := (le_div_iff₀ (by positivity : 0 < 2 * R_v)).mp htr
        nlinarith only [hm, ht, hRv]
      exact hpos
    · rw [dist_eq_norm, norm_sub_rev]
      have h1 := (norm_le_hjNorm (x₀ - y)).trans
        (by simpa [γ.init] using hdisp_t 0 ⟨le_rfl, ht.le⟩)
      have hm := (le_div_iff₀ (by positivity : 0 < 2 * R_v)).mp htr
      have hsd : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_one.symm.le.trans
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.pos_of_ne_zero hd0))
      have h2 : Real.sqrt C_E ≤ R_v := by dsimp [R_v]; nlinarith only [hsd, Real.sqrt_nonneg C_E]
      nlinarith only [h1, hm, h2, ht, hRv]
  have hmin_y : u x₀ - u y ≤ φ x₀ - φ y := by
    have hmem : y ∈ Metric.ball x₀ ρ₁ := hdist_y_lt
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have := hmin_ball hmem; change u x₀ - φ x₀ ≤ u y - φ y at this; linarith only [this]
  have hφ_err : φ x₀ - φ y ≤ dotCLM q (x₀ - y) + (ε / 4) * t := by
    have hmem : y ∈ Metric.ball x₀ ρ₂ := hdist_y_lt
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hdot_neg : dotCLM q (y - x₀) = -dotCLM q (x₀ - y) := by
      rw [show y - x₀ = -(x₀ - y) by abel, map_neg]
    have hnorm_y : ‖y - x₀‖ ≤ R_v * t := by
      by_cases hd0 : d = 0
      · subst hd0
        have heq : y = x₀ := Subsingleton.elim _ _
        subst heq; rw [sub_self, norm_zero]; positivity
      · rw [norm_sub_rev]
        have h0 := (norm_le_hjNorm (x₀ - y)).trans
          (by simpa [γ.init] using hdisp_t 0 ⟨le_rfl, ht.le⟩)
        have hsd : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
          Real.sqrt_one.symm.le.trans
            (Real.sqrt_le_sqrt (by exact_mod_cast Nat.pos_of_ne_zero hd0))
        have h2 : Real.sqrt C_E ≤ R_v := by dsimp [R_v]; nlinarith only [hsd, Real.sqrt_nonneg C_E]
        exact h0.trans (mul_le_mul_of_nonneg_right h2 ht.le)
    have hfr : ε / (4 * R_v) * ‖y - x₀‖ ≤ (ε / 4) * t := by
      calc ε / (4 * R_v) * ‖y - x₀‖
          ≤ ε / (4 * R_v) * (R_v * t) := mul_le_mul_of_nonneg_left hnorm_y (by positivity)
        _ = (ε / 4) * t := by field_simp [hRv.ne']
    have h1' : -(ε / (4 * R_v) * ‖y - x₀‖) ≤ φ y - φ x₀ - dotCLM q (y - x₀) := by
      simpa only [Real.norm_eq_abs] using (abs_le.mp (hφ_o hmem)).1
    linarith only [h1', hdot_neg, hfr]
  have hdot_int : dotCLM q (x₀ - y) = ∫ s in Ioc 0 t, dotProduct q (γ.v s) ∂volume := by
    have hsub : x₀ - y = ∫ s in Ioc 0 t, γ.v s ∂volume := by
      have h := γ.integral_eq t ⟨ht.le, le_rfl⟩; rw [γ.term] at h
      exact (eq_sub_of_add_eq' h.symm).symm
    rw [hsub, ← (dotCLM q).integral_comp_comm hv_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ rfl
  have hL_err : curveAction L γ ≥ ∫ s in Ioc 0 t, L x₀ (γ.v s) ∂volume - (ε / 4) * t := by
    have hL0_int : IntegrableOn (fun s ↦ L x₀ (γ.v s)) (Ioc 0 t) volume := by
      have hmeas : AEStronglyMeasurable (fun s ↦ L x₀ (γ.v s)) (volume.restrict (Ioc 0 t)) :=
        hL.cont.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.prodMk
            (γ.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
      refine (integrableOn_const (C := max (c₂ * M ^ 2 + C₂) C₁)
        (by exact measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hv_sq : hjNormSq (γ.v s) ≤ M ^ 2 := by
        rw [← hjNorm_sq]; exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2
      rw [Real.norm_eq_abs]
      refine abs_le.mpr ⟨?_,
        (hL.quad_hi x₀ (γ.v s)).trans (le_trans
          (add_le_add_left (mul_le_mul_of_nonneg_left hv_sq hL.hc₂) C₂) (le_max_left _ _))⟩
      have h1 := hL.quad_lo x₀ (γ.v s)
      have h2 := mul_nonneg hL.hc₁.le (hjNormSq_nonneg (γ.v s))
      have h3 : C₁ ≤ max (c₂ * M ^ 2 + C₂) C₁ := le_max_right _ _
      linarith only [h1, h2, h3]
    have hi1_t : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 0 t)) :=
      integrableOn_const (by exact measure_Ioc_lt_top.ne)
    have hsq_t : Integrable (fun s : ℝ ↦ hjNormSq (γ.v s)) (volume.restrict (Ioc 0 t)) := hv_sq_int
    have hsub_t : Integrable (fun s : ℝ ↦ K_x * (Real.sqrt C_E * t) * (1 + hjNormSq (γ.v s)))
        (volume.restrict (Ioc 0 t)) := (hi1_t.add hsq_t).const_mul _
    have hL0_t : Integrable (fun s : ℝ ↦ L x₀ (γ.v s)) (volume.restrict (Ioc 0 t)) := hL0_int
    have hm := setIntegral_mono_on (hL0_t.sub hsub_t) (integrable_curveAction hL γ)
      measurableSet_Ioc fun s hs ↦ by
        have h1 := (abs_le.mp (hL.lip_x (γ.γ s) x₀ (γ.v s))).1
        have h2 := hdisp_t s (Ioc_subset_Icc_self hs); rw [hjNorm_sub_comm] at h2
        have hm2 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg hL.hKx (show 0 ≤ 1 + hjNormSq (γ.v s) by linarith [hjNormSq_nonneg (γ.v s)]))
        change L x₀ (γ.v s) - K_x * (Real.sqrt C_E * t) * (1 + hjNormSq (γ.v s)) ≤
          L (γ.γ s) (γ.v s)
        linarith only [h1, hm2]
    have hlhs : ∫ s in Ioc (0 : ℝ) t,
          (L x₀ (γ.v s) - K_x * (Real.sqrt C_E * t) * (1 + hjNormSq (γ.v s))) ∂volume =
        (∫ s in Ioc (0 : ℝ) t, L x₀ (γ.v s) ∂volume) -
          K_x * (Real.sqrt C_E * t) * (t + I_val) := by
      rw [integral_sub hL0_t hsub_t, integral_const_mul, integral_add hi1_t hsq_t,
        setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht.le, smul_eq_mul, mul_one]
    have hm' := hlhs.symm.trans_le hm
    have hbd_t : K_x * (Real.sqrt C_E * t) * (t + I_val) ≤ (ε / 4) * t := by
      have h1 : t + I_val ≤ (1 + C_E) * t := by linarith only [hI_bd]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K_x * (Real.sqrt C_E * t))
      have ht_bd : t ≤ ε / (4 * (K_x * (1 + C_E) * Real.sqrt C_E + 1)) := min_le_right _ _
      have hmul := (le_div_iff₀ (by positivity :
        0 < 4 * (K_x * (1 + C_E) * Real.sqrt C_E + 1))).mp ht_bd
      nlinarith only [h2, hmul, ht, hL.hKx, hCE]
    change (∫ s in Ioc (0 : ℝ) t, L x₀ (γ.v s) ∂volume) - (ε / 4) * t ≤ curveAction L γ
    change _ ≤ curveAction L γ at hm'
    linarith only [hm', hbd_t]
  have hfy_int : (∫ s in Ioc 0 t, dotProduct q (γ.v s) ∂volume) -
      (∫ s in Ioc 0 t, L x₀ (γ.v s) ∂volume) ≤ t * legendreHam L x₀ q := by
    have hq_int : IntegrableOn (fun s ↦ dotProduct q (γ.v s)) (Ioc 0 t) volume :=
      ((dotCLM q).integrable_comp hv_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hL0_int : IntegrableOn (fun s ↦ L x₀ (γ.v s)) (Ioc 0 t) volume := by
      have hmeas : AEStronglyMeasurable (fun s ↦ L x₀ (γ.v s)) (volume.restrict (Ioc 0 t)) :=
        hL.cont.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.prodMk
            (γ.meas_v.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
      refine (integrableOn_const (C := max (c₂ * M ^ 2 + C₂) C₁)
        (by exact measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hv_sq : hjNormSq (γ.v s) ≤ M ^ 2 := by
        rw [← hjNorm_sq]; exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2
      rw [Real.norm_eq_abs]
      refine abs_le.mpr ⟨?_,
        (hL.quad_hi x₀ (γ.v s)).trans (le_trans
          (add_le_add_left (mul_le_mul_of_nonneg_left hv_sq hL.hc₂) C₂) (le_max_left _ _))⟩
      have h1 := hL.quad_lo x₀ (γ.v s)
      have h2 := mul_nonneg hL.hc₁.le (hjNormSq_nonneg (γ.v s))
      have h3 : C₁ ≤ max (c₂ * M ^ 2 + C₂) C₁ := le_max_right _ _
      linarith only [h1, h2, h3]
    rw [← integral_sub hq_int hL0_int]
    have hm := setIntegral_mono_on (hq_int.sub hL0_int)
      (integrableOn_const (by exact measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun s _ ↦ fenchel_young_le hL x₀ q (γ.v s)
    rwa [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht.le, smul_eq_mul] at hm
  have hcomb : (c - ε) * t ≤ t * legendreHam L x₀ q := by
    have hδ_le : δ_opt ≤ ε / 4 := min_le_left _ _
    have hδt := mul_le_mul_of_nonneg_right hδ_le ht.le
    have hL' : (∫ s in Ioc 0 t, L x₀ (γ.v s) ∂volume) - (ε / 4) * t ≤ curveAction L γ := hL_err
    linarith only [hopt, hmin_y, hφ_err, hdot_int, hL', hfy_int, hδt, mul_pos hε ht]
  have hdiv : c - ε ≤ legendreHam L x₀ q := by
    nlinarith only [hcomb, ht]
  linarith only [hdiv]

/-- **Every Backward Weak KAM Solution is a Viscosity Solution of `H(x, Du) = c`** on `𝕋^d`!
Adapted from [fathi2008]; differs from the cited statement in formalization scope. -/
@[main_result, cite fathi2008 "Chapter VI, weak KAM viscosity solution equivalence"
  (relation := adapted)]
theorem weakKAM_isViscSol {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v c K : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hK : 0 ≤ K) (hu_cont : Continuous u)
    (hu_bdd : ∀ y, |u y| ≤ B_u)
    (hu_lip : ∀ x y, |u x - u y| ≤ K * hjNorm (x - y))
    (hfix : ∀ t ≥ (0 : ℝ), ∀ x, laxOleinik L t u x + c * t = u x) :
    IsViscSol (fun x _ q ↦ legendreHam L x q - c) u :=
  ⟨hu_cont,
    weakKAM_isViscSub hL hu_bdd (fun t ht x ↦ (hfix t ht.le x).symm.le),
    weakKAM_isViscSuper hL hK hu_bdd hu_lip hfix⟩

/-- **Mañé Critical Value Equals the LPV Effective Hamiltonian `H̄(0)`** for ALL `d : ℕ`!
Adapted from [fathi2008]; differs from the cited statement in formalization scope. -/
@[main_result, cite fathi2008 "Chapter VI, Mane critical value equals LPV effective Hamiltonian"
  (relation := adapted)]
theorem mane_const_eq_lpvEffHam {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v c K : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hK : 0 ≤ K) (hu_cont : Continuous u)
    (hu_per : IsPeriodicZd u) (hu_bdd : ∀ y, |u y| ≤ B_u)
    (hu_lip : ∀ x y, |u x - u y| ≤ K * hjNorm (x - y))
    (hfix : ∀ t ≥ (0 : ℝ), ∀ x, laxOleinik L t u x + c * t = u x) :
    lpvEffHam (legendreHam L) 0 = c := by
  have hsol := weakKAM_isViscSol hL hK hu_cont hu_bdd hu_lip hfix
  refine lpvEffHam_eq_of_corrector hK (legendreHam_continuous hL) hu_cont hu_per hu_lip ?_
  simpa only [zero_add] using hsol

/-- **Left-Endpoint Perturbation Bound for `minAction L 1`:**
shifting a `1`-step curve `c` by `(1 - s) • (y₂ - y₁)` moves its initial point from `y₁` to `y₂`
while keeping its terminal point `x` fixed, changing its action by at most
`(K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)) * hjNorm (y₂ - y₁)`. -/
private theorem minAction_one_lip_left_of_energy {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    {y₁ y₂ x : Fin d → ℝ} (c : PWC1Curve 1 y₁ x)
    (hE : ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume ≤ E₀)
    (hw : hjNorm (y₂ - y₁) ≤ 1) :
    minAction L 1 y₂ x ≤ curveAction L c +
      (K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)) * hjNorm (y₂ - y₁) := by
  let w := y₂ - y₁
  obtain ⟨M, hM⟩ := c.bdd_v
  let c' : PWC1Curve 1 y₂ x :=
    { γ := fun s ↦ c.γ s + (1 - s) • w
      v := fun s ↦ c.v s + (-w)
      cont_γ := c.cont_γ.add ((continuous_const.sub continuous_id).smul
        continuous_const).continuousOn
      meas_v := c.meas_v.add aestronglyMeasurable_const
      bdd_v := ⟨M + hjNorm w, fun s hs ↦
        (hjNorm_add_le _ _).trans (by rw [hjNorm_neg]; exact add_le_add (hM s hs) le_rfl)⟩
      init := by simp [c.init, w]
      term := by simp [c.term]
      integral_eq := fun s hs ↦ by
        have hv_int : IntegrableOn c.v (Ioc 0 s) volume :=
          (integrableOn_const (C := M) (by exact measure_Ioc_lt_top.ne)).mono'
            (c.meas_v.mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc_right hs.2)) le_rfl))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                exact (norm_le_hjNorm _).trans (hM r ⟨hr.1.le, hr.2.trans hs.2⟩))
        have hconst : Integrable (fun _ : ℝ ↦ -w) (volume.restrict (Ioc 0 s)) :=
          integrableOn_const (by exact measure_Ioc_lt_top.ne)
        rw [integral_add hv_int hconst, setIntegral_const, Measure.real, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal hs.1, c.integral_eq s hs, sub_smul, one_smul,
          smul_neg]
        dsimp only [w]; abel }
  have hle : minAction L 1 y₂ x ≤ curveAction L c' :=
    csInf_le (bddBelow_minAction hL zero_le_one y₂ x) ⟨c', mem_univ _, rfl⟩
  have hsq_int : IntegrableOn (fun s ↦ hjNormSq (c.v s)) (Ioc 0 1) volume :=
    (integrableOn_const (C := M ^ 2) (by exact measure_Ioc_lt_top.ne)).mono'
      ((continuous_hjNormSq.comp_aestronglyMeasurable c.meas_v).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hjNormSq_nonneg _), ← hjNorm_sq]
          exact pow_le_pow_left₀ (hjNorm_nonneg _) (hM s (Ioc_subset_Icc_self hs)) 2)
  have hnorm_int : IntegrableOn (fun s ↦ hjNorm (c.v s)) (Ioc 0 1) volume :=
    (integrableOn_const (C := M) (by exact measure_Ioc_lt_top.ne)).mono'
      ((continuous_hjNorm.comp_aestronglyMeasurable c.meas_v).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hjNorm_nonneg _)]
          exact hM s (Ioc_subset_Icc_self hs))
  have hnorm_bd : ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume ≤ Real.sqrt E₀ := by
    by_cases hE0 : E₀ = 0
    · subst hE0
      have h0 := integral_nonneg (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (f := fun s ↦ hjNormSq (c.v s)) (fun _ ↦ hjNormSq_nonneg _)
      have heq0 : ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume = 0 := le_antisymm hE h0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hq : ∀ s : ℝ, hjNorm (c.v s) ≤ hjNormSq (c.v s) / (4 * ε) + ε := fun s ↦ by
        rw [← hjNorm_sq]
        have hsq' : 4 * ε * hjNorm (c.v s) ≤ hjNorm (c.v s) ^ 2 + 4 * ε ^ 2 := by
          nlinarith [sq_nonneg (hjNorm (c.v s) - 2 * ε)]
        have hdiv : hjNorm (c.v s) - ε ≤ hjNorm (c.v s) ^ 2 / (4 * ε) :=
          (le_div_iff₀ (by positivity : 0 < 4 * ε)).mpr (by linarith only [hsq'])
        linarith only [hdiv]
      have hsq_d : Integrable (fun s ↦ hjNormSq (c.v s) / (4 * ε)) (volume.restrict (Ioc 0 1)) :=
        hsq_int.div_const (4 * ε)
      have hc_e : Integrable (fun _ : ℝ ↦ ε) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const (by exact measure_Ioc_lt_top.ne)
      have hm := setIntegral_mono_on hnorm_int (hsq_d.add hc_e) measurableSet_Ioc fun s _ ↦ hq s
      have hrhs : ∫ s in Ioc (0 : ℝ) 1, (hjNormSq (c.v s) / (4 * ε) + ε) ∂volume =
          (∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) / (4 * ε) + ε := by
        calc _ = ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) / (4 * ε) ∂volume +
                 ∫ _s in Ioc (0 : ℝ) 1, ε ∂volume := integral_add hsq_d hc_e
          _ = _ := by
              rw [integral_div, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
      have hm' := hm.trans_eq hrhs
      rw [heq0, zero_div, zero_add] at hm'
      simpa only [Real.sqrt_zero, zero_add] using hm'
    · have hEpos : 0 < E₀ := lt_of_le_of_ne hE₀ (Ne.symm hE0)
      have hrt : 0 < Real.sqrt E₀ := Real.sqrt_pos.mpr hEpos
      have hpt : ∀ s : ℝ, hjNorm (c.v s) ≤
          (hjNormSq (c.v s) / (2 * Real.sqrt E₀) + Real.sqrt E₀ / 2) := fun s ↦ by
        rw [← hjNorm_sq]
        have h1 : 0 ≤ (hjNorm (c.v s) - Real.sqrt E₀) ^ 2 := sq_nonneg _
        have h2 : Real.sqrt E₀ ^ 2 = E₀ := Real.sq_sqrt hE₀
        rw [div_add_div _ _ (by positivity : 2 * Real.sqrt E₀ ≠ 0) (by norm_num),
          le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt E₀ * 2)]
        nlinarith only [h1, h2, hrt]
      have hsq_d : Integrable (fun s ↦ hjNormSq (c.v s) / (2 * Real.sqrt E₀))
          (volume.restrict (Ioc 0 1)) := hsq_int.div_const _
      have hc_e : Integrable (fun _ : ℝ ↦ Real.sqrt E₀ / 2) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const (by exact measure_Ioc_lt_top.ne)
      have hm := setIntegral_mono_on hnorm_int (hsq_d.add hc_e) measurableSet_Ioc fun s _ ↦ hpt s
      have hrhs : ∫ s in Ioc (0 : ℝ) 1,
            (hjNormSq (c.v s) / (2 * Real.sqrt E₀) + Real.sqrt E₀ / 2) ∂volume =
          (∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) / (2 * Real.sqrt E₀) +
            Real.sqrt E₀ / 2 := by
        calc _ = ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) / (2 * Real.sqrt E₀) ∂volume +
                 ∫ _s in Ioc (0 : ℝ) 1, (Real.sqrt E₀ / 2) ∂volume := integral_add hsq_d hc_e
          _ = _ := by
              rw [integral_div, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
      have hm' := hm.trans_eq hrhs
      have hE_div : (∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) / (2 * Real.sqrt E₀) ≤
          Real.sqrt E₀ / 2 := by
        calc _ ≤ E₀ / (2 * Real.sqrt E₀) := div_le_div_of_nonneg_right hE (by positivity)
          _ = Real.sqrt E₀ / 2 := by field_simp [hrt.ne']; exact (Real.sq_sqrt hE₀).symm
      linarith only [hm', hE_div]
  have hdiff_pt : ∀ s ∈ Ioc (0 : ℝ) 1,
      L (c'.γ s) (c'.v s) - L (c.γ s) (c.v s) ≤
        (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) * hjNorm w := fun s hs ↦ by
    have hsplit : L (c'.γ s) (c'.v s) - L (c.γ s) (c.v s) =
        (L (c.γ s + (1 - s) • w) (c.v s + (-w)) - L (c.γ s + (1 - s) • w) (c.v s)) +
        (L (c.γ s + (1 - s) • w) (c.v s) - L (c.γ s) (c.v s)) := by dsimp [c']; ring
    rw [hsplit]
    have ha := (le_abs_self _).trans (hL.lip_v (c.γ s + (1 - s) • w) (c.v s) (-w))
    rw [hjNorm_neg] at ha
    have ha' : K_v * (1 + hjNorm (c.v s) + hjNorm w) * hjNorm w ≤
        K_v * (2 + hjNorm (c.v s)) * hjNorm w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hw]) hL.hKv)
        (hjNorm_nonneg w)
    have hb := (le_abs_self _).trans (hL.lip_x (c.γ s + (1 - s) • w) (c.γ s) (c.v s))
    rw [add_sub_cancel_left, hjNorm_smul, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hb
    have hb' : K_x * (1 + hjNormSq (c.v s)) * ((1 - s) * hjNorm w) ≤
        K_x * (1 + hjNormSq (c.v s)) * hjNorm w :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hjNorm_nonneg w) (by linarith [hs.1]))
        (mul_nonneg hL.hKx (by linarith [hjNormSq_nonneg (c.v s)]))
    linarith only [ha, ha', hb, hb']
  have hint_rhs : IntegrableOn
      (fun s ↦ (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) * hjNorm w)
      (Ioc 0 1) volume :=
    ((((integrableOn_const (by exact measure_Ioc_lt_top.ne)).add hsq_int).const_mul K_x).add
      (((integrableOn_const (by exact measure_Ioc_lt_top.ne)).add hnorm_int).const_mul K_v))
      |>.mul_const _
  have hact_diff : curveAction L c' - curveAction L c ≤
      (K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)) * hjNorm w := by
    unfold curveAction
    rw [← integral_sub (integrable_curveAction hL c') (integrable_curveAction hL c)]
    have hm := setIntegral_mono_on
      ((integrable_curveAction hL c').sub (integrable_curveAction hL c))
      hint_rhs measurableSet_Ioc hdiff_pt
    have hi1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 0 1)) :=
      integrableOn_const (by exact measure_Ioc_lt_top.ne)
    have hi2 : Integrable (fun _ : ℝ ↦ (2 : ℝ)) (volume.restrict (Ioc 0 1)) :=
      integrableOn_const (by exact measure_Ioc_lt_top.ne)
    have hsq_i : Integrable (fun s : ℝ ↦ hjNormSq (c.v s)) (volume.restrict (Ioc 0 1)) := hsq_int
    have hnm_i : Integrable (fun s : ℝ ↦ hjNorm (c.v s)) (volume.restrict (Ioc 0 1)) := hnorm_int
    have hA : ∫ s in Ioc (0 : ℝ) 1, K_x * (1 + hjNormSq (c.v s)) ∂volume =
        K_x * (1 + ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) := by
      rw [integral_const_mul, integral_add hi1 hsq_i, setIntegral_const, Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
    have hB : ∫ s in Ioc (0 : ℝ) 1, K_v * (2 + hjNorm (c.v s)) ∂volume =
        K_v * (2 + ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume) := by
      rw [integral_const_mul, integral_add hi2 hnm_i, setIntegral_const, Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
    have hAB : ∫ s in Ioc (0 : ℝ) 1,
          (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) ∂volume =
        (∫ s in Ioc (0 : ℝ) 1, K_x * (1 + hjNormSq (c.v s)) ∂volume) +
        (∫ s in Ioc (0 : ℝ) 1, K_v * (2 + hjNorm (c.v s)) ∂volume) :=
      integral_add ((hi1.add hsq_i).const_mul K_x) ((hi2.add hnm_i).const_mul K_v)
    have hrhs_eq : ∫ s in Ioc (0 : ℝ) 1,
          (K_x * (1 + hjNormSq (c.v s)) + K_v * (2 + hjNorm (c.v s))) * hjNorm w ∂volume =
        (K_x * (1 + ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) +
         K_v * (2 + ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume)) * hjNorm w := by
      rw [integral_mul_const, hAB, hA, hB]
    have hbd_coef :
        (K_x * (1 + ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume) +
         K_v * (2 + ∫ s in Ioc (0 : ℝ) 1, hjNorm (c.v s) ∂volume)) * hjNorm w ≤
        (K_x * (1 + E₀) + K_v * (2 + Real.sqrt E₀)) * hjNorm w :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hE]) hL.hKx)
          (mul_le_mul_of_nonneg_left (by linarith only [hnorm_bd]) hL.hKv))
        (hjNorm_nonneg w)
    exact (hm.trans_eq hrhs_eq).trans hbd_coef
  linarith only [hle, hact_diff]

/-- Local continuity of `y ↦ minAction L 1 y x` on every closed ball `{y | hjNorm (y - x) ≤ R}`. -/
theorem minAction_one_continuousOn_left {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    (x : Fin d → ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    ContinuousOn (fun y ↦ minAction L 1 y x) {y | hjNorm (y - x) ≤ R} := by
  have hc₁ : 0 < c₁ := hL.hc₁
  have hc₂ : 0 ≤ c₂ := hL.hc₂
  have hC₁ : 0 ≤ C₁ := hL.hC₁
  have hC₂ : 0 ≤ C₂ := hL.hC₂
  have hKx : 0 ≤ K_x := hL.hKx
  have hKv : 0 ≤ K_v := hL.hKv
  let E_R : ℝ := (c₂ * R ^ 2 + C₂ + C₁ + 1) / c₁
  have hER : 0 ≤ E_R := by dsimp [E_R]; positivity
  let K_R : ℝ := K_x * (1 + E_R) + K_v * (2 + Real.sqrt E_R)
  have hKR : 0 ≤ K_R := by dsimp [K_R]; positivity
  have hstep : ∀ y₁, hjNorm (y₁ - x) ≤ R → ∀ y₂, hjNorm (y₂ - y₁) ≤ 1 →
      minAction L 1 y₂ x ≤ minAction L 1 y₁ x + K_R * hjNorm (y₂ - y₁) := fun y₁ hy₁ y₂ h12 ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' := min ε 1
    have hε' : 0 < ε' := by positivity
    have hne : (curveAction L '' (univ : Set (PWC1Curve 1 y₁ x))).Nonempty :=
      ⟨_, PWC1Curve.line zero_lt_one y₁ x, mem_univ _, rfl⟩
    obtain ⟨_, ⟨c, _, rfl⟩, hc_lt⟩ := exists_lt_of_csInf_lt hne
      (show minAction L 1 y₁ x < minAction L 1 y₁ x + ε' by linarith only [hε'])
    have hline : minAction L 1 y₁ x ≤ c₂ * R ^ 2 + C₂ := by
      have h1 := minAction_le_quad hL zero_lt_one y₁ x
      rw [div_one, mul_one, hjNormSq_sub_comm] at h1
      have hsq : hjNormSq (y₁ - x) ≤ R ^ 2 := by
        rw [← hjNorm_sq]; exact pow_le_pow_left₀ (hjNorm_nonneg _) hy₁ 2
      nlinarith only [h1, hc₂, hsq]
    have hE : ∫ s in Ioc (0 : ℝ) 1, hjNormSq (c.v s) ∂volume ≤ E_R := by
      have hge := curveAction_ge hL zero_le_one c; rw [mul_one] at hge
      have hact : curveAction L c ≤ c₂ * R ^ 2 + C₂ + 1 := by
        linarith only [hc_lt, hline, min_le_right ε 1]
      dsimp only [E_R]; rw [le_div_iff₀ hc₁]; nlinarith only [hge, hact]
    have hlip := minAction_one_lip_left_of_energy hL hER c hE h12
    linarith only [hlip, hc_lt, min_le_left ε 1]
  refine Metric.continuousOn_iff.mpr fun y₁ hy₁ ε hε ↦ ?_
  let S_d : ℝ := (K_R + 1) * (Real.sqrt (d : ℝ) + 1)
  refine ⟨min (1 / (Real.sqrt (d : ℝ) + 1)) (ε / S_d), by positivity, fun y₂ hy₂ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  have hhj : hjNorm (y₂ - y₁) ≤ 1 := by
    have h1 := hjNorm_le_sqrt_d_mul_norm (y₂ - y₁)
    have h2 : ‖y₂ - y₁‖ < 1 / (Real.sqrt (d : ℝ) + 1) := hdist.trans_le (min_le_left _ _)
    have hm := (lt_div_iff₀ (by positivity : 0 < Real.sqrt (d : ℝ) + 1)).mp h2
    nlinarith only [h1, hm, norm_nonneg (y₂ - y₁), Real.sqrt_nonneg (d : ℝ)]
  have hhj_lt : K_R * hjNorm (y₂ - y₁) < ε := by
    have h1 := hjNorm_le_sqrt_d_mul_norm (y₂ - y₁)
    have h2 : ‖y₂ - y₁‖ < ε / S_d := hdist.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (by positivity : 0 < S_d)).mp h2
    dsimp [S_d] at hm
    nlinarith only [h1, hm, norm_nonneg (y₂ - y₁), hKR, Real.sqrt_nonneg (d : ℝ)]
  rw [Real.dist_eq, abs_lt]
  have hup := hstep y₁ hy₁ y₂ hhj
  have hlo := hstep y₂ hy₂ y₁ (by rwa [hjNorm_sub_comm])
  rw [hjNorm_sub_comm y₁ y₂] at hlo
  exact ⟨by linarith only [hlo, hhj_lt], by linarith only [hup, hhj_lt]⟩

/-- **Automatic Attainment of the `1`-Step Lax–Oleinik Infimum:**
for every continuous bounded `u` and every `x ∈ ℝ^d`, there exists `y ∈ ℝ^d` such that
`laxOleinik L 1 u x = u y + minAction L 1 y x`. -/
theorem laxOleinik_one_exists_min {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hu_cont : Continuous u)
    (hu_bdd : ∀ y, |u y| ≤ B_u) (x : Fin d → ℝ) :
    ∃ y : Fin d → ℝ, laxOleinik L 1 u x = u y + minAction L 1 y x := by
  have hc₁ : 0 < c₁ := hL.hc₁
  have hC₁ : 0 ≤ C₁ := hL.hC₁
  have hC₂ : 0 ≤ C₂ := hL.hC₂
  have hBu : 0 ≤ B_u := (abs_nonneg (u x)).trans (hu_bdd x)
  let R : ℝ := Real.sqrt ((C₂ + C₁ + 2 * B_u + 1) / c₁) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B : Set (Fin d → ℝ) := {y | hjNorm (y - x) ≤ R}
  have hB_comp : IsCompact B := isCompact_hjClosedBall x R
  have hxB : x ∈ B := by simp [B, hjNorm_zero, hR]
  have hf_cont : ContinuousOn (fun y ↦ u y + minAction L 1 y x) B :=
    hu_cont.continuousOn.add (minAction_one_continuousOn_left hL x hR)
  obtain ⟨y₀, hy₀B, hy₀_min⟩ := hB_comp.exists_isMinOn ⟨x, hxB⟩ hf_cont
  refine ⟨y₀, ?_⟩
  unfold laxOleinik; rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
  refine le_antisymm (csInf_le (bddBelow_laxOleinik hL hu_bdd zero_lt_one x) ⟨y₀, rfl⟩) ?_
  refine le_csInf ⟨_, x, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  by_cases hyB : y ∈ B
  · exact hy₀_min hyB
  · change ¬ hjNorm (y - x) ≤ R at hyB; push Not at hyB
    have hsq : (C₂ + C₁ + 2 * B_u + 1) / c₁ < hjNormSq (x - y) := by
      rw [hjNormSq_sub_comm, ← hjNorm_sq]
      have h1 : Real.sqrt ((C₂ + C₁ + 2 * B_u + 1) / c₁) < hjNorm (y - x) := by
        dsimp [R] at hyB; linarith only [hyB]
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hquad := minAction_ge_quad hL zero_lt_one y x
    rw [div_one, mul_one] at hquad
    have hmul : C₂ + C₁ + 2 * B_u + 1 < c₁ * hjNormSq (x - y) :=
      (div_lt_iff₀' hc₁).mp hsq
    have hself := minAction_le_quad hL zero_lt_one x x
    rw [sub_self, hjNormSq_zero, mul_zero, zero_div, zero_add, mul_one] at hself
    have hy_lo := (abs_le.mp (hu_bdd y)).1
    have hx_hi := (abs_le.mp (hu_bdd x)).2
    have hx_ge : u y₀ + minAction L 1 y₀ x ≤ u x + minAction L 1 x x := hy₀_min hxB
    dsimp only at hx_ge ⊢
    linarith only [hquad, hmul, hself, hy_lo, hx_hi, hx_ge]

/-- **Unconditional Existence of Infinite Backward Calibrated Orbits on `𝕋^d`:**
given any continuous bounded backward weak KAM solution `u` with `T_1 u + c = u`, every
`x ∈ ℝ^d` admits an infinite backward calibrated orbit `γ : ℕ → ℝ^d` with `γ 0 = x`,
`u (γ k) = u (γ (k + 1)) + minAction L 1 (γ (k + 1)) (γ k) + c`, and telescoping action
identity (zero `hmin_att` hypothesis — proved unconditionally via `laxOleinik_one_exists_min`).
Adapted from [fathi2008]; differs from the cited statement in formalization scope. -/
@[main_result, cite fathi2008 "Section 10.3, backward calibrated orbits on d-torus"
  (relation := adapted)]
theorem weakKAM_backward_calibrated_orbit {L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {c₁ c₂ C₁ C₂ K_x K_v c : ℝ} (hL : IsQuadTonelliLag L c₁ c₂ C₁ C₂ K_x K_v)
    {u : (Fin d → ℝ) → ℝ} {B_u : ℝ} (hu_cont : Continuous u) (hu_bdd : ∀ y, |u y| ≤ B_u)
    (hfix1 : ∀ x, laxOleinik L 1 u x + c = u x)
    (x₀ : Fin d → ℝ) :
    ∃ γ : ℕ → Fin d → ℝ, γ 0 = x₀ ∧
      (∀ k : ℕ, u (γ k) = u (γ (k + 1)) + minAction L 1 (γ (k + 1)) (γ k) + c) ∧
      (∀ n : ℕ, u (γ 0) - u (γ n) =
        (∑ k ∈ Finset.range n, minAction L 1 (γ (k + 1)) (γ k)) + (n : ℝ) * c) := by
  choose next hnext using fun x ↦ laxOleinik_one_exists_min hL hu_cont hu_bdd x
  let γ : ℕ → Fin d → ℝ := fun k ↦ next^[k] x₀
  have hstep : ∀ k : ℕ, u (γ k) = u (γ (k + 1)) + minAction L 1 (γ (k + 1)) (γ k) + c := fun k ↦ by
    have h1 := hfix1 (γ k)
    have h2 := hnext (γ k)
    have h3 : γ (k + 1) = next (γ k) := Function.iterate_succ_apply' next k x₀
    rw [h3]; linarith only [h1, h2]
  have htel : ∀ n : ℕ, u (γ 0) - u (γ n) =
      (∑ k ∈ Finset.range n, minAction L 1 (γ (k + 1)) (γ k)) + (n : ℝ) * c := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]; push_cast
      linarith only [ih, hstep n]
  exact ⟨γ, rfl, hstep, htel⟩

/-- **Mechanical Tonelli Lagrangian** `L(x, v) = ½ hjNormSq v - V(x)` satisfies
`IsQuadTonelliLag` for every continuous `ℤ^d`-periodic potential `V` bounded by `M_V`. -/
theorem isQuadTonelliLag_mechanical {V : (Fin d → ℝ) → ℝ} {M_V L_V : ℝ}
    (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V)
    (hV_cont : Continuous V) (hV_per : IsPeriodicZd V)
    (hV_bdd : ∀ x, |V x| ≤ M_V)
    (hV_lip : ∀ x y, |V x - V y| ≤ L_V * hjNorm (x - y)) :
    IsQuadTonelliLag (fun x v ↦ hjNormSq v / 2 - V x) (1 / 2) (1 / 2) M_V M_V L_V 1 where
  hc₁ := by norm_num
  hc₂ := by norm_num
  hC₁ := hMV
  hC₂ := hMV
  hKx := hLV
  hKv := zero_le_one
  cont := ((continuous_hjNormSq.comp continuous_snd).div_const 2).sub
    (hV_cont.comp continuous_fst)
  per := fun _ x m ↦ by simp [hV_per x m]
  quad_lo := fun x v ↦ by linarith [(abs_le.mp (hV_bdd x)).2]
  quad_hi := fun x v ↦ by linarith [(abs_le.mp (hV_bdd x)).1]
  lip_x := fun x y v ↦ by
    rw [show hjNormSq v / 2 - V x - (hjNormSq v / 2 - V y) = V y - V x by ring]
    have h1 := hV_lip y x; rw [hjNorm_sub_comm y x] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hLV (by linarith [hjNormSq_nonneg v])) (hjNorm_nonneg _))
  lip_v := fun x v w ↦ by
    have heq : hjNormSq (v + w) / 2 - V x - (hjNormSq v / 2 - V x) =
        dotProduct v w + hjNormSq w / 2 := by
      simp only [hjNormSq, dotProduct, Pi.add_apply, Finset.sum_div]
      have : ∑ i : Fin d, (v i + w i) ^ 2 / 2 - ∑ i : Fin d, v i ^ 2 / 2 =
          ∑ i : Fin d, v i * w i + ∑ i : Fin d, w i ^ 2 / 2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith only [this]
    rw [heq, one_mul]
    have hcs := abs_dotProduct_le_hjNorm v w
    have hnn_w : 0 ≤ hjNormSq w / 2 := div_nonneg (hjNormSq_nonneg w) (by norm_num)
    have hsq_term : |hjNormSq w / 2| = hjNorm w ^ 2 / 2 := by
      rw [abs_of_nonneg hnn_w, ← hjNorm_sq]
    have htri : |dotProduct v w + hjNormSq w / 2| ≤ hjNorm v * hjNorm w + hjNorm w ^ 2 / 2 :=
      (abs_add_le _ _).trans (add_le_add hcs hsq_term.le)
    have h1 : hjNorm v * hjNorm w + hjNorm w ^ 2 / 2 ≤
        (1 + hjNorm v + hjNorm w) * hjNorm w := by
      nlinarith [hjNorm_nonneg w, sq_nonneg (hjNorm w)]
    exact htri.trans h1

/-- Exact Legendre dual of the mechanical Lagrangian:
`legendreHam (fun x v ↦ hjNormSq v / 2 - V x) x p = hjNormSq p / 2 + V x`. -/
theorem legendreHam_mechanical (V : (Fin d → ℝ) → ℝ) (x p : Fin d → ℝ) :
    legendreHam (fun x v ↦ hjNormSq v / 2 - V x) x p = hjNormSq p / 2 + V x := by
  have hcomplete : ∀ v : Fin d → ℝ,
      dotProduct p v - (hjNormSq v / 2 - V x) =
        hjNormSq p / 2 + V x - hjNormSq (p - v) / 2 := fun v ↦ by
    simp only [hjNormSq, dotProduct, Pi.sub_apply, Finset.sum_div]
    have : ∑ i : Fin d, p i * v i - ∑ i : Fin d, v i ^ 2 / 2 =
        ∑ i : Fin d, p i ^ 2 / 2 - ∑ i : Fin d, (p i - v i) ^ 2 / 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith only [this]
  have hbdd : BddAbove ((fun v ↦ dotProduct p v - (hjNormSq v / 2 - V x)) '' univ) :=
    ⟨hjNormSq p / 2 + V x, by
      rintro _ ⟨v, _, rfl⟩
      dsimp only; rw [hcomplete v]; linarith [hjNormSq_nonneg (p - v)]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, p, mem_univ p, rfl⟩ ?_
    rintro _ ⟨v, _, rfl⟩
    dsimp only; rw [hcomplete v]; linarith [hjNormSq_nonneg (p - v)]
  · have h : dotProduct p p - (hjNormSq p / 2 - V x) ≤
        legendreHam (fun x v ↦ hjNormSq v / 2 - V x) x p :=
      le_csSup hbdd ⟨p, mem_univ p, rfl⟩
    rw [hcomplete p, sub_self, hjNormSq_zero] at h
    linarith only [h]

end OptimizationDynamics.PDE.HamiltonJacobi.WeakKAM
