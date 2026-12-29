/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.KrylovSafonovHarnackE2E
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Complete Krylov–Safonov Weak Harnack & Interior `C^{0,α}` Regularity for `C²` Elliptic PDEs

This module completes the Caffarelli–Cabré (1995) Chapter 4 / Krylov–Safonov (1979) regularity
theory on `Fin n → ℝ` (arbitrary `n ≥ 1`, measurable and possibly discontinuous uniformly elliptic
coefficients `λ I ⪯ A(x) ⪯ Λ I`, verified with standard axioms only):

1. **`C²` Core-Smoothed Singular Barrier (`coreBarrierProfile`, `coreBarrier`, `coreBarrierGrad`,
   `coreBarrierHess`):**
   - In the squared radial variable `s := euclSq x / R²` with `q := α / 2 ≥ 1 / 2`
     (`α := max 1 (Lam * (n - 1) / lam)`) and core threshold `s₀ := 1 / (256 * n) ∈ (0, 1 / 4)`:
     - for `s ≥ s₀`: exact Caffarelli–Cabré power `s^{-q} - 1`,
     - for `s ≤ s₀`: exact quadratic Taylor match at `s₀`.
   - `C²` everywhere on `ℝⁿ` (zero singularity at `x = 0`), vanishes identically on `∂B_R`,
     strictly decreasing on `ℝ`, bounded below by `4^q - 1 ≥ 1` on `B_{R/2}`, and satisfies
     **`Hφ x = R^α • singularBarrierHess α x`** for all `s ≥ s₀` — so
     **`0 ≤ trace (A * Hφ x)`** on ALL of `B_R \ B_{R / (16 √n)}` directly from
     `pucciMinus_le_trace_le_pucciPlus` and `pucciMinus_singularBarrierHess_nonneg`!
2. **Inscribed-Ball Cube-Growth Lemma (`cube_growth_from_singular_barrier`, Caffarelli–Cabré
   Lemma 4.5):**
   - For ANY dyadic cube `Q` (side `ℓ`, center `c_Q`) and enclosing ball `B_R(c_Q)` (`R = 4 √n ℓ`)
     with parent `Q̃ ⊆ B_{R/2}(c_Q)` and inscribed ball `B_ρ(c_Q) ⊆ Q` (`ρ = ℓ / 4`),
     proves **`volume {x ∈ Q | u x ≤ M_b * a} ≥ ε₁(n, lam, Lam) * volume Q`** unconditionally,
     discharging the Calderón–Zygmund parent-inclusion condition directly!
3. **Unconditional Weak `L^ε` & `L^p` Harnack Theorem for `C²` PDEs
   (`krylov_safonov_weak_harnack_c2`, Caffarelli–Cabré Thm. 4.8):**
   - Zero `hcube`, zero `hdiff`, zero `hCI`, zero smoothness on `A`: for ANY nonnegative `C²`
     supersolution of `tr(A(x) D²u(x)) ≤ f(x)` on `euclBall (unitCenter n) (8 √n)`, proves
     **`∀ p ∈ (0, ε), (∫⁻_{Q₀} (u⁺)^p)^(1/p) ≤ C(n, lam, Lam, p) * (inf_{Q₀} u + ‖f⁺‖_{L^n})`**
     (along with the exact weak `L^ε` tail estimate)!
4. **Unconditional Interior `C^{0,α}` Hölder Continuity Theorem for `C²` PDEs
   (`krylov_safonov_holder_c2`, Caffarelli–Cabré Prop. 4.10):**
   - Zero `hshrink`, zero `hcube`, zero smoothness on `A`: rescales `krylov_safonov_weak_harnack_c2`
     to concentric balls `euclBall z₀ r` (`σ := 1 / (16 √n)`), applies the two-sided pigeonhole
     argument to `u - m_r` and `M_r - u`, and iterates to prove
     **`osc_{B_r} u ≤ C(n, lam, Lam) * (osc_{B_R} u + R * ‖f‖_{L^n}) * (r / R)^α`**
     for ALL `r ∈ (0, R]`, plus the pointwise Hölder bound `|u x - u y| ≤ C' * (‖x - y‖ / R)^α`!

## References

* [evans2010], Chapters 6 and 9 (Fully nonlinear uniformly elliptic PDE and regularity).
* [crandallishii1992], Section 3.
-/

@[expose] public section

set_option linter.style.longFile 2300

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology MeasureTheory Finset
open scoped BigOperators ENNReal

section CoreSmoothedBarrier

variable {n : ℕ}

/-- Helper: join matching left (`Iic`) and right (`Ici`) derivatives into a global `HasDerivAt`. -/
private theorem hasDerivAt_if_le {f g : ℝ → ℝ} {s₀ d : ℝ}
    (hf : HasDerivAt f d s₀) (hg : HasDerivAt g d s₀) (heq : f s₀ = g s₀) :
    HasDerivAt (fun s ↦ if s ≤ s₀ then f s else g s) d s₀ := by
  let h : ℝ → ℝ := fun s ↦ if s ≤ s₀ then f s else g s
  have hh0 : h s₀ = f s₀ := ite_eq_left le_rfl
  have hL : Tendsto (slope h s₀) (𝓝[Iio s₀] s₀) (𝓝 d) := by
    have h1 : Tendsto (slope f s₀) (𝓝[Iio s₀] s₀) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsWithin_mono _ fun _ hs ↦ hs.ne)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsl : s ≤ s₀ := hs.le
    simp [slope, h, hsl, hh0]
  have hR : Tendsto (slope h s₀) (𝓝[Ioi s₀] s₀) (𝓝 d) := by
    have h1 : Tendsto (slope g s₀) (𝓝[Ioi s₀] s₀) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsWithin_mono _ fun _ hs ↦ hs.ne')
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hnl : ¬ s ≤ s₀ := not_le_of_gt hs
    simp [slope, h, hnl, hh0, heq]
  rw [hasDerivAt_iff_tendsto_slope, show ({s₀}ᶜ : Set ℝ) = Iio s₀ ∪ Ioi s₀ by
    ext x; exact ne_iff_lt_or_gt, nhdsWithin_union]
  exact hL.sup hR

/-- `C²` core-smoothed radial profile in `s = ‖x‖² / R²`: exact power `s^{-q} - 1` for `s ≥ s₀`
and exact quadratic Taylor polynomial match at `s₀` for `s ≤ s₀`. -/
noncomputable def coreBarrierProfile (q s₀ s : ℝ) : ℝ :=
  if s ≤ s₀ then
    (s₀ ^ (-q) - 1) - q * s₀ ^ (-q - 1) * (s - s₀) +
      (1 / 2) * q * (q + 1) * s₀ ^ (-q - 2) * (s - s₀) ^ 2
  else
    s ^ (-q) - 1

/-- First derivative of `coreBarrierProfile q s₀`. -/
noncomputable def coreBarrierProfile' (q s₀ s : ℝ) : ℝ :=
  if s ≤ s₀ then
    -q * s₀ ^ (-q - 1) + q * (q + 1) * s₀ ^ (-q - 2) * (s - s₀)
  else
    -q * s ^ (-q - 1)

/-- Second derivative of `coreBarrierProfile q s₀`. -/
noncomputable def coreBarrierProfile'' (q s₀ s : ℝ) : ℝ :=
  if s ≤ s₀ then
    q * (q + 1) * s₀ ^ (-q - 2)
  else
    q * (q + 1) * s ^ (-q - 2)

/-- First derivative identity for `coreBarrierProfile q s₀` at EVERY `s : ℝ` (`s₀ > 0`). -/
@[main_result, cite evans2010
  "Chapter 9, C1 matching of the core-smoothed singular barrier profile" (relation := adapted)]
theorem hasDerivAt_coreBarrierProfile (q : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) (s : ℝ) :
    HasDerivAt (coreBarrierProfile q s₀) (coreBarrierProfile' q s₀ s) s := by
  let fL : ℝ → ℝ := fun t ↦
    (s₀ ^ (-q) - 1) - q * s₀ ^ (-q - 1) * (t - s₀) +
      (1 / 2) * q * (q + 1) * s₀ ^ (-q - 2) * (t - s₀) ^ 2
  let fR : ℝ → ℝ := fun t ↦ t ^ (-q) - 1
  have hdL : ∀ t : ℝ, HasDerivAt fL
      (-q * s₀ ^ (-q - 1) + q * (q + 1) * s₀ ^ (-q - 2) * (t - s₀)) t := fun t ↦ by
    have ht : HasDerivAt (fun u : ℝ ↦ u - s₀) 1 t := (hasDerivAt_id t).sub_const s₀
    have h1 : HasDerivAt (fun u : ℝ ↦ q * s₀ ^ (-q - 1) * (u - s₀)) (q * s₀ ^ (-q - 1) * 1) t :=
      ht.const_mul (q * s₀ ^ (-q - 1))
    have h2 : HasDerivAt (fun u : ℝ ↦ (u - s₀) ^ 2) (2 * (t - s₀) ^ 1 * 1) t := ht.pow 2
    have h3 := h2.const_mul ((1 / 2) * q * (q + 1) * s₀ ^ (-q - 2))
    have h4 := ((hasDerivAt_const t (s₀ ^ (-q) - 1)).sub h1).add h3
    exact h4.congr_deriv (by ring)
  have hdR : ∀ {t : ℝ}, 0 < t → HasDerivAt fR (-q * t ^ (-q - 1)) t := fun {t} ht ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := -q) (Or.inl ht.ne')).sub_const 1
    exact h.congr_deriv (by ring)
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · have hfeq : coreBarrierProfile q s₀ =ᶠ[𝓝 s] fL :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ ite_eq_left ht.le
    rw [show coreBarrierProfile' q s₀ s =
      -q * s₀ ^ (-q - 1) + q * (q + 1) * s₀ ^ (-q - 2) * (s - s₀) from ite_eq_left hlt.le]
    exact (hdL s).congr_of_eventuallyEq hfeq
  · rw [show coreBarrierProfile' q s s = -q * s ^ (-q - 1) by simp [coreBarrierProfile']]
    exact hasDerivAt_if_le ((hdL s).congr_deriv (by ring)) (hdR hs₀) (by simp)
  · have hfeq : coreBarrierProfile q s₀ =ᶠ[𝓝 s] fR :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ ite_eq_right (not_le_of_gt ht)
    rw [show coreBarrierProfile' q s₀ s = -q * s ^ (-q - 1) from ite_eq_right (not_le_of_gt hgt)]
    exact (hdR (hs₀.trans hgt)).congr_of_eventuallyEq hfeq

/-- Second derivative identity for `coreBarrierProfile q s₀` at EVERY `s : ℝ` (`s₀ > 0`). -/
@[main_result, cite evans2010
  "Chapter 9, C2 matching of the core-smoothed singular barrier profile" (relation := adapted)]
theorem hasDerivAt_coreBarrierProfile' (q : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) (s : ℝ) :
    HasDerivAt (coreBarrierProfile' q s₀) (coreBarrierProfile'' q s₀ s) s := by
  let gL : ℝ → ℝ := fun t ↦ -q * s₀ ^ (-q - 1) + q * (q + 1) * s₀ ^ (-q - 2) * (t - s₀)
  let gR : ℝ → ℝ := fun t ↦ -q * t ^ (-q - 1)
  have hdL : ∀ t : ℝ, HasDerivAt gL (q * (q + 1) * s₀ ^ (-q - 2)) t := fun t ↦ by
    have ht := (hasDerivAt_id t).sub_const s₀
    have h := (hasDerivAt_const t (-q * s₀ ^ (-q - 1))).add
      (ht.const_mul (q * (q + 1) * s₀ ^ (-q - 2)))
    exact h.congr_deriv (by ring)
  have hdR : ∀ {t : ℝ}, 0 < t → HasDerivAt gR (q * (q + 1) * t ^ (-q - 2)) t := fun {t} ht ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := -q - 1) (Or.inl ht.ne')).const_mul (-q)
    exact h.congr_deriv (by
      rw [show -q - 1 - 1 = -q - 2 by ring]; ring)
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · have hfeq : coreBarrierProfile' q s₀ =ᶠ[𝓝 s] gL :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ ite_eq_left ht.le
    rw [show coreBarrierProfile'' q s₀ s = q * (q + 1) * s₀ ^ (-q - 2) from ite_eq_left hlt.le]
    exact (hdL s).congr_of_eventuallyEq hfeq
  · rw [show coreBarrierProfile'' q s s = q * (q + 1) * s ^ (-q - 2) by
      simp [coreBarrierProfile'']]
    exact hasDerivAt_if_le (hdL s) (hdR hs₀) (by simp)
  · have hfeq : coreBarrierProfile' q s₀ =ᶠ[𝓝 s] gR :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ ite_eq_right (not_le_of_gt ht)
    rw [show coreBarrierProfile'' q s₀ s = q * (q + 1) * s ^ (-q - 2) from
      ite_eq_right (not_le_of_gt hgt)]
    exact (hdR (hs₀.trans hgt)).congr_of_eventuallyEq hfeq

theorem continuous_coreBarrierProfile (q : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Continuous (coreBarrierProfile q s₀) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_coreBarrierProfile q hs₀ s).continuousAt

theorem continuous_coreBarrierProfile' (q : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Continuous (coreBarrierProfile' q s₀) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_coreBarrierProfile' q hs₀ s).continuousAt

theorem coreBarrierProfile_antitone {q s₀ : ℝ} (hq : 0 < q) (hs₀ : 0 < s₀) :
    Antitone (coreBarrierProfile q s₀) := by
  refine antitone_of_deriv_nonpos
    (fun s ↦ (hasDerivAt_coreBarrierProfile q hs₀ s).differentiableAt) fun s ↦ ?_
  rw [(hasDerivAt_coreBarrierProfile q hs₀ s).deriv]
  unfold coreBarrierProfile'
  split_ifs with hs
  · have h1 : -q * s₀ ^ (-q - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hs₀.le _)
    have h2 : q * (q + 1) * s₀ ^ (-q - 2) * (s - s₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Real.rpow_nonneg hs₀.le _))
        (by linarith)
    linarith
  · push Not at hs
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (hs₀.trans hs).le _)

/-- Core-smoothed Caffarelli–Cabré barrier `φ(x) = Φ(euclSq x / R²)` on `Fin n → ℝ`. -/
noncomputable def coreBarrier (q s₀ R : ℝ) (x : Fin n → ℝ) : ℝ :=
  coreBarrierProfile q s₀ (euclSq x / R ^ 2)

/-- Exact gradient of `coreBarrier q s₀ R`. -/
noncomputable def coreBarrierGrad (q s₀ R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (2 * coreBarrierProfile' q s₀ (euclSq x / R ^ 2) / R ^ 2) • x

/-- Exact Hessian of `coreBarrier q s₀ R`. -/
noncomputable def coreBarrierHess (q s₀ R : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 / R ^ 2) •
    (coreBarrierProfile' q s₀ (euclSq x / R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (2 * coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) / R ^ 2) •
        Matrix.of (fun i j ↦ x i * x j))

theorem coreBarrierHess_isSymm (q s₀ R : ℝ) (x : Fin n → ℝ) :
    (coreBarrierHess q s₀ R x).IsSymm := by
  ext i j
  simp only [coreBarrierHess, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, eq_comm, mul_comm]

theorem hasFDerivAt_coreBarrier (q : ℝ) {s₀ R : ℝ} (hs₀ : 0 < s₀) (x : Fin n → ℝ) :
    HasFDerivAt (coreBarrier q s₀ R) (dotCLM (coreBarrierGrad q s₀ R x)) x := by
  have hs : HasFDerivAt (fun y : Fin n → ℝ ↦ euclSq y / R ^ 2)
      ((1 / R ^ 2) • dotCLM ((2 : ℝ) • x)) x := by
    refine ((hasFDerivAt_euclSq x).const_mul (1 / R ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by ring)
  have hc := (hasDerivAt_coreBarrierProfile q hs₀ (euclSq x / R ^ 2)).comp_hasFDerivAt x hs
  refine hc.congr_fderiv ?_
  ext v
  change coreBarrierProfile' q s₀ (euclSq x / R ^ 2) *
      ((1 / R ^ 2) * dotProduct ((2 : ℝ) • x) v) =
    dotProduct (coreBarrierGrad q s₀ R x) v
  simp only [coreBarrierGrad, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hasFDerivAt_coreBarrierGrad (q : ℝ) {s₀ R : ℝ} (hs₀ : 0 < s₀) (x : Fin n → ℝ) :
    HasFDerivAt (coreBarrierGrad q s₀ R)
      (Matrix.toLin' (coreBarrierHess q s₀ R x)).toContinuousLinearMap x := by
  have hs : HasFDerivAt (fun y : Fin n → ℝ ↦ euclSq y / R ^ 2)
      ((1 / R ^ 2) • dotCLM ((2 : ℝ) • x)) x := by
    refine ((hasFDerivAt_euclSq x).const_mul (1 / R ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by ring)
  have hc : HasFDerivAt (fun y : Fin n → ℝ ↦
      2 * coreBarrierProfile' q s₀ (euclSq y / R ^ 2) / R ^ 2)
      ((2 / R ^ 2) • (coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) •
        ((1 / R ^ 2) • dotCLM ((2 : ℝ) • x)))) x := by
    have h1 := (hasDerivAt_coreBarrierProfile' q hs₀ (euclSq x / R ^ 2)).comp_hasFDerivAt x hs
    refine (h1.const_mul (2 / R ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
  refine (hc.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v i
  change (2 * coreBarrierProfile' q s₀ (euclSq x / R ^ 2) / R ^ 2) * v i +
    ((2 / R ^ 2) * (coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) *
      ((1 / R ^ 2) * dotProduct ((2 : ℝ) • x) v))) * x i =
    ∑ j : Fin n, (coreBarrierHess q s₀ R x) i j * v j
  set a₁ := coreBarrierProfile' q s₀ (euclSq x / R ^ 2)
  set a₂ := coreBarrierProfile'' q s₀ (euclSq x / R ^ 2)
  have hexp : ∑ j : Fin n, (coreBarrierHess q s₀ R x) i j * v j =
      (∑ j : Fin n, (2 / R ^ 2) * (a₁ * (if i = j then (1 : ℝ) else 0)) * v j) +
      (∑ j : Fin n, (2 / R ^ 2) * ((2 * a₂ / R ^ 2) * (x i * x j)) * v j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [coreBarrierHess, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, a₁, a₂]; ring
  have h1 : ∑ j : Fin n, (2 / R ^ 2) * (a₁ * (if i = j then (1 : ℝ) else 0)) * v j =
      (2 / R ^ 2) * a₁ * v i := by simp [Finset.sum_ite_eq]
  have h2 : ∑ j : Fin n, (2 / R ^ 2) * ((2 * a₂ / R ^ 2) * (x i * x j)) * v j =
      (2 / R ^ 2) * (2 * a₂ / R ^ 2) * x i * ∑ j : Fin n, x j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdot : dotProduct ((2 : ℝ) • x) v = 2 * ∑ j : Fin n, x j * v j := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, h1, h2, hdot]; ring

/-- **Two-region trace bound for `coreBarrier q s₀ R`:**
reusing `pucciMinus_le_trace_le_pucciPlus` and `pucciMinus_singularBarrierHess_nonneg` directly:
1. Outside the core (`s₀ * R² < euclSq x`), **`0 ≤ trace (A * coreBarrierHess q s₀ R x)`**!
2. Inside the core (`euclSq x ≤ s₀ * R²`),
   **`-(2 q (q + 2) s₀^(-q-1) Lam n / R²) ≤ trace (A * coreBarrierHess q s₀ R x)`**! -/
@[main_result, cite evans2010
  "Chapter 9, Two-region Pucci trace bound on core-smoothed singular barrier"
  (relation := adapted)]
theorem trace_coreBarrierHess_bounds {lam Lam q s₀ R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hq : Lam * ((n : ℝ) - 1) / (2 * lam) ≤ q)
    (hq_pos : 0 < q) (hs₀ : 0 < s₀) (hR : 0 < R)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hlo : (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hhi : (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef)
    (x : Fin n → ℝ) :
    (s₀ * R ^ 2 ≤ euclSq x → 0 ≤ Matrix.trace (A * coreBarrierHess q s₀ R x)) ∧
    (euclSq x ≤ s₀ * R ^ 2 →
      -(2 * q * (q + 2) * s₀ ^ (-q - 1) * Lam * (n : ℝ) / R ^ 2) ≤
        Matrix.trace (A * coreBarrierHess q s₀ R x)) := by
  have hLam_nn : 0 ≤ Lam := hlam.le.trans hll
  constructor
  · intro hout
    have hs_ge : s₀ ≤ euclSq x / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos hR)).mpr hout
    have hsq_pos : 0 < euclSq x := (mul_pos hs₀ (sq_pos_of_pos hR)).trans_le hout
    have hnorm_pos : 0 < euclNorm x := Real.sqrt_pos.mpr hsq_pos
    have hx_ne : x ≠ 0 := fun h ↦ by simp [h, euclSq] at hsq_pos
    have hα_lb : Lam * ((n : ℝ) - 1) / lam ≤ 2 * q := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * lam)).mp hq
      rw [div_le_iff₀ hlam]; linarith
    have hmatch : coreBarrierHess q s₀ R x =
        R ^ (2 * q) • singularBarrierHess (2 * q) x := by
      have h1 : coreBarrierProfile' q s₀ (euclSq x / R ^ 2) =
          -q * (euclSq x / R ^ 2) ^ (-q - 1) := by
        rcases eq_or_lt_of_le hs_ge with he | hlt
        · rw [← he]; simp [coreBarrierProfile']
        · exact ite_eq_right (not_le_of_gt hlt)
      have h2 : coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) =
          q * (q + 1) * (euclSq x / R ^ 2) ^ (-q - 2) := by
        rcases eq_or_lt_of_le hs_ge with he | hlt
        · rw [← he]; simp [coreBarrierProfile'']
        · exact ite_eq_right (not_le_of_gt hlt)
      have hp1 : (euclSq x / R ^ 2) ^ (-q - 1) =
          R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2)) := by
        have hstep : (euclSq x / R ^ 2) ^ (-q - 1) =
            ((euclNorm x / R) ^ (2 : ℝ)) ^ (-q - 1) := by
          rw [← euclNorm_sq x, ← div_pow, Real.rpow_two]
        rw [hstep, ← Real.rpow_mul (div_nonneg hnorm_pos.le hR.le),
          show (2 : ℝ) * (-q - 1) = -(2 * q + 2) by ring,
          Real.div_rpow hnorm_pos.le hR.le, div_eq_mul_inv,
          ← Real.rpow_neg hR.le, show -(-(2 * q + 2)) = 2 * q + 2 by ring, mul_comm]
      have hp2 : (euclSq x / R ^ 2) ^ (-q - 2) =
          (R ^ 2 / euclSq x) * (euclSq x / R ^ 2) ^ (-q - 1) := by
        have hpos : 0 < euclSq x / R ^ 2 := hs₀.trans_le hs_ge
        have := (Real.rpow_add hpos (-q - 1) (-1)).symm
        rw [show -q - 1 + (-1) = -q - 2 by ring, Real.rpow_neg_one, inv_div] at this
        linarith [this]
      have hR_pow : R ^ (2 * q + 2) / R ^ 2 = R ^ (2 * q) := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_sub hR]; congr 1; ring
      ext i j
      simp only [coreBarrierHess, singularBarrierHess, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, h1, h2, hp2]
      rw [hp1]
      have hc : (2 / R ^ 2) * (q * (R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2)))) =
          R ^ (2 * q) * (2 * q * euclNorm x ^ (-(2 * q + 2))) := by
        rw [← hR_pow]; ring
      have hc2 : (2 / R ^ 2) * (2 * (q * (q + 1) * (R ^ 2 / euclSq x *
          (R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2))))) / R ^ 2) =
          R ^ (2 * q) * (2 * q * euclNorm x ^ (-(2 * q + 2))) * ((2 * q + 2) / euclSq x) := by
        rw [← hR_pow]; field_simp [hR.ne', hsq_pos.ne']
      have hcomb : (2 / R ^ 2) * (-q * (R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2))) *
          (if i = j then (1 : ℝ) else 0) +
          2 * (q * (q + 1) * (R ^ 2 / euclSq x *
            (R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2))))) / R ^ 2 * (x i * x j)) =
          R ^ (2 * q) * (2 * q * euclNorm x ^ (-(2 * q + 2)) *
            ((2 * q + 2) / euclSq x * (x i * x j) - if i = j then (1 : ℝ) else 0)) := by
        have hA' : (2 / R ^ 2) * (-q * (R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2)))) =
            -(R ^ (2 * q) * (2 * q * euclNorm x ^ (-(2 * q + 2)))) := by linarith [hc]
        rw [mul_add, ← mul_assoc, hA']
        rw [show (2 / R ^ 2) * (2 * (q * (q + 1) * (R ^ 2 / euclSq x *
              (R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2))))) / R ^ 2 * (x i * x j)) =
            ((2 / R ^ 2) * (2 * (q * (q + 1) * (R ^ 2 / euclSq x *
              (R ^ (2 * q + 2) * euclNorm x ^ (-(2 * q + 2))))) / R ^ 2)) * (x i * x j) by ring,
          hc2]
        ring
      exact hcomb
    rw [hmatch, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    refine mul_nonneg (Real.rpow_nonneg hR.le _) ?_
    exact (pucciMinus_singularBarrierHess_nonneg hlam hll hα_lb (by linarith) hx_ne).trans
      (pucciMinus_le_trace_le_pucciPlus (singularBarrierHess_isSymm (2 * q) x) hlo hhi).1
  · intro hin
    have hs_le : euclSq x / R ^ 2 ≤ s₀ := (div_le_iff₀ (sq_pos_of_pos hR)).mpr hin
    have hs_nn : 0 ≤ euclSq x / R ^ 2 := div_nonneg (euclSq_nonneg x) (sq_nonneg R)
    have h1 : coreBarrierProfile' q s₀ (euclSq x / R ^ 2) =
        -q * s₀ ^ (-q - 1) + q * (q + 1) * s₀ ^ (-q - 2) * (euclSq x / R ^ 2 - s₀) :=
      ite_eq_left hs_le
    have h2 : coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) = q * (q + 1) * s₀ ^ (-q - 2) :=
      ite_eq_left hs_le
    have ha1_lb : -q * (q + 2) * s₀ ^ (-q - 1) ≤ coreBarrierProfile' q s₀ (euclSq x / R ^ 2) := by
      rw [h1]
      have hsub : -s₀ ≤ euclSq x / R ^ 2 - s₀ := by linarith
      have hpos : 0 ≤ q * (q + 1) * s₀ ^ (-q - 2) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hs₀.le _)
      have hmul := mul_le_mul_of_nonneg_left hsub hpos
      have hs_pow : s₀ ^ (-q - 2) * (-s₀) = -s₀ ^ (-q - 1) := by
        rw [mul_neg, ← Real.rpow_add_one hs₀.ne', show -q - 2 + 1 = -q - 1 by ring]
      rw [mul_assoc, hs_pow] at hmul; linarith
    have ha2_nn : 0 ≤ coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) := by
      rw [h2]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hs₀.le _)
    have htr_outer : Matrix.trace (A * Matrix.of (fun i j ↦ x i * x j)) =
        dotProduct x (A.mulVec x) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hAx_nn : 0 ≤ dotProduct x (A.mulVec x) := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlo).2 x
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at h
      have hsq : 0 ≤ dotProduct x x := euclSq_nonneg x
      nlinarith
    have htrA_ub : Matrix.trace A ≤ Lam * (n : ℝ) := by
      have h := hhi.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at h
      linarith
    have htrA_nn : 0 ≤ Matrix.trace A := by
      have h := hlo.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at h
      nlinarith [hlam, Nat.cast_nonneg (α := ℝ) n]
    have htr_eq : Matrix.trace (A * coreBarrierHess q s₀ R x) =
        (2 / R ^ 2) * (coreBarrierProfile' q s₀ (euclSq x / R ^ 2) * Matrix.trace A +
          (2 * coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) / R ^ 2) *
            dotProduct x (A.mulVec x)) := by
      rw [coreBarrierHess, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr_outer]
    rw [htr_eq]
    have hterm2 : 0 ≤ (2 * coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) / R ^ 2) *
        dotProduct x (A.mulVec x) := by positivity
    have hterm1 : -(q * (q + 2) * s₀ ^ (-q - 1) * (Lam * (n : ℝ))) ≤
        coreBarrierProfile' q s₀ (euclSq x / R ^ 2) * Matrix.trace A := by
      calc -(q * (q + 2) * s₀ ^ (-q - 1) * (Lam * (n : ℝ)))
          = (-q * (q + 2) * s₀ ^ (-q - 1)) * (Lam * (n : ℝ)) := by ring
        _ ≤ (-q * (q + 2) * s₀ ^ (-q - 1)) * Matrix.trace A := by
            have hneg : -q * (q + 2) * s₀ ^ (-q - 1) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hq_pos]) (Real.rpow_nonneg hs₀.le _)
            exact mul_le_mul_of_nonpos_left htrA_ub hneg
        _ ≤ coreBarrierProfile' q s₀ (euclSq x / R ^ 2) * Matrix.trace A :=
            mul_le_mul_of_nonneg_right ha1_lb htrA_nn
    calc -(2 * q * (q + 2) * s₀ ^ (-q - 1) * Lam * (n : ℝ) / R ^ 2)
        = (2 / R ^ 2) * (-(q * (q + 2) * s₀ ^ (-q - 1) * (Lam * (n : ℝ)))) := by ring
      _ ≤ (2 / R ^ 2) * (coreBarrierProfile' q s₀ (euclSq x / R ^ 2) * Matrix.trace A +
            (2 * coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) / R ^ 2) *
              dotProduct x (A.mulVec x)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end CoreSmoothedBarrier

section InscribedBallCubeGrowth

variable {n : ℕ}

/-- Explicit Caffarelli–Cabré singular-barrier exponent `q(n, lam, Lam) ≥ 1 / 2`. -/
noncomputable def ksExp (n : ℕ) (lam Lam : ℝ) : ℝ :=
  max (1 / 2 : ℝ) (Lam * ((n : ℝ) - 1) / (2 * lam))

/-- Explicit core parameter `s₀(n) = 1 / (256 * n) ∈ (0, 1 / 4)`. -/
noncomputable def ksCore (n : ℕ) : ℝ := 1 / (256 * (n : ℝ))

/-- Explicit barrier multiplier `M_s(n, lam, Lam) = 2 / (4^q - 1) > 0`. -/
noncomputable def ksScale (n : ℕ) (lam Lam : ℝ) : ℝ :=
  2 / ((4 : ℝ) ^ ksExp n lam Lam - 1)

/-- Explicit growth-step amplitude factor `M_b(n, lam, Lam) ≥ 2 > 1`. -/
noncomputable def ksGrowthM (n : ℕ) (lam Lam : ℝ) : ℝ :=
  max 2 (ksScale n lam Lam * coreBarrierProfile (ksExp n lam Lam) (ksCore n) 0)

/-- Explicit core Hessian bound `K_s(n, lam, Lam) > 0`. -/
noncomputable def ksHessConst (n : ℕ) (lam Lam : ℝ) : ℝ :=
  ksScale n lam Lam *
    (2 * ksExp n lam Lam * (ksExp n lam Lam + 2) *
      (ksCore n) ^ (-ksExp n lam Lam - 1) * Lam * (n : ℝ))

/-- Explicit cube-growth density fraction `ε₁(n, lam, Lam) ∈ (0, 1 / 2]`. -/
noncomputable def ksEps (n : ℕ) (lam Lam : ℝ) : ℝ :=
  min (1 / 2 : ℝ)
    ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
      (4 * Real.sqrt (n : ℝ)) ^ n * unitBallVol n)

theorem ksExp_ge_half (n : ℕ) (lam Lam : ℝ) : (1 / 2 : ℝ) ≤ ksExp n lam Lam := le_max_left _ _

theorem ksCore_pos (hn : 0 < n) : 0 < ksCore n := by
  unfold ksCore; positivity

theorem ksCore_lt_quarter (hn : 0 < n) : ksCore n < 1 / 4 := by
  unfold ksCore
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem ksScale_pos (n : ℕ) (lam Lam : ℝ) : 0 < ksScale n lam Lam := by
  unfold ksScale
  have hq : (1 / 2 : ℝ) ≤ ksExp n lam Lam := ksExp_ge_half n lam Lam
  have h4 : (2 : ℝ) ≤ (4 : ℝ) ^ ksExp n lam Lam := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (4 : ℝ) ^ ksExp n lam Lam := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
  exact div_pos (by norm_num) (by linarith)

theorem ksGrowthM_ge_two (n : ℕ) (lam Lam : ℝ) : 2 ≤ ksGrowthM n lam Lam := le_max_left _ _

theorem ksHessConst_pos (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam) :
    0 < ksHessConst n lam Lam := by
  unfold ksHessConst
  have h1 := ksScale_pos n lam Lam
  have h2 : 0 < ksExp n lam Lam := lt_of_lt_of_le (by norm_num) (ksExp_ge_half n lam Lam)
  have h3 : 0 < ksCore n := ksCore_pos hn
  have h4 : 0 < Lam := hlam.trans_le hll
  positivity

theorem ksEps_pos (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam) :
    0 < ksEps n lam Lam := by
  unfold ksEps
  refine lt_min (by norm_num) ?_
  have hK := ksHessConst_pos hn hlam hll
  have hω := unitBallVol_pos n
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  positivity

theorem ksEps_lt_one (n : ℕ) (lam Lam : ℝ) : ksEps n lam Lam < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

/-- **Core-Barrier Growth Lemma on `euclBall 0 R` concentrating inside `euclBall 0 (R / (16 √n))`:**
uses `coreBarrier` + `trace_coreBarrierHess_bounds` + `abp_maximum_principle` volume chain! -/
theorem core_barrier_growth_ball (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hcont : ContinuousOn u (closure (euclBall 0 R)))
    (hgrad : ∀ x ∈ euclBall 0 R, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall 0 R))
    (hH_symm : ∀ x ∈ euclBall 0 R, (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall 0 R,
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall 0 R, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall 0 R, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ closure (euclBall 0 R), 0 ≤ u x)
    (hx₀ : x₀ ∈ euclBall 0 (R / 2)) (hux₀ : u x₀ ≤ 1)
    (hpde : ∀ x ∈ euclBall 0 R, Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤)
    (hf_small : (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R)) :
    ENNReal.ofReal ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
        R ^ n * unitBallVol n) ≤
      volume { x ∈ euclBall 0 (R / (16 * Real.sqrt (n : ℝ))) | u x ≤ ksGrowthM n lam Lam } := by
  classical
  set q := ksExp n lam Lam
  set s₀ := ksCore n
  set M_s := ksScale n lam Lam
  set M_b := ksGrowthM n lam Lam
  set K_s := ksHessConst n lam Lam
  set ρ := R / (16 * Real.sqrt (n : ℝ))
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (ksExp_ge_half n lam Lam)
  have hs₀_pos : 0 < s₀ := ksCore_pos hn
  have hs₀_lt : s₀ < 1 / 4 := ksCore_lt_quarter hn
  have hMs_pos : 0 < M_s := ksScale_pos n lam Lam
  have hKs_pos : 0 < K_s := ksHessConst_pos hn hlam hll
  have hρ_pos : 0 < ρ := by
    have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  have hρ_sq : ρ ^ 2 = s₀ * R ^ 2 := by
    dsimp [ρ, s₀, ksCore]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp; ring
  set Ω : Set (Fin n → ℝ) := euclBall 0 R
  set w : (Fin n → ℝ) → ℝ := fun x ↦ -u x + M_s * coreBarrier q s₀ R x
  set gw : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ -g x + M_s • coreBarrierGrad q s₀ R x
  set Hw : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ -H x + M_s • coreBarrierHess q s₀ R x
  have hΩ_open : IsOpen Ω := isOpen_euclBall 0 R
  have hcl_sub : closure Ω ⊆ { x : Fin n → ℝ | euclNorm x ≤ R } :=
    closure_minimal (fun x hx ↦ (by simpa [Ω, euclBall] using hx : euclNorm x < R).le)
      (isClosed_le continuous_euclNorm continuous_const)
  have hK : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclNorm x).trans (hcl_sub hx)
  have hφ_cont : Continuous (coreBarrier (n := n) q s₀ R) :=
    (continuous_coreBarrierProfile q hs₀_pos).comp (by unfold euclSq dotProduct; fun_prop)
  have hw_cont : ContinuousOn w (closure Ω) :=
    hcont.neg.add (continuous_const.mul hφ_cont).continuousOn
  have hw_grad : ∀ x ∈ Ω, HasFDerivAt w (dotCLM (gw x)) x := fun x hx ↦ by
    refine ((hgrad x hx).neg.add
      ((hasFDerivAt_coreBarrier q hs₀_pos x).const_mul M_s)).congr_fderiv ?_
    ext v; change -dotProduct (g x) v + M_s * dotProduct (coreBarrierGrad q s₀ R x) v =
      dotProduct (-g x + M_s • coreBarrierGrad q s₀ R x) v
    rw [add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have hgw_cont : ContinuousOn gw Ω := by
    have h1 : Continuous fun x : Fin n → ℝ ↦
        2 * coreBarrierProfile' q s₀ (euclSq x / R ^ 2) / R ^ 2 := by
      have hp := (continuous_coreBarrierProfile' q hs₀_pos).comp
        (by unfold euclSq dotProduct; fun_prop : Continuous fun x : Fin n → ℝ ↦ euclSq x / R ^ 2)
      exact (continuous_const.mul hp).div_const _
    exact hg_cont.neg.add ((h1.smul continuous_id).const_smul M_s).continuousOn
  have hHw_symm : ∀ x ∈ Ω, (Hw x).IsSymm := fun x hx ↦
    (hH_symm x hx).neg.add ((coreBarrierHess_isSymm q s₀ R x).smul M_s)
  have hgw_diff : ∀ x ∈ Ω,
      HasFDerivAt gw (Matrix.toLin' (Hw x)).toContinuousLinearMap x := fun x hx ↦ by
    refine ((hg_diff x hx).neg.add
      ((hasFDerivAt_coreBarrierGrad q hs₀_pos x).const_smul M_s)).congr_fderiv ?_
    ext v i
    change -(H x).mulVec v i + M_s * (coreBarrierHess q s₀ R x).mulVec v i =
      ((-H x + M_s • coreBarrierHess q s₀ R x).mulVec v) i
    simp [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]
  have hA_pd : ∀ x ∈ Ω, (A x).PosDef := fun x hx ↦
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      have hsub : (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
        have h := (hA_lo x hx).isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      have heq : A x = (A x - lam • 1) + lam • 1 := (sub_add_cancel _ _).symm
      rw [heq]; exact hsub.add (Matrix.isSymm_one.smul lam), fun v hv ↦ by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA_lo x hx)).2 v
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at h
      have hsq : 0 < euclSq v := lt_of_le_of_ne (euclSq_nonneg v) fun hz ↦
        hv ((euclSq_eq_zero_iff v).mp hz.symm)
      rw [star_trivial]; nlinarith [show dotProduct v v = euclSq v from rfl]⟩
  have hdetA_lb : ∀ x ∈ Ω, lam ^ n ≤ (A x).det := fun x hx ↦ by
    have heig : ∀ i : Fin n, lam ≤ (hA_pd x hx).isHermitian.eigenvalues i := fun i ↦ by
      let v := (hA_pd x hx).isHermitian.eigenvectorBasis i
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA_lo x hx)).2 v
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at hv
      have hmul : (A x).mulVec v = (hA_pd x hx).isHermitian.eigenvalues i • v := by
        simpa [v] using (hA_pd x hx).isHermitian.mulVec_eigenvectorBasis i
      have hnorm : dotProduct v v = 1 := by
        have h1 : ‖(hA_pd x hx).isHermitian.eigenvectorBasis i‖ = 1 :=
          (hA_pd x hx).isHermitian.eigenvectorBasis.orthonormal.1 i
        have h2 : ‖(hA_pd x hx).isHermitian.eigenvectorBasis i‖ ^ 2 = dotProduct v v := by
          rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq]
        rw [← h2, h1, one_pow]
      rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one, mul_one] at hv; linarith
    have hdet : (A x).det = ∏ i : Fin n, (hA_pd x hx).isHermitian.eigenvalues i := by
      simpa using (hA_pd x hx).isHermitian.det_eq_prod_eigenvalues
    rw [hdet]
    calc lam ^ n = ∏ _i : Fin n, lam := by simp
      _ ≤ ∏ i : Fin n, (hA_pd x hx).isHermitian.eigenvalues i := by
          have hprod : ∀ s : Finset (Fin n),
              ∏ _i ∈ s, lam ≤ ∏ i ∈ s, (hA_pd x hx).isHermitian.eigenvalues i := fun s ↦ by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s _ ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact mul_le_mul (heig a) ih (Finset.prod_nonneg fun _ _ ↦ hlam.le)
                (hlam.le.trans (heig a))
          exact hprod Finset.univ
  have hanti := coreBarrierProfile_antitone hq_pos hs₀_pos
  have hbdy : ∀ y ∈ frontier Ω, w y ≤ 0 := fun y hy ↦ by
    have heq : euclNorm y = R := le_antisymm (hcl_sub hy.1) (by
      by_contra hlt; push Not at hlt
      exact hy.2 (by rw [hΩ_open.interior_eq]; simpa [Ω, euclBall] using hlt))
    have hφ0 : coreBarrier q s₀ R y = 0 := by
      dsimp [coreBarrier]; rw [← euclNorm_sq, heq, div_self (sq_pos_of_pos hR).ne']
      simp [coreBarrierProfile, show ¬ (1 : ℝ) ≤ s₀ by linarith]
    dsimp [w]; rw [hφ0, mul_zero, add_zero]; linarith [hu_nn y hy.1]
  have hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, euclNorm (x - y) ≤ 2 * R := fun x hx y hy ↦ by
    have h1 : euclNorm x ≤ R := hcl_sub hx; have h2 : euclNorm y ≤ R := hcl_sub hy
    have hsq_le : euclSq (x - y) ≤ (euclNorm x + euclNorm y) ^ 2 := by
      have hexp : euclSq (x - y) = euclSq x - 2 * dotProduct x y + euclSq y := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, ← euclNorm_sq x, ← euclNorm_sq y]
      nlinarith [(abs_le.mp (abs_dotProduct_le_euclNorm x y)).1]
    have htri : euclNorm (x - y) ≤ euclNorm x + euclNorm y :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (add_nonneg (euclNorm_nonneg x) (euclNorm_nonneg y)))
    linarith
  have hx₀_Ω : x₀ ∈ Ω := by
    have h : euclNorm x₀ < R / 2 := by simpa [euclBall] using hx₀
    change euclNorm (x₀ - 0) < R; simp; linarith
  have hwx₀ : 1 ≤ w x₀ := by
    have hx₀_lt : euclNorm x₀ < R / 2 := by simpa [euclBall] using hx₀
    have hsq_le : euclSq x₀ / R ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hR) (by norm_num), ← euclNorm_sq]
      nlinarith [euclNorm_nonneg x₀]
    have hφ_lb : (4 : ℝ) ^ q - 1 ≤ coreBarrier q s₀ R x₀ := by
      have h1 := hanti hsq_le
      have h2 : coreBarrierProfile q s₀ (1 / 4) = (4 : ℝ) ^ q - 1 := by
        dsimp [coreBarrierProfile]; rw [ite_eq_right (not_le_of_gt hs₀_lt)]
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv]
      rwa [h2] at h1
    have hgap : 0 < (4 : ℝ) ^ q - 1 := by
      have h4 : (2 : ℝ) ≤ (4 : ℝ) ^ q := by
        calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (4 : ℝ) ^ q :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (ksExp_ge_half n lam Lam)
      linarith
    have hMs_φ : 2 ≤ M_s * coreBarrier q s₀ R x₀ := by
      have h1 : M_s * ((4 : ℝ) ^ q - 1) = 2 := by
        dsimp [M_s, ksScale]; exact div_mul_cancel₀ 2 hgap.ne'
      nlinarith [hMs_pos, hφ_lb]
    dsimp [w]; linarith
  -- Positive upper contact set `Γ` and core intersection `Γρ := Γ ∩ euclBall 0 ρ`!
  set Γ : Set (Fin n → ℝ) := upperContactSet Ω w ∩ { x | 0 ≤ w x }
  set Γρ : Set (Fin n → ℝ) := Γ ∩ euclBall 0 ρ
  have hΓ_meas : MeasurableSet Γ := by
    have h1 := measurableSet_upperContactSet hΩ_open hw_grad hgw_cont (hw_cont.mono subset_closure)
    have h2 : MeasurableSet (Ω ∩ { x | 0 ≤ w x }) := by
      have hcl : IsClosed (Ωᶜ ∪ { x | 0 ≤ w x }) := by
        rw [← isOpen_compl_iff]
        have heq : (Ωᶜ ∪ { x | 0 ≤ w x })ᶜ = Ω ∩ { x | w x < 0 } := by
          ext x; simp only [mem_compl_iff, Set.mem_union, mem_ofPred_eq, mem_inter_iff,
            not_or, not_not, not_le]
        rw [heq]
        exact (hw_cont.mono subset_closure).isOpen_inter_preimage hΩ_open isOpen_Iio
      have heq2 : Ω ∩ (Ωᶜ ∪ { x | 0 ≤ w x }) = Ω ∩ { x | 0 ≤ w x } := by
        ext x; simp only [mem_inter_iff, Set.mem_union, mem_compl_iff, mem_ofPred_eq]; tauto
      rw [← heq2]; exact hΩ_open.measurableSet.inter hcl.measurableSet
    have heq3 : Γ = upperContactSet Ω w ∩ (Ω ∩ { x | 0 ≤ w x }) := by
      ext x; exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [heq3]; exact h1.inter h2
  have hΓρ_meas : MeasurableSet Γρ := hΓ_meas.inter (measurableSet_euclBall 0 ρ)
  have hcone : euclBall 0 (1 / (2 * R)) ⊆ (fun x ↦ gw x) '' Γ := by
    intro p hp
    have hp_lt : euclNorm p < 1 / (2 * R) := by simpa [euclBall] using hp
    have hcont_φ : ContinuousOn (fun y ↦ w y - dotProduct p y) (closure Ω) :=
      hw_cont.sub (by unfold dotProduct; fun_prop : Continuous fun y ↦ dotProduct p y).continuousOn
    obtain ⟨xp, hxp_cl, hxp_max⟩ := hK.exists_isMaxOn ⟨x₀, subset_closure hx₀_Ω⟩ hcont_φ
    have hdiff_pos : 0 < w x₀ - dotProduct p x₀ - (0 - dotProduct p xp) := by
      have h3 : dotProduct p (x₀ - xp) ≤ euclNorm p * (2 * R) :=
        ((le_abs_self _).trans (abs_dotProduct_le_euclNorm p (x₀ - xp))).trans
          (mul_le_mul_of_nonneg_left (hdiam x₀ (subset_closure hx₀_Ω) xp hxp_cl)
            (euclNorm_nonneg p))
      have h4 : dotProduct p (x₀ - xp) = dotProduct p x₀ - dotProduct p xp := dotProduct_sub _ _ _
      have h5 : euclNorm p * (2 * R) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hp_lt
      linarith
    have hxp_Ω : xp ∈ Ω := by
      by_contra hnot
      have hfr : xp ∈ frontier Ω := ⟨hxp_cl, by rwa [hΩ_open.interior_eq]⟩
      have hm : w x₀ - dotProduct p x₀ ≤ w xp - dotProduct p xp := hxp_max (subset_closure hx₀_Ω)
      linarith [hbdy xp hfr]
    have hwxp_nn : 0 ≤ w xp := by
      have hm : w x₀ - dotProduct p x₀ ≤ w xp - dotProduct p xp := hxp_max (subset_closure hx₀_Ω)
      linarith
    have hsup : ∀ y ∈ Ω, w y ≤ w xp + dotProduct p (y - xp) := fun y hy ↦ by
      have h : w y - dotProduct p y ≤ w xp - dotProduct p xp := hxp_max (subset_closure hy)
      have hl : dotProduct p (y - xp) = dotProduct p y - dotProduct p xp := dotProduct_sub _ _ _
      linarith
    have hfd := hw_grad xp hxp_Ω
    have hmax : IsLocalMax (fun y ↦ w y - dotProduct p y) xp :=
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hxp_Ω) fun y hy ↦ hsup y hy).mono fun y hy ↦ by
        have hd : dotProduct p (y - xp) = dotProduct p y - dotProduct p xp := dotProduct_sub _ _ _
        linarith
    have hzero : dotCLM (gw xp) - dotCLM p = 0 :=
      (hfd.sub (dotCLM p).hasFDerivAt).fderiv ▸ hmax.fderiv_eq_zero
    have hpg : gw xp = p := by
      funext i
      have h := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
      have h1 : (dotCLM (gw xp) - dotCLM p) (Pi.single i 1) = gw xp i - p i := by
        change dotProduct (gw xp) (Pi.single i 1) - dotProduct p (Pi.single i 1) = gw xp i - p i
        simp
      have h2 : (0 : (Fin n → ℝ) →L[ℝ] ℝ) (Pi.single i 1) = 0 := rfl
      rw [h1, h2] at h; linarith
    exact ⟨xp, ⟨⟨hxp_Ω, p, hsup⟩, hwxp_nn⟩, hpg⟩
  let fw : (Fin n → ℝ) → ℝ := fun x ↦
    -max (f x) 0 - (if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0)
  have hfw_pde : ∀ x ∈ Ω, fw x ≤ Matrix.trace (A x * Hw x) := fun x hx ↦ by
    have htb := trace_coreBarrierHess_bounds (q := q) hlam hll (le_max_right _ _) hq_pos hs₀_pos hR
      (hA_lo x hx) (hA_hi x hx) x
    have htr_w : Matrix.trace (A x * Hw x) =
        -Matrix.trace (A x * H x) + M_s * Matrix.trace (A x * coreBarrierHess q s₀ R x) := by
      dsimp [Hw]; rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_neg, Matrix.trace_neg,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [htr_w]
    by_cases hh : x ∈ euclBall 0 ρ
    · have hfw_eq : fw x = -max (f x) 0 - K_s / R ^ 2 := by dsimp [fw]; rw [ite_eq_left hh]
      rw [hfw_eq]
      have hlt : euclNorm x < ρ := by simpa [euclBall] using hh
      have hsq : euclSq x ≤ s₀ * R ^ 2 := by
        rw [← euclNorm_sq, ← hρ_sq]; nlinarith [euclNorm_nonneg x]
      have h := mul_le_mul_of_nonneg_left (htb.2 hsq) hMs_pos.le
      have heq' : M_s * -(2 * q * (q + 2) * s₀ ^ (-q - 1) * Lam * (n : ℝ) / R ^ 2) =
          -(K_s / R ^ 2) := by dsimp [K_s, ksHessConst]; ring
      have hmb : -(K_s / R ^ 2) ≤ M_s * Matrix.trace (A x * coreBarrierHess q s₀ R x) := by
        rw [heq'] at h; exact h
      linarith [hpde x hx, le_max_left (f x) 0, hmb]
    · have hfw_eq : fw x = -max (f x) 0 := by dsimp [fw]; rw [ite_eq_right hh, sub_zero]
      rw [hfw_eq]
      have hge : ρ ≤ euclNorm x := by
        by_contra hlt; push Not at hlt; exact hh (by simpa [euclBall] using hlt)
      have hge_sq : s₀ * R ^ 2 ≤ euclSq x := by
        rw [← hρ_sq, ← euclNorm_sq]; nlinarith [hρ_pos]
      have hnn : 0 ≤ M_s * Matrix.trace (A x * coreBarrierHess q s₀ R x) :=
        mul_nonneg hMs_pos.le (htb.1 hge_sq)
      linarith [hpde x hx, le_max_left (f x) 0, hnn]
  -- Volume chain via `addHaar_image_le_lintegral_abs_det_fderiv`!
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  have hlam_pow : 0 < lam ^ n := pow_pos hlam n
  have h2_pow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have henn : ENNReal.ofReal ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) ≤
      ∫⁻ x in Γ, ENNReal.ofReal (max (-fw x) 0 ^ n / (A x).det) := by
    have h1 := measure_mono hcone (μ := volume)
    have h2 := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (μ := volume) hΓ_meas
      (f := gw) (f' := fun x ↦ (Matrix.toLin' (Hw x)).toContinuousLinearMap)
      (fun x hx ↦ (hgw_diff x hx.1.1).hasFDerivWithinAt)
    have h12 := mul_le_mul_of_nonneg_left (h1.trans h2)
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) ^ n))
    rw [(MeasureTheory.lintegral_const_mul' (μ := volume.restrict Γ)
      (ENNReal.ofReal ((n : ℝ) ^ n))
      (fun x ↦ ENNReal.ofReal |((Matrix.toLin' (Hw x)).toContinuousLinearMap).det|)
      ENNReal.ofReal_ne_top).symm] at h12
    have hvol_eq : ENNReal.ofReal ((n : ℝ) ^ n) * volume (euclBall (0 : Fin n → ℝ) (1 / (2 * R))) =
        ENNReal.ofReal ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) := by
      rw [← ENNReal.ofReal_toReal (volume_euclBall_lt_top _).ne,
        volume_euclBall_toReal (by positivity), ← ENNReal.ofReal_mul hn_pow_pos.le, mul_assoc]
    rw [hvol_eq] at h12
    refine h12.trans (lintegral_mono_ae (μ := volume.restrict Γ)
      ((ae_restrict_mem hΓ_meas).mono fun x hx ↦ ?_))
    have hnsd : (-Hw x).PosSemidef :=
      neg_hessian_psd_on_upperContactSet hΩ_open hx.1 hw_grad (hHw_symm x hx.1.1)
        (hgw_diff x hx.1.1)
    have hdet_eq : ((Matrix.toLin' (Hw x)).toContinuousLinearMap).det = (Hw x).det :=
      LinearMap.det_toLin' (Hw x)
    rw [hdet_eq, ← ENNReal.ofReal_mul hn_pow_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := abp_hessian_det_bound hn (hA_pd x hx.1.1) hnsd (hfw_pde x hx.1.1)
    have hrew : (n : ℝ) ^ n * ((max (-fw x) 0 / (n : ℝ)) ^ n / (A x).det) =
        max (-fw x) 0 ^ n / (A x).det := by rw [div_pow]; field_simp [hn_pow_pos.ne']
    exact (mul_le_mul_of_nonneg_left hb hn_pow_pos.le).trans_eq hrew
  have hpw : ∀ x ∈ Γ,
      ENNReal.ofReal (max (-fw x) 0 ^ n / (A x).det) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n / lam ^ n) *
          (ENNReal.ofReal (max (f x) 0 ^ n) +
           Γρ.indicator (fun _ ↦ ENNReal.ofReal ((K_s / R ^ 2) ^ n)) x) := fun x hx ↦ by
    have hnn_f : 0 ≤ max (f x) 0 := le_max_right _ _
    have hind : 0 ≤ (if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0) := by split_ifs <;> positivity
    have hsum_eq : max (-fw x) 0 = max (f x) 0 +
        (if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0) := by
      dsimp [fw]; rw [show -(-max (f x) 0 - if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0) =
        max (f x) 0 + (if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0) by ring]
      exact max_eq_left (add_nonneg hnn_f hind)
    have hpow_add : (max (f x) 0 + (if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0)) ^ n ≤
        (2 : ℝ) ^ n * (max (f x) 0 ^ n +
          (if x ∈ euclBall 0 ρ then (K_s / R ^ 2) ^ n else 0)) := by
      set a := max (f x) 0; set b := if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0
      have hb_pow : b ^ n = if x ∈ euclBall 0 ρ then (K_s / R ^ 2) ^ n else 0 := by
        dsimp [b]; split_ifs <;> simp [zero_pow hn.ne']
      rw [← hb_pow]
      by_cases hab : a ≤ b
      · have h1 : (a + b) ^ n ≤ (2 * b) ^ n :=
          pow_le_pow_left₀ (add_nonneg hnn_f hind) (by linarith) n
        rw [mul_pow] at h1; linarith [mul_nonneg h2_pow.le (pow_nonneg hnn_f n)]
      · push Not at hab
        have h1 : (a + b) ^ n ≤ (2 * a) ^ n :=
          pow_le_pow_left₀ (add_nonneg hnn_f hind) (by linarith) n
        rw [mul_pow] at h1; linarith [mul_nonneg h2_pow.le (pow_nonneg hind n)]
    have hdiv_le : max (-fw x) 0 ^ n / (A x).det ≤
        ((2 : ℝ) ^ n / lam ^ n) * (max (f x) 0 ^ n +
          (if x ∈ euclBall 0 ρ then (K_s / R ^ 2) ^ n else 0)) := by
      rw [hsum_eq]
      calc (max (f x) 0 + (if x ∈ euclBall 0 ρ then K_s / R ^ 2 else 0)) ^ n / (A x).det
          ≤ ((2 : ℝ) ^ n * (max (f x) 0 ^ n +
              (if x ∈ euclBall 0 ρ then (K_s / R ^ 2) ^ n else 0))) / lam ^ n :=
            div_le_div₀ (by positivity) hpow_add hlam_pow (hdetA_lb x hx.1.1)
        _ = ((2 : ℝ) ^ n / lam ^ n) * (max (f x) 0 ^ n +
              (if x ∈ euclBall 0 ρ then (K_s / R ^ 2) ^ n else 0)) := by ring
    refine (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (pow_nonneg hnn_f n) (by split_ifs <;> positivity)]
    congr 2; by_cases hh : x ∈ euclBall 0 ρ
    · have hmem : x ∈ Γρ := ⟨hx, hh⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left hh]
    · have hnot : x ∉ Γρ := fun h ↦ hh h.2
      rw [Set.indicator_of_notMem hnot, ite_eq_right hh, ENNReal.ofReal_zero]
  have hRHS_le : ∫⁻ x in Γ, ENNReal.ofReal (max (-fw x) 0 ^ n / (A x).det) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n / lam ^ n) *
        ((∫⁻ x in Ω, ENNReal.ofReal (max (f x) 0 ^ n)) +
         ENNReal.ofReal ((K_s / R ^ 2) ^ n) * volume Γρ) := by
    have h1 := lintegral_mono_ae (μ := volume.restrict Γ) ((ae_restrict_mem hΓ_meas).mono hpw)
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    rw [MeasureTheory.lintegral_add_right _ (measurable_const.indicator hΓρ_meas)]
    refine add_le_add (lintegral_mono_set fun _ hx ↦ hx.1.1) ?_
    rw [MeasureTheory.lintegral_indicator hΓρ_meas, MeasureTheory.setLIntegral_const,
      Measure.restrict_apply hΓρ_meas, Set.inter_eq_left.mpr (fun _ hx ↦ hx.1)]
  have hΓρ_sub : Γρ ⊆ Ω := fun x hx ↦ hx.1.1.1
  have hΓρ_fin : volume Γρ < ⊤ := (measure_mono hΓρ_sub).trans_lt (volume_euclBall_lt_top R)
  have hcomb := henn.trans hRHS_le
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hf_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΓρ_fin.ne⟩))
    hcomb
  have hω_pos : 0 < unitBallVol n := unitBallVol_pos n
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hn_pow_pos.le (by positivity)) hω_pos.le),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hf_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΓρ_fin.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  set If := (∫⁻ x in Ω, ENNReal.ofReal (max (f x) 0 ^ n)).toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIf_half : If ≤ (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg ENNReal.toReal_nonneg _) hf_small n
    have hl : (If ^ (1 / (n : ℝ))) ^ n = If := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hω_pow : (unitBallVol n ^ (1 / (n : ℝ))) ^ n = unitBallVol n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hω_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hr : ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R)) ^ n =
        (1 / 2 : ℝ) ^ n * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
      have hfac : (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R) =
          (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) * unitBallVol n ^ (1 / (n : ℝ)) := by ring
      rw [hfac, mul_pow, mul_pow, hω_pow]
    rw [hl, hr] at h1
    have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
      have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [heq, pow_succ]
      have hle1 : (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    calc If ≤ (1 / 2 : ℝ) ^ n * (((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n) := by linarith
      _ ≤ (1 / 2 : ℝ) * (((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n) :=
          mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by ring
  have hmul_real : ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n ≤
      If + (K_s / R ^ 2) ^ n * (volume Γρ).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ lam ^ n / (2 : ℝ) ^ n)
    have hl : lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) =
        ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
      have hbase : lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n) =
          ((n : ℝ) * lam / (4 * R)) ^ n := by
        rw [← div_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp [hR.ne']; ring
      rw [show lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) =
        (lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n)) * unitBallVol n by ring,
        hbase]
    have hr : lam ^ n / (2 : ℝ) ^ n *
        ((2 : ℝ) ^ n / lam ^ n * (If + (K_s / R ^ 2) ^ n * (volume Γρ).toReal)) =
        If + (K_s / R ^ 2) ^ n * (volume Γρ).toReal := by
      field_simp [hlam_pow.ne', h2_pow.ne']
    linarith
  have hvol_Γρ : (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_s)) ^ n * R ^ n * unitBallVol n ≤
      (volume Γρ).toReal := by
    have h1 : (K_s / R ^ 2) ^ n * ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_s)) ^ n *
        R ^ n * unitBallVol n) =
        (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
      rw [show (K_s / R ^ 2) ^ n * ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_s)) ^ n *
          R ^ n * unitBallVol n) =
        (1 / 2 : ℝ) * (((K_s / R ^ 2) * ((n : ℝ) * lam / (4 * K_s)) * R) ^ n * unitBallVol n) by
          rw [mul_pow, mul_pow]; ring]
      rw [show (K_s / R ^ 2) * ((n : ℝ) * lam / (4 * K_s)) * R = (n : ℝ) * lam / (4 * R) by
        field_simp [hKs_pos.ne', hR.ne']]; ring
    have hK_pos : 0 < (K_s / R ^ 2) ^ n := by positivity
    nlinarith [hIf_half, hmul_real, h1, hK_pos]
  have hsub_u : Γρ ⊆ { x ∈ euclBall 0 ρ | u x ≤ M_b } := fun x hx ↦ by
    refine ⟨hx.2, ?_⟩
    have hw_nn : 0 ≤ w x := hx.1.2
    have hφ_le : coreBarrier q s₀ R x ≤ coreBarrierProfile q s₀ 0 :=
      hanti (div_nonneg (euclSq_nonneg x) (sq_nonneg R))
    have hMs_le : M_s * coreBarrier q s₀ R x ≤ M_b :=
      (mul_le_mul_of_nonneg_left hφ_le hMs_pos.le).trans (le_max_right _ _)
    dsimp [w] at hw_nn; linarith
  calc ENNReal.ofReal ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_s)) ^ n * R ^ n * unitBallVol n)
      ≤ ENNReal.ofReal (volume Γρ).toReal := ENNReal.ofReal_le_ofReal hvol_Γρ
    _ = volume Γρ := ENNReal.ofReal_toReal hΓρ_fin.ne
    _ ≤ volume { x ∈ euclBall 0 ρ | u x ≤ M_b } := measure_mono hsub_u

/-- **Translated & Amplitude-Scaled Singular-Barrier Cube-Growth Lemma (Caffarelli–Cabré Lemma
4.5):** for ANY cube center `c`, side `ℓ > 0`, amplitude `a > 0`, and enclosing ball
`B := euclBall c (4 * √n * ℓ)`: if `u ≥ 0`, `tr(A D²u) ≤ f` on `B`, `∃ x₀ ∈ B_{R/2}, u x₀ ≤ a`,
and `‖f⁺‖_{L^n(B)} ≤ a * n * ω_n^(1/n) * lam / (8 * R)`, then
**`volume {x ∈ euclBall c (ℓ / 4) | u x ≤ M_b * a} ≥ ε₁ * ENNReal.ofReal (ℓ ^ n)`**! -/
theorem core_barrier_growth_translated_scaled (hn : 0 < n) {lam Lam ℓ a : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hℓ : 0 < ℓ) (ha : 0 < a)
    {c x₀ : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall c (4 * Real.sqrt (n : ℝ) * ℓ))))
    (hgrad : ∀ x ∈ euclBall c (4 * Real.sqrt (n : ℝ) * ℓ), HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall c (4 * Real.sqrt (n : ℝ) * ℓ)))
    (hH_symm : ∀ x ∈ euclBall c (4 * Real.sqrt (n : ℝ) * ℓ), (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall c (4 * Real.sqrt (n : ℝ) * ℓ),
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall c (4 * Real.sqrt (n : ℝ) * ℓ),
      (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall c (4 * Real.sqrt (n : ℝ) * ℓ),
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ closure (euclBall c (4 * Real.sqrt (n : ℝ) * ℓ)), 0 ≤ u x)
    (hx₀ : x₀ ∈ euclBall c (2 * Real.sqrt (n : ℝ) * ℓ)) (hux₀ : u x₀ ≤ a)
    (hpde : ∀ x ∈ euclBall c (4 * Real.sqrt (n : ℝ) * ℓ), Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall c (4 * Real.sqrt (n : ℝ) * ℓ),
      ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤)
    (hf_small : (∫⁻ x in euclBall c (4 * Real.sqrt (n : ℝ) * ℓ),
      ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
        (8 * (4 * Real.sqrt (n : ℝ) * ℓ)))) :
    ENNReal.ofReal (ksEps n lam Lam * ℓ ^ n) ≤
      volume { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } := by
  set R := 4 * Real.sqrt (n : ℝ) * ℓ
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hR : 0 < R := by positivity
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ c + y
  have hT_cont : Continuous T := continuous_const.add continuous_id
  have hT_mem : ∀ {r : ℝ} {y : Fin n → ℝ}, y ∈ euclBall 0 r → T y ∈ euclBall c r := fun hy ↦ by
    simpa [T, euclBall] using hy
  have hT_cl : ∀ {y : Fin n → ℝ}, y ∈ closure (euclBall 0 R) → T y ∈ closure (euclBall c R) :=
    fun hy ↦ by
      have hsub : euclBall 0 R ⊆ T ⁻¹' closure (euclBall c R) :=
        fun w hw ↦ subset_closure (hT_mem hw)
      exact closure_minimal hsub (isClosed_closure.preimage hT_cont) hy
  have hT_fd : ∀ y, HasFDerivAt T (ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := fun y ↦ by
    simpa [T] using (hasFDerivAt_const (𝕜 := ℝ) c y).add (hasFDerivAt_id y)
  have hlint_trans : (∫⁻ y in euclBall 0 R, ENNReal.ofReal (max (f (T y) / a) 0 ^ n)) =
      ENNReal.ofReal ((a⁻¹) ^ n) * ∫⁻ x in euclBall c R, ENNReal.ofReal (max (f x) 0 ^ n) := by
    have h1 : (∫⁻ y in euclBall 0 R, ENNReal.ofReal (max (f (T y)) 0 ^ n)) =
        ∫⁻ x in euclBall c R, ENNReal.ofReal (max (f x) 0 ^ n) := by
      rw [← MeasureTheory.lintegral_indicator (measurableSet_euclBall 0 R),
        ← MeasureTheory.lintegral_indicator (measurableSet_euclBall c R)]
      have heq : (fun y ↦ (euclBall 0 R).indicator
            (fun w ↦ ENNReal.ofReal (max (f (T w)) 0 ^ n)) y) =
          fun y ↦ (euclBall c R).indicator
            (fun x ↦ ENNReal.ofReal (max (f x) 0 ^ n)) (c + y) := funext fun y ↦ by
        by_cases hy : y ∈ euclBall 0 R
        · simp [hy, hT_mem hy, T]
        · have hTy : c + y ∉ euclBall c R := fun h ↦ hy (by simpa [euclBall] using h)
          simp [hy, hTy]
      rw [heq, MeasureTheory.lintegral_add_left_eq_self]
    rw [← h1, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hmax : max (f (T y) / a) 0 = a⁻¹ * max (f (T y)) 0 := by
      rw [div_eq_inv_mul, mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le), mul_zero]
    rw [hmax, mul_pow]
  have hfin_sc : (∫⁻ y in euclBall 0 R, ENNReal.ofReal (max (f (T y) / a) 0 ^ n)) ≠ ⊤ := by
    rw [hlint_trans]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin
  have hsmall_sc : (∫⁻ y in euclBall 0 R, ENNReal.ofReal (max (f (T y) / a) 0 ^ n)).toReal ^
      (1 / (n : ℝ)) ≤ (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hlint_trans, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
    have hpow : ((a⁻¹) ^ n) ^ (1 / (n : ℝ)) = a⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rw [hpow]
    calc a⁻¹ * (∫⁻ x in euclBall c R, ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ))
        ≤ a⁻¹ * (a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R))) :=
          mul_le_mul_of_nonneg_left hf_small (by positivity)
      _ = (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R) := by field_simp [ha.ne']
  have hgl := core_barrier_growth_ball hn hlam hll hR
    (u := fun y ↦ u (T y) / a) (g := fun y ↦ a⁻¹ • g (T y))
    (H := fun y ↦ a⁻¹ • H (T y)) (A := fun y ↦ A (T y)) (f := fun y ↦ f (T y) / a)
    (x₀ := x₀ - c)
    ((hcont.comp hT_cont.continuousOn fun _ hy ↦ hT_cl hy).div_const a)
    (fun y hy ↦ by
      have hg1 : HasFDerivAt (fun w ↦ u (T w)) (dotCLM (g (T y))) y := by
        simpa [Function.comp_def] using (hgrad (T y) (hT_mem hy)).comp y (hT_fd y)
      exact ((hg1.const_mul a⁻¹).congr_fderiv (by
        ext v; change a⁻¹ * dotProduct (g (T y)) v = dotProduct (a⁻¹ • g (T y)) v
        rw [smul_dotProduct, smul_eq_mul])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by dsimp; ring))
    ((hg_cont.comp hT_cont.continuousOn fun _ hy ↦ hT_mem hy).const_smul a⁻¹)
    (fun y hy ↦ (hH_symm (T y) (hT_mem hy)).smul a⁻¹)
    (fun y hy ↦ by
      have hg1 : HasFDerivAt (fun w ↦ g (T w))
          (Matrix.toLin' (H (T y))).toContinuousLinearMap y := by
        simpa [Function.comp_def] using (hg_diff (T y) (hT_mem hy)).comp y (hT_fd y)
      exact (hg1.const_smul a⁻¹).congr_fderiv (by ext v i; simp [Matrix.toLin'_apply]))
    (fun y hy ↦ hA_lo (T y) (hT_mem hy))
    (fun y hy ↦ hA_hi (T y) (hT_mem hy))
    (fun y hy ↦ div_nonneg (hu_nn (T y) (hT_cl hy)) ha.le)
    (by
      have : R / 2 = 2 * Real.sqrt (n : ℝ) * ℓ := by dsimp [R]; ring
      rw [this]; simpa [euclBall] using hx₀)
    ((div_le_one ha).mpr (by simpa [T, add_sub_cancel] using hux₀))
    (fun y hy ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hpde (T y) (hT_mem hy)) (inv_nonneg.mpr ha.le))
    hfin_sc hsmall_sc
  have hρ_eq : R / (16 * Real.sqrt (n : ℝ)) = ℓ / 4 := by
    dsimp [R]; field_simp [hsqn_pos.ne']; ring
  have hvol_eq : volume { y ∈ euclBall (0 : Fin n → ℝ) (ℓ / 4) |
        u (T y) / a ≤ ksGrowthM n lam Lam } =
      volume { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } := by
    have hpre : T ⁻¹' { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } =
        { y ∈ euclBall (0 : Fin n → ℝ) (ℓ / 4) | u (T y) / a ≤ ksGrowthM n lam Lam } := by
      ext y; simp only [Set.mem_preimage, mem_ofPred_eq, div_le_iff₀ ha]
      simp [T, euclBall]
    rw [← hpre, MeasureTheory.measure_preimage_add]
  have hconst_le : ksEps n lam Lam * ℓ ^ n ≤
      (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n * R ^ n * unitBallVol n := by
    have h1 := min_le_right (1 / 2 : ℝ)
      ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
        (4 * Real.sqrt (n : ℝ)) ^ n * unitBallVol n)
    calc ksEps n lam Lam * ℓ ^ n
        ≤ ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
            (4 * Real.sqrt (n : ℝ)) ^ n * unitBallVol n) * ℓ ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
            R ^ n * unitBallVol n := by dsimp [R]; rw [mul_pow]; ring
  rw [hρ_eq] at hgl
  calc ENNReal.ofReal (ksEps n lam Lam * ℓ ^ n)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
          R ^ n * unitBallVol n) := ENNReal.ofReal_le_ofReal hconst_le
    _ ≤ volume { y ∈ euclBall 0 (ℓ / 4) | u (T y) / a ≤ ksGrowthM n lam Lam } := hgl
    _ = volume { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } := hvol_eq

end InscribedBallCubeGrowth

section UnconditionalWeakHarnackAndHolder

variable {n : ℕ}

/-- Center `(1/2, …, 1/2)` of `unitCube n`. -/
noncomputable def unitCenter (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / 2

theorem euclBall_in_dyadicCube (m : ℕ) (idx : Fin n → Fin (2 ^ m)) :
    euclBall (dyadicCenter m idx) ((1 / (2 : ℝ) ^ m) / 4) ⊆ dyadicCube m idx := by
  intro x hx i _
  have hlt : euclNorm (x - dyadicCenter m idx) < (1 / (2 : ℝ) ^ m) / 4 := by
    simpa [euclBall] using hx
  have hci : |x i - dyadicCenter m idx i| ≤ euclNorm (x - dyadicCenter m idx) :=
    (norm_le_pi_norm (x - dyadicCenter m idx) i).trans (norm_le_euclNorm _)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : (((idx i).1 : ℝ) + 1) / (2 : ℝ) ^ m =
      ((idx i).1 : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := add_div _ _ _
  have h2 : 1 / (2 * (2 : ℝ) ^ m) = (1 / (2 : ℝ) ^ m) / 2 := by ring
  have hab := abs_lt.mp (hci.trans_lt hlt)
  dsimp [dyadicCenter] at hab
  exact ⟨by linarith [hab.1, h2], by linarith [hab.2, h1, h2]⟩

theorem dyadicParent_subset_half_ball (hn : 0 < n) {m : ℕ} (idx : Fin n → Fin (2 ^ (m + 1))) :
    dyadicCube m (dyadicParent idx) ⊆
      euclBall (dyadicCenter (m + 1) idx) (2 * Real.sqrt (n : ℝ) * (1 / (2 : ℝ) ^ (m + 1))) := by
  intro x hx
  set ℓ : ℝ := 1 / (2 : ℝ) ^ (m + 1)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hℓ : 0 < ℓ := by positivity
  have hcoord : ∀ i : Fin n, (x i - dyadicCenter (m + 1) idx i) ^ 2 ≤ ((3 / 2 : ℝ) * ℓ) ^ 2 := by
    intro i
    have hi := hx i (mem_univ i)
    set pi := (dyadicParent idx i).1
    have hci : (idx i).1 = 2 * pi ∨ (idx i).1 = 2 * pi + 1 := by
      dsimp [pi, dyadicParent]; omega
    have h2ℓ : 1 / (2 : ℝ) ^ m = 2 * ℓ := by
      dsimp [ℓ]; rw [pow_succ]; field_simp [hpow.ne']
    have hlo_x : 2 * (pi : ℝ) * ℓ ≤ x i := by
      have := hi.1
      rw [show ((dyadicParent idx i).1 : ℝ) / (2 : ℝ) ^ m = (pi : ℝ) * (1 / (2 : ℝ) ^ m) by
        rw [div_eq_mul_one_div], h2ℓ] at this; linarith
    have hhi_x : x i < (2 * (pi : ℝ) + 2) * ℓ := by
      have := hi.2
      rw [show (((dyadicParent idx i).1 : ℝ) + 1) / (2 : ℝ) ^ m =
          ((pi : ℝ) + 1) * (1 / (2 : ℝ) ^ m) by rw [div_eq_mul_one_div], h2ℓ] at this; linarith
    have hc_eq : dyadicCenter (m + 1) idx i = ((idx i).1 : ℝ) * ℓ + ℓ / 2 := by
      dsimp [dyadicCenter, ℓ]; ring
    rcases hci with h0 | h1
    · have hc0 : dyadicCenter (m + 1) idx i = 2 * (pi : ℝ) * ℓ + ℓ / 2 := by
        rw [hc_eq, h0]; push_cast; ring
      nlinarith [hlo_x, hhi_x, hc0]
    · have hc1 : dyadicCenter (m + 1) idx i = 2 * (pi : ℝ) * ℓ + (3 / 2 : ℝ) * ℓ := by
        rw [hc_eq, h1]; push_cast; ring
      nlinarith [hlo_x, hhi_x, hc1]
  have hsq : euclSq (x - dyadicCenter (m + 1) idx) ≤ (n : ℝ) * ((3 / 2 : ℝ) * ℓ) ^ 2 := by
    unfold euclSq dotProduct
    calc ∑ i : Fin n, (x - dyadicCenter (m + 1) idx) i * (x - dyadicCenter (m + 1) idx) i
        = ∑ i : Fin n, (x i - dyadicCenter (m + 1) idx i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [sq]
      _ ≤ ∑ _i : Fin n, ((3 / 2 : ℝ) * ℓ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * ((3 / 2 : ℝ) * ℓ) ^ 2 := by simp
  have hnorm_le : euclNorm (x - dyadicCenter (m + 1) idx) ≤
      (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * ℓ := by
    have hsq_rhs : (n : ℝ) * ((3 / 2 : ℝ) * ℓ) ^ 2 = ((3 / 2 : ℝ) * Real.sqrt (n : ℝ) * ℓ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    calc euclNorm (x - dyadicCenter (m + 1) idx)
        = Real.sqrt (euclSq (x - dyadicCenter (m + 1) idx)) := rfl
      _ ≤ Real.sqrt (((3 / 2 : ℝ) * Real.sqrt (n : ℝ) * ℓ) ^ 2) :=
          Real.sqrt_le_sqrt (hsq.trans_eq hsq_rhs)
      _ = (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * ℓ := Real.sqrt_sq (by positivity)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  change euclNorm (x - dyadicCenter (m + 1) idx) < 2 * Real.sqrt (n : ℝ) * ℓ
  linarith [hnorm_le, mul_pos hsqn_pos hℓ]

theorem dyadic_ball_subset_big_ball (hn : 0 < n) (m : ℕ) (idx : Fin n → Fin (2 ^ (m + 1))) :
    closure (euclBall (dyadicCenter (m + 1) idx)
        (4 * Real.sqrt (n : ℝ) * (1 / (2 : ℝ) ^ (m + 1)))) ⊆
      euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)) := by
  have hcl_sub : closure (euclBall (dyadicCenter (m + 1) idx)
        (4 * Real.sqrt (n : ℝ) * (1 / (2 : ℝ) ^ (m + 1)))) ⊆
      { x | euclNorm (x - dyadicCenter (m + 1) idx) ≤
        4 * Real.sqrt (n : ℝ) * (1 / (2 : ℝ) ^ (m + 1)) } :=
    closure_minimal (fun x hx ↦ (by simpa [euclBall] using hx :
      euclNorm (x - dyadicCenter (m + 1) idx) < _).le)
      (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const)) continuous_const)
  intro x hx
  have h1 := hcl_sub hx
  have hℓ_le : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
    linarith
  have hc_dist : euclNorm (dyadicCenter (m + 1) idx - unitCenter n) ≤ Real.sqrt (n : ℝ) / 2 := by
    have hcoord : ∀ i : Fin n, (dyadicCenter (m + 1) idx i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro i
      have hc_mem : dyadicCenter (m + 1) idx ∈ unitCube n :=
        dyadicCube_subset_unitCube (m + 1) idx (euclBall_in_dyadicCube (m + 1) idx
          (mem_euclBall_self (by positivity)))
      have hi := hc_mem i (mem_univ i)
      nlinarith [hi.1, hi.2]
    have hsq : euclSq (dyadicCenter (m + 1) idx - unitCenter n) ≤ (Real.sqrt (n : ℝ) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      unfold euclSq dotProduct
      calc ∑ i : Fin n, (dyadicCenter (m + 1) idx i - 1 / 2) *
              (dyadicCenter (m + 1) idx i - 1 / 2)
          = ∑ i : Fin n, (dyadicCenter (m + 1) idx i - 1 / 2) ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) / 2 ^ 2 := by simp; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have htri : euclNorm (x - unitCenter n) ≤
      euclNorm (x - dyadicCenter (m + 1) idx) +
        euclNorm (dyadicCenter (m + 1) idx - unitCenter n) := by
    have hsum : x - unitCenter n =
        (x - dyadicCenter (m + 1) idx) + (dyadicCenter (m + 1) idx - unitCenter n) := by abel
    rw [hsum]
    set a := x - dyadicCenter (m + 1) idx; set b := dyadicCenter (m + 1) idx - unitCenter n
    have hsq : euclSq (a + b) ≤ (euclNorm a + euclNorm b) ^ 2 := by
      have hexp : euclSq (a + b) = euclSq a + 2 * dotProduct a b + euclSq b := by
        simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, ← euclNorm_sq a, ← euclNorm_sq b]
      nlinarith [(abs_le.mp (abs_dotProduct_le_euclNorm a b)).2]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (add_nonneg (euclNorm_nonneg a) (euclNorm_nonneg b)))
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1' : euclNorm (x - dyadicCenter (m + 1) idx) ≤
      4 * Real.sqrt (n : ℝ) * (1 / (2 : ℝ) ^ (m + 1)) := h1
  change euclNorm (x - unitCenter n) < 8 * Real.sqrt (n : ℝ)
  nlinarith [htri, h1', hℓ_le, hc_dist, hsqn_pos]

/-- **Unconditional End-to-End Krylov–Safonov Weak `L^ε` & `L^p` Harnack Inequality for `C²`
Uniformly Elliptic PDEs (Caffarelli–Cabré Thm. 4.8):**
ZERO `hcube`, ZERO `hdiff`, ZERO `hCI`, ZERO smoothness on `A`!
For ANY `n ≥ 1`, `0 < lam ≤ Lam`, measurable (possibly discontinuous) `lam • 1 ⪯ A(x) ⪯ Lam • 1`,
and nonnegative `u ∈ C²(B_{8√n}(c₀))` solving `trace (A x * H x) ≤ f x`, proves for
`ε := -log (1 - ε₁) / log M_b > 0` and ALL `p ∈ (0, ε)`:
- Exact weak `L^ε` tail estimate, and
- **`(∫⁻ x in unitCube n, ofReal ((u⁺ x)^p)).toReal^(1/p) ≤ C_h * (b + c_f * ‖f⁺‖_{L^n(B_{8√n})})`**
  whenever `∃ x₀ ∈ unitCube n, u x₀ ≤ b` (and `0 ≤ b`). -/
@[main_result, cite evans2010
  "Chapter 9, Unconditional Krylov-Safonov weak Harnack inequality for C2 elliptic PDEs"
  (relation := adapted)]
theorem krylov_safonov_weak_harnack_c2 (hn : 0 < n) {lam Lam b p : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hb : 0 ≤ b)
    (hp : 0 < p)
    (hp_lt : p < -Real.log (1 - ksEps n lam Lam) / Real.log (ksGrowthM n lam Lam))
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hcont : ContinuousOn u (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))))
    (hgrad : ∀ x ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)), HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))))
    (hH_symm : ∀ x ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)), (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)), 0 ≤ u x)
    (hu_meas : Measurable u)
    (hx₀ : x₀ ∈ unitCube n) (hux₀ : u x₀ ≤ b)
    (hpde : ∀ x ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤) :
    let ε₁ := ksEps n lam Lam
    let M_b := ksGrowthM n lam Lam
    let ε := -Real.log (1 - ε₁) / Real.log M_b
    let C_p := (1 + M_b ^ p / (1 - M_b ^ p * (1 - ε₁))) ^ (1 / p)
    let c_f := 32 * Real.sqrt (n : ℝ) / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam)
    let F_n := (∫⁻ x in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ))
    0 < ε ∧ 0 < C_p ∧ 1 ≤ C_p ∧
    (∫⁻ x in unitCube n, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p) ≤
      C_p * M_b * (b + c_f * F_n) := by
  intro ε₁ M_b ε C_p c_f F_n
  set Ω₀ := euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))
  have hε₁_pos : 0 < ε₁ := ksEps_pos hn hlam hll
  have hε₁_lt1 : ε₁ < 1 := ksEps_lt_one n lam Lam
  have hMb_ge2 : 2 ≤ M_b := ksGrowthM_ge_two n lam Lam
  have hMb_gt1 : 1 < M_b := by linarith
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hω_pos : 0 < unitBallVol n := unitBallVol_pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcf_pos : 0 < c_f := by dsimp [c_f]; positivity
  have hFn_nn : 0 ≤ F_n := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hlogM : 0 < Real.log M_b := Real.log_pos hMb_gt1
  have hr_lt : M_b ^ p * (1 - ε₁) < 1 := by
    have h1 : p * Real.log M_b < -Real.log (1 - ε₁) := (lt_div_iff₀ hlogM).mp hp_lt
    have h2 : Real.log (M_b ^ p * (1 - ε₁)) < 0 := by
      rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) p).ne' (by linarith : 0 < 1 - ε₁).ne',
        Real.log_rpow (by linarith)]; linarith
    exact (Real.log_neg_iff (by positivity)).mp h2
  have hCp_ge1 : 1 ≤ C_p := by
    have h1 : (1 : ℝ) ≤ 1 + M_b ^ p / (1 - M_b ^ p * (1 - ε₁)) := by
      have : 0 < 1 - M_b ^ p * (1 - ε₁) := sub_pos.mpr hr_lt
      linarith [div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ M_b) p) this.le]
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / p) := (Real.one_rpow _).symm
      _ ≤ C_p := Real.rpow_le_rpow zero_le_one h1 (by positivity)
  have hε_pos : 0 < ε :=
    div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) hlogM
  refine ⟨hε_pos, lt_of_lt_of_le one_pos hCp_ge1, hCp_ge1, ?_⟩
  -- Prove for every `δ > 0` with `a := b + c_f * F_n + δ > 0`, then let `δ → 0⁺`!
  have hfor_δ : ∀ δ > 0,
      (∫⁻ x in unitCube n, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p) ≤
        C_p * M_b * (b + c_f * F_n + δ) := by
    intro δ hδ
    set a := b + c_f * F_n + δ
    have ha : 0 < a := by positivity
    have hFn_le_a : F_n ≤ a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
        (8 * (4 * Real.sqrt (n : ℝ)))) := by
      have hcf_mul : c_f * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
          (8 * (4 * Real.sqrt (n : ℝ)))) = 1 := by
        dsimp [c_f]
        field_simp [hsqn_pos.ne', hn_pos.ne', (Real.rpow_pos_of_pos hω_pos _).ne', hlam.ne']; ring
      have hle : c_f * F_n ≤ a := by dsimp [a]; linarith
      have hmul := mul_le_mul_of_nonneg_right hle
        (by positivity : 0 ≤ (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
          (8 * (4 * Real.sqrt (n : ℝ))))
      calc F_n = (c_f * F_n) * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
              (8 * (4 * Real.sqrt (n : ℝ)))) := by
            rw [mul_comm c_f F_n, mul_assoc, hcf_mul, mul_one]
        _ ≤ a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
              (8 * (4 * Real.sqrt (n : ℝ)))) := hmul
    -- Initial density bound on `unitCube n` (level `0`, side `ℓ = 1`, `R₀ = 4 √n`).
    have hB0_sub : closure (euclBall (unitCenter n) (4 * Real.sqrt (n : ℝ) * 1)) ⊆ Ω₀ := by
      have hcl : closure (euclBall (unitCenter n) (4 * Real.sqrt (n : ℝ) * 1)) ⊆
          { x | euclNorm (x - unitCenter n) ≤ 4 * Real.sqrt (n : ℝ) * 1 } :=
        closure_minimal (fun x hx ↦ (by simpa [euclBall] using hx :
          euclNorm (x - unitCenter n) < 4 * Real.sqrt (n : ℝ) * 1).le)
          (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
            continuous_const)
      intro x hx
      have hle : euclNorm (x - unitCenter n) ≤ 4 * Real.sqrt (n : ℝ) * 1 := hcl hx
      change euclNorm (x - unitCenter n) < 8 * Real.sqrt (n : ℝ)
      linarith [hle, hsqn_pos]
    have hinit_le : ENNReal.ofReal ε₁ ≤ volume { x ∈ unitCube n | u x ≤ M_b * a } := by
      have hQ0_eq : unitCube n = dyadicCube 0 (fun _ ↦ ⟨0, by norm_num⟩) := by
        ext x; simp [unitCube, dyadicCube]
      have hcent0 : dyadicCenter 0 (fun _ ↦ ⟨0, by norm_num⟩) = unitCenter n := by
        funext i; simp [dyadicCenter, unitCenter]
      have hx0_half : x₀ ∈ euclBall (unitCenter n) (2 * Real.sqrt (n : ℝ) * 1) := by
        have hcoord : ∀ i : Fin n, (x₀ i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i ↦ by
          have hi := hx₀ i (mem_univ i); nlinarith [hi.1, hi.2]
        have hsq : euclSq (x₀ - unitCenter n) ≤ (Real.sqrt (n : ℝ) / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          unfold euclSq dotProduct
          calc ∑ i : Fin n, (x₀ i - 1 / 2) * (x₀ i - 1 / 2)
              = ∑ i : Fin n, (x₀ i - 1 / 2) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
            _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
            _ = (n : ℝ) / 2 ^ 2 := by simp; ring
        have hle : euclNorm (x₀ - unitCenter n) ≤ Real.sqrt (n : ℝ) / 2 :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        change euclNorm (x₀ - unitCenter n) < 2 * Real.sqrt (n : ℝ) * 1
        linarith [hle, hsqn_pos]
      have hgl0 := core_barrier_growth_translated_scaled hn hlam hll one_pos ha
        (c := unitCenter n) (x₀ := x₀)
        (hcont.mono hB0_sub) (fun x hx ↦ hgrad x (hB0_sub (subset_closure hx)))
        (hg_cont.mono (subset_closure.trans hB0_sub))
        (fun x hx ↦ hH_symm x (hB0_sub (subset_closure hx)))
        (fun x hx ↦ hg_diff x (hB0_sub (subset_closure hx)))
        (fun x hx ↦ hA_lo x (hB0_sub (subset_closure hx)))
        (fun x hx ↦ hA_hi x (hB0_sub (subset_closure hx)))
        (fun x hx ↦ hu_nn x (hB0_sub hx)) hx0_half
        (by dsimp [a]; linarith [mul_nonneg hcf_pos.le hFn_nn])
        (fun x hx ↦ hpde x (hB0_sub (subset_closure hx)))
        ((lintegral_mono_set (subset_closure.trans hB0_sub)).trans_lt hf_fin.lt_top).ne
        (by
          have hsub_int : ∫⁻ x in euclBall (unitCenter n) (4 * Real.sqrt (n : ℝ) * 1),
              ENNReal.ofReal (max (f x) 0 ^ n) ≤
              ∫⁻ x in Ω₀, ENNReal.ofReal (max (f x) 0 ^ n) :=
            lintegral_mono_set (subset_closure.trans hB0_sub)
          have hr1 := Real.rpow_le_rpow ENNReal.toReal_nonneg
            (ENNReal.toReal_mono hf_fin hsub_int) (by positivity : 0 ≤ 1 / (n : ℝ))
          rw [mul_one] at hr1; rw [mul_one]; exact hr1.trans hFn_le_a)
      have hball_sub : euclBall (unitCenter n) (1 / 4) ⊆ unitCube n := by
        rw [hQ0_eq, ← hcent0]
        simpa using euclBall_in_dyadicCube 0 (fun _ : Fin n ↦ (⟨0, by norm_num⟩ : Fin (2 ^ 0)))
      have hsub_u : { x ∈ euclBall (unitCenter n) (1 / 4) | u x ≤ M_b * a } ⊆
          { x ∈ unitCube n | u x ≤ M_b * a } := fun _ hx ↦ ⟨hball_sub hx.1, hx.2⟩
      exact (by simpa using hgl0 : ENNReal.ofReal ε₁ ≤ _).trans (measure_mono hsub_u)
    have hinit : volume { x ∈ unitCube n | M_b * a < u x } ≤
        ENNReal.ofReal (1 - ε₁) * volume (unitCube n) := by
      set S₁ := { x ∈ unitCube n | u x ≤ M_b * a }
      set S₂ := { x ∈ unitCube n | M_b * a < u x }
      have hS₂_meas : MeasurableSet S₂ := (measurableSet_unitCube n).inter
        (hu_meas measurableSet_Ioi)
      have hS₁_eq : S₁ = unitCube n \ S₂ := by
        ext x; simp only [S₁, S₂, Set.mem_sdiff, mem_ofPred_eq]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, h3⟩ ↦ not_lt_of_ge h2 h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, le_of_not_gt fun h3 ↦ h2 ⟨h1, h3⟩⟩
      have hS₂_sub : S₂ ⊆ unitCube n := fun _ hx ↦ hx.1
      have hS₁_sub : S₁ ⊆ unitCube n := fun _ hx ↦ hx.1
      have hsum : volume S₁ + volume S₂ = volume (unitCube n) := by
        rw [← measure_union (by rw [hS₁_eq]; exact disjoint_sdiff_self_left) hS₂_meas,
          hS₁_eq, Set.sdiff_union_of_subset hS₂_sub]
      have hQ0_fin : volume (unitCube n) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
      have hS₁_fin : volume S₁ ≠ ⊤ := ((measure_mono hS₁_sub).trans_lt hQ0_fin).ne
      have hS₂_fin : volume S₂ ≠ ⊤ := ((measure_mono hS₂_sub).trans_lt hQ0_fin).ne
      rw [volume_unitCube, mul_one]
      have hsum_r : (volume S₁).toReal + (volume S₂).toReal = 1 := by
        rw [← ENNReal.toReal_add hS₁_fin hS₂_fin, hsum, volume_unitCube, ENNReal.toReal_one]
      have hS₁_r : ε₁ ≤ (volume S₁).toReal := by
        have h := ENNReal.toReal_mono hS₁_fin hinit_le
        rwa [ENNReal.toReal_ofReal hε₁_pos.le] at h
      have hS₂_le : (volume S₂).toReal ≤ 1 - ε₁ := by linarith
      rw [← ENNReal.ofReal_toReal hS₂_fin]
      exact ENNReal.ofReal_le_ofReal hS₂_le
    -- Discharge `hcube` unconditionally for ALL `(k, m, idx)`!
    have hcube : ∀ (k m : ℕ) (idx : Fin n → Fin (2 ^ (m + 1))),
        ENNReal.ofReal (1 - ε₁) * volume (dyadicCube (m + 1) idx) <
          volume ({ x ∈ unitCube n | (M_b * a) * M_b ^ (k + 1) < u x } ∩
            dyadicCube (m + 1) idx) →
        dyadicCube m (dyadicParent idx) ⊆
          { x ∈ unitCube n | (M_b * a) * M_b ^ k < u x } := by
      intro k m idx hgt x₀ hx₀
      refine ⟨dyadicCube_subset_unitCube m (dyadicParent idx) hx₀, ?_⟩
      by_contra hle; push Not at hle
      set ℓ : ℝ := 1 / (2 : ℝ) ^ (m + 1)
      have hℓ : 0 < ℓ := by positivity
      have hℓ_le1 : ℓ ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have hBm_sub := dyadic_ball_subset_big_ball hn m idx
      set ak := (M_b * a) * M_b ^ k
      have hak_ge : a ≤ ak := by
        dsimp [ak]
        calc a ≤ M_b * a := by nlinarith [hMb_ge2, ha]
          _ = M_b * a * 1 := (mul_one _).symm
          _ ≤ M_b * a * M_b ^ k :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hMb_gt1.le) (by positivity)
      have hak_pos : 0 < ak := ha.trans_le hak_ge
      have hsmall_m : (∫⁻ x in euclBall (dyadicCenter (m + 1) idx) (4 * Real.sqrt (n : ℝ) * ℓ),
          ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
          ak * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
            (8 * (4 * Real.sqrt (n : ℝ) * ℓ))) := by
        calc (∫⁻ x in euclBall (dyadicCenter (m + 1) idx) (4 * Real.sqrt (n : ℝ) * ℓ),
                ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ))
            ≤ F_n := Real.rpow_le_rpow ENNReal.toReal_nonneg
                (ENNReal.toReal_mono hf_fin (lintegral_mono_set (subset_closure.trans hBm_sub)))
                (by positivity)
          _ ≤ a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * (4 * Real.sqrt (n : ℝ)))) :=
              hFn_le_a
          _ ≤ ak * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
                (8 * (4 * Real.sqrt (n : ℝ) * ℓ))) := by
              refine mul_le_mul hak_ge
                (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
                (by positivity) hak_pos.le
              nlinarith [hℓ_le1, hsqn_pos]
      have hgl_m := core_barrier_growth_translated_scaled hn hlam hll hℓ hak_pos
        (c := dyadicCenter (m + 1) idx) (x₀ := x₀)
        (hcont.mono hBm_sub) (fun x hx ↦ hgrad x (hBm_sub (subset_closure hx)))
        (hg_cont.mono (subset_closure.trans hBm_sub))
        (fun x hx ↦ hH_symm x (hBm_sub (subset_closure hx)))
        (fun x hx ↦ hg_diff x (hBm_sub (subset_closure hx)))
        (fun x hx ↦ hA_lo x (hBm_sub (subset_closure hx)))
        (fun x hx ↦ hA_hi x (hBm_sub (subset_closure hx)))
        (fun x hx ↦ hu_nn x (hBm_sub hx))
        (dyadicParent_subset_half_ball hn idx hx₀) hle
        (fun x hx ↦ hpde x (hBm_sub (subset_closure hx)))
        ((lintegral_mono_set (subset_closure.trans hBm_sub)).trans_lt hf_fin.lt_top).ne
        hsmall_m
      have hvol_Q : volume (dyadicCube (m + 1) idx) = ENNReal.ofReal (ℓ ^ n) := by
        rw [volume_dyadicCube]; congr 1; simp [ℓ]
      have hS₁_ge : ENNReal.ofReal ε₁ * volume (dyadicCube (m + 1) idx) ≤
          volume { x ∈ dyadicCube (m + 1) idx | u x ≤ (M_b * a) * M_b ^ (k + 1) } := by
        rw [hvol_Q, ← ENNReal.ofReal_mul hε₁_pos.le]
        refine hgl_m.trans (measure_mono fun x hx ↦ ?_)
        refine ⟨euclBall_in_dyadicCube (m + 1) idx hx.1, ?_⟩
        calc u x ≤ M_b * ak := hx.2
          _ = (M_b * a) * M_b ^ (k + 1) := by dsimp [ak]; rw [pow_succ]; ring
      set Q := dyadicCube (m + 1) idx
      set T₁ := { x ∈ Q | u x ≤ (M_b * a) * M_b ^ (k + 1) }
      set T₂ := { x ∈ unitCube n | (M_b * a) * M_b ^ (k + 1) < u x } ∩ Q
      have hT₂_meas : MeasurableSet T₂ :=
        ((measurableSet_unitCube n).inter (hu_meas measurableSet_Ioi)).inter
          (measurableSet_dyadicCube (m + 1) idx)
      have hT₁_eq : T₁ = Q \ T₂ := by
        ext x; simp only [T₁, T₂, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]; constructor
        · rintro ⟨hxQ, hle'⟩; exact ⟨hxQ, fun ⟨⟨_, hlt'⟩, _⟩ ↦ not_lt_of_ge hle' hlt'⟩
        · rintro ⟨hxQ, hnot⟩
          refine ⟨hxQ, le_of_not_gt fun hlt' ↦ ?_⟩
          exact hnot ⟨⟨dyadicCube_subset_unitCube _ _ hxQ, hlt'⟩, hxQ⟩
      have hT₁_sub : T₁ ⊆ Q := fun _ hx ↦ hx.1
      have hT₂_sub : T₂ ⊆ Q := Set.inter_subset_right
      have hsum : volume T₁ + volume T₂ = volume Q := by
        rw [← measure_union (by rw [hT₁_eq]; exact disjoint_sdiff_self_left) hT₂_meas,
          hT₁_eq, Set.sdiff_union_of_subset hT₂_sub]
      have hQ_fin : volume Q < ⊤ := volume_dyadicCube_lt_top (m + 1) idx
      have hT₁_fin : volume T₁ ≠ ⊤ := ((measure_mono hT₁_sub).trans_lt hQ_fin).ne
      have hT₂_fin : volume T₂ ≠ ⊤ := ((measure_mono hT₂_sub).trans_lt hQ_fin).ne
      have hsum_r : (volume T₁).toReal + (volume T₂).toReal = (volume Q).toReal := by
        rw [← ENNReal.toReal_add hT₁_fin hT₂_fin, hsum]
      have hT₁_r : ε₁ * (volume Q).toReal ≤ (volume T₁).toReal := by
        have h := ENNReal.toReal_mono hT₁_fin hS₁_ge
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₁_pos.le] at h
      have hT₂_r : (1 - ε₁) * (volume Q).toReal < (volume T₂).toReal := by
        have h := ENNReal.toReal_strict_mono hT₂_fin hgt
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
      linarith
    have hwh := krylov_safonov_weak_harnack_lp hε₁_pos hε₁_lt1 hMb_gt1
      (by positivity : 0 < M_b * a) hp hp_lt hu_meas hinit hcube
    have hres := hwh.2.2.2.2
    rw [volume_unitCube, ENNReal.toReal_one, Real.one_rpow, mul_one] at hres
    linarith [hres]
  by_contra hlt; push Not at hlt
  set L := (∫⁻ x in unitCube n, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p)
  set R₀ := C_p * M_b * (b + c_f * F_n)
  have hCM_pos : 0 < C_p * M_b := by positivity
  set δ := (L - R₀) / (2 * (C_p * M_b))
  have hδ : 0 < δ := by positivity
  have h := hfor_δ δ hδ
  have hmul : C_p * M_b * δ = (L - R₀) / 2 := by dsimp [δ]; field_simp [hCM_pos.ne']
  linarith

/-- **Unconditional Continuous-Scale Hölder Oscillation Decay for General Base `σ ∈ (0, 1)`:**
generalizes `holder_osc_continuous_decay` from dyadic ratio `1 / 2` to arbitrary `σ ∈ (0, 1)`. -/
theorem holder_osc_geom_decay {σ θ α R Cf : ℝ} {ω : ℝ → ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (_hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hgap : 1 - θ < σ ^ α) (hR : 0 < R) (hCf : 0 ≤ Cf)
    (hmono : MonotoneOn ω (Ioc 0 R))
    (hshrink : ∀ r ∈ Ioc 0 R, ω (σ * r) ≤ (1 - θ) * ω r + Cf * r) :
    let C : ℝ := max (ω R) (Cf * R / (σ ^ α - (1 - θ)))
    ∀ r ∈ Ioc 0 R, ω r ≤ (σ ^ (-α) * C) * (r / R) ^ α := by
  intro C r hr
  have hden : 0 < σ ^ α - (1 - θ) := sub_pos.mpr hgap
  have hC_ge : Cf * R ≤ C * (σ ^ α - (1 - θ)) :=
    (div_le_iff₀ hden).mp (le_max_right (ω R) (Cf * R / (σ ^ α - (1 - θ))))
  have hC_nn : 0 ≤ C := (div_nonneg (mul_nonneg hCf hR.le) hden.le).trans (le_max_right _ _)
  have hgeom : ∀ k : ℕ, ω (σ ^ k * R) ≤ C * (σ ^ α) ^ k := by
    intro k; induction k with
    | zero => simp only [pow_zero, one_mul, mul_one]; exact le_max_left (ω R) _
    | succ k ih =>
      have hmem : σ ^ k * R ∈ Ioc 0 R :=
        ⟨by positivity, by nlinarith [pow_le_one₀ hσ0.le hσ1.le (n := k), hR]⟩
      have hpow_cmp : σ ^ k ≤ (σ ^ α) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (by calc σ = σ ^ (1 : ℝ) := (Real.rpow_one σ).symm
              _ ≤ σ ^ α := Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1.le hα1.le) k
      have heq : σ ^ (k + 1) * R = σ * (σ ^ k * R) := by rw [pow_succ']; ring
      rw [heq]
      calc ω (σ * (σ ^ k * R))
          ≤ (1 - θ) * ω (σ ^ k * R) + Cf * (σ ^ k * R) := hshrink _ hmem
        _ ≤ (1 - θ) * (C * (σ ^ α) ^ k) + (Cf * R) * σ ^ k := by
            have h1 : (1 - θ) * ω (σ ^ k * R) ≤ (1 - θ) * (C * (σ ^ α) ^ k) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
            have h2 : Cf * (σ ^ k * R) = (Cf * R) * σ ^ k := by ring
            linarith
        _ ≤ (1 - θ) * (C * (σ ^ α) ^ k) + (C * (σ ^ α - (1 - θ))) * (σ ^ α) ^ k := by
            refine add_le_add le_rfl ?_
            exact mul_le_mul hC_ge hpow_cmp (by positivity) ((mul_nonneg hCf hR.le).trans hC_ge)
        _ = C * (σ ^ α) ^ (k + 1) := by rw [pow_succ]; ring
  have hlogσ : 0 < Real.log (σ⁻¹) := Real.log_pos (one_lt_inv₀ hσ0 |>.mpr hσ1)
  have hRr_ge1 : 1 ≤ R / r := (one_le_div hr.1).mpr hr.2
  let k : ℕ := Nat.floor (Real.log (R / r) / Real.log (σ⁻¹))
  have hk_le : (σ⁻¹) ^ k ≤ R / r := by
    have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg hRr_ge1) hlogσ.le)
    have hmul := (le_div_iff₀ hlogσ).mp hfl
    rw [← Real.exp_log (pow_pos (inv_pos.mpr hσ0) k),
      ← Real.exp_log (div_pos hR hr.1), Real.log_pow]
    exact Real.exp_le_exp.mpr hmul
  have hlt_k1 : R / r < (σ⁻¹) ^ (k + 1) := by
    have hfl := Nat.lt_floor_add_one (Real.log (R / r) / Real.log (σ⁻¹))
    have hmul := (div_lt_iff₀ hlogσ).mp hfl
    rw [← Real.exp_log (div_pos hR hr.1),
      ← Real.exp_log (pow_pos (inv_pos.mpr hσ0) (k + 1)), Real.log_pow]
    push_cast; exact Real.exp_lt_exp.mpr hmul
  have hr_le : r ≤ σ ^ k * R := by
    have h1 := mul_le_mul_of_nonneg_left hk_le (mul_nonneg (pow_nonneg hσ0.le k) hr.1.le)
    have hL : σ ^ k * r * (σ⁻¹) ^ k = r := by
      rw [mul_comm (σ ^ k) r, mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ0.ne', one_pow, mul_one]
    have hR' : σ ^ k * r * (R / r) = σ ^ k * R := by field_simp [hr.1.ne']
    linarith
  have hmem_k : σ ^ k * R ∈ Ioc 0 R :=
    ⟨by positivity, by nlinarith [pow_le_one₀ hσ0.le hσ1.le (n := k), hR]⟩
  have hpow_ub : σ ^ k ≤ σ⁻¹ * (r / R) := by
    have h1 := mul_lt_mul_of_pos_left hlt_k1
      (div_pos (mul_pos (pow_pos hσ0 (k + 1)) hr.1) hR)
    have hL : σ ^ (k + 1) * r / R * (R / r) = σ ^ (k + 1) := by field_simp [hR.ne', hr.1.ne']
    have hR' : σ ^ (k + 1) * r / R * (σ⁻¹) ^ (k + 1) = r / R := by
      rw [show σ ^ (k + 1) * r / R * (σ⁻¹) ^ (k + 1) =
        (σ ^ (k + 1) * (σ⁻¹) ^ (k + 1)) * (r / R) by ring,
        ← mul_pow, mul_inv_cancel₀ hσ0.ne', one_pow, one_mul]
    rw [hL, hR'] at h1
    have h2 : σ ^ k = σ⁻¹ * σ ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hσ0.ne', one_mul]
    rw [h2]; exact (mul_le_mul_of_nonneg_left h1.le (inv_nonneg.mpr hσ0.le))
  have hrpow : (σ ^ α) ^ k ≤ σ ^ (-α) * (r / R) ^ α := by
    have heq : (σ ^ α) ^ k = (σ ^ k) ^ α := by
      rw [← Real.rpow_natCast (σ ^ α) k, ← Real.rpow_mul hσ0.le, mul_comm,
        Real.rpow_mul hσ0.le, Real.rpow_natCast]
    have hinv_p : (σ⁻¹) ^ α = σ ^ (-α) := by
      rw [Real.inv_rpow hσ0.le, Real.rpow_neg hσ0.le]
    rw [heq, ← hinv_p, ← Real.mul_rpow (inv_nonneg.mpr hσ0.le) (div_nonneg hr.1.le hR.le)]
    exact Real.rpow_le_rpow (by positivity) hpow_ub hα0.le
  calc ω r ≤ ω (σ ^ k * R) := hmono hr hmem_k hr_le
    _ ≤ C * (σ ^ α) ^ k := hgeom k
    _ ≤ C * (σ ^ (-α) * (r / R) ^ α) := mul_le_mul_of_nonneg_left hrpow hC_nn
    _ = (σ ^ (-α) * C) * (r / R) ^ α := by ring

set_option maxHeartbeats 800000 in
-- Two-sided rescaling invokes `krylov_safonov_weak_harnack_c2` twice over local `let`/`set` terms.
/-- **Unconditional Interior `C^{0,α}` Hölder Continuity Theorem for `C²` Uniformly Elliptic PDEs
(Caffarelli–Cabré Prop. 4.10 / Krylov–Safonov 1979):**
ZERO `hshrink`, ZERO `hcube`, ZERO `hdiff`, ZERO `hCI`, ZERO smoothness on `A`!
For ANY `n ≥ 1`, `0 < lam ≤ Lam`, `z₀ : Fin n → ℝ`, `R > 0`, measurable (possibly discontinuous)
`lam • 1 ⪯ A(x) ⪯ Lam • 1`, and `u ∈ C²(euclBall z₀ R)` solving `trace (A x * H x) = f x`
with `f ∈ L^n(euclBall z₀ R)`: proves explicitly `0 < α < 1`, `0 < C`, and
**`∀ r ∈ (0, R], osc (B_r) u ≤ C * (osc (B_R) u + R * ‖f‖_{L^n}) * (r / R)^α`**! -/
@[main_result, cite evans2010
  "Chapter 9, Unconditional interior C^{0,alpha} Holder regularity for C2 elliptic PDEs"
  (relation := adapted)]
theorem krylov_safonov_holder_c2 (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {z₀ : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (euclBall z₀ R))
    (hgrad : ∀ x ∈ euclBall z₀ R, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall z₀ R))
    (hH_symm : ∀ x ∈ euclBall z₀ R, (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall z₀ R,
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall z₀ R, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall z₀ R, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_meas : Measurable u)
    (hu_bdd_lo : BddBelow (u '' euclBall z₀ R))
    (hu_bdd_hi : BddAbove (u '' euclBall z₀ R))
    (hpde : ∀ x ∈ euclBall z₀ R, Matrix.trace (A x * H x) = f x)
    (hf_fin : (∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n)) ≠ ⊤) :
    ∃ (α C_osc : ℝ), 0 < α ∧ α < 1 ∧ 0 < C_osc ∧
      ∀ r ∈ Ioc 0 R,
        sSup (u '' euclBall z₀ r) - sInf (u '' euclBall z₀ r) ≤
          C_osc * ((sSup (u '' euclBall z₀ R) - sInf (u '' euclBall z₀ R)) +
            R * (∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n)).toReal ^ (1 / (n : ℝ))) *
            (r / R) ^ α := by
  set ε₁ := ksEps n lam Lam
  set M_b := ksGrowthM n lam Lam
  have hε₁_pos : 0 < ε₁ := ksEps_pos hn hlam hll
  have hε₁_lt1 : ε₁ < 1 := ksEps_lt_one n lam Lam
  have hMb_ge2 : 2 ≤ M_b := ksGrowthM_ge_two n lam Lam
  have hMb_gt1 : 1 < M_b := by linarith
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsqn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hω_pos : 0 < unitBallVol n := unitBallVol_pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set ε := -Real.log (1 - ε₁) / Real.log M_b
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
    (Real.log_pos hMb_gt1)
  set p := ε / 2
  have hp : 0 < p := by positivity
  have hp_lt : p < ε := by dsimp [p]; linarith
  set C_p := (1 + M_b ^ p / (1 - M_b ^ p * (1 - ε₁))) ^ (1 / p)
  set C_h := C_p * M_b
  have hCp_ge1 : 1 ≤ C_p := by
    have hr_lt : M_b ^ p * (1 - ε₁) < 1 := by
      have h1 : p * Real.log M_b < -Real.log (1 - ε₁) :=
        (lt_div_iff₀ (Real.log_pos hMb_gt1)).mp hp_lt
      have h2 : Real.log (M_b ^ p * (1 - ε₁)) < 0 := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) p).ne' (by linarith : 0 < 1 - ε₁).ne',
          Real.log_rpow (by linarith)]; linarith
      exact (Real.log_neg_iff (by positivity)).mp h2
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / p) := (Real.one_rpow _).symm
      _ ≤ C_p := Real.rpow_le_rpow zero_le_one (by
          have : 0 < 1 - M_b ^ p * (1 - ε₁) := sub_pos.mpr hr_lt
          linarith [div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ M_b) p) this.le])
          (by positivity)
  have hCh_ge1 : 1 ≤ C_h := by dsimp [C_h]; nlinarith [hCp_ge1, hMb_ge2]
  set σ := 1 / (16 * Real.sqrt (n : ℝ))
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := by rw [div_lt_one (by positivity)]; linarith
  set c_vol := (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * unitBallVol n)
  have hcvol_pos : 0 < c_vol := by positivity
  set θ := 1 / (2 * C_h * c_vol ^ (-(1 / p)))
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    have hcvol_le1 : c_vol ≤ 1 := by
      have hball_le_cube : euclBall (0 : Fin n → ℝ) (1 / 2) ⊆
          Set.univ.pi fun _ : Fin n ↦ Ico (-1 / 2 : ℝ) (1 / 2) := fun x hx i _ ↦ by
        have hlt : euclNorm x < 1 / 2 := by simpa [euclBall] using hx
        have hci : |x i| ≤ euclNorm x := (norm_le_pi_norm x i).trans (norm_le_euclNorm x)
        have h := abs_lt.mp (hci.trans_lt hlt)
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hv := measure_mono hball_le_cube (μ := volume)
      rw [← ENNReal.ofReal_toReal (volume_euclBall_lt_top (1 / 2 : ℝ)).ne,
        volume_euclBall_toReal (by norm_num), Real.volume_pi_Ico] at hv
      have hprod : ∏ _i : Fin n, ENNReal.ofReal ((1 / 2 : ℝ) - (-1 / 2 : ℝ)) = 1 := by
        rw [show (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 by norm_num]; simp
      rw [hprod] at hv
      have hle : (1 / 2 : ℝ) ^ n * unitBallVol n ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hv
        rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
      dsimp [c_vol]; linarith
    have hpow_ge1 : 1 ≤ c_vol ^ (-(1 / p)) := by
      rw [Real.rpow_neg hcvol_pos.le, one_le_inv₀ (by positivity)]
      exact Real.rpow_le_one hcvol_pos.le hcvol_le1 (by positivity)
    rw [div_lt_one (by positivity)]; nlinarith [hCh_ge1, hpow_ge1]
  set α := min (1 / 2 : ℝ) (-Real.log (1 - θ / 2) / Real.log (σ⁻¹))
  have hlogσ : 0 < Real.log (σ⁻¹) := Real.log_pos (one_lt_inv₀ hσ0 |>.mpr hσ1)
  have hα0 : 0 < α :=
    lt_min (by norm_num) (div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) hlogσ)
  have hα1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hgap : 1 - θ < σ ^ α := by
    have hle_exp : α ≤ -Real.log (1 - θ / 2) / Real.log (σ⁻¹) := min_le_right _ _
    have h1 : α * Real.log (σ⁻¹) ≤ -Real.log (1 - θ / 2) := (le_div_iff₀ hlogσ).mp hle_exp
    have h2 : Real.log (1 - θ / 2) ≤ α * Real.log σ := by
      rw [Real.log_inv] at h1; linarith
    have h3 : 1 - θ / 2 ≤ σ ^ α := by
      rw [← Real.exp_log (by linarith : 0 < 1 - θ / 2), Real.rpow_def_of_pos hσ0, mul_comm]
      exact Real.exp_le_exp.mpr h2
    linarith
  set c_f := 32 * Real.sqrt (n : ℝ) / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam)
  set F_all := (∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n)).toReal ^ (1 / (n : ℝ))
  set C_f := 2 * c_f * F_all
  have hcf_pos : 0 < c_f := by positivity
  have hFall_nn : 0 ≤ F_all := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hCf_nn : 0 ≤ C_f := by positivity
  set ω : ℝ → ℝ := fun r ↦ sSup (u '' euclBall z₀ r) - sInf (u '' euclBall z₀ r)
  have hmono : MonotoneOn ω (Ioc 0 R) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hsub : u '' euclBall z₀ r₁ ⊆ u '' euclBall z₀ r₂ :=
      Set.image_mono fun x hx ↦ (by simpa [euclBall] using hx : euclNorm (x - z₀) < r₁).trans_le hle
    have hne1 : (u '' euclBall z₀ r₁).Nonempty := ⟨u z₀, z₀, mem_euclBall_self hr₁.1, rfl⟩
    have h1 := csSup_le_csSup (hu_bdd_hi.mono (Set.image_mono fun x hx ↦
      (by simpa [euclBall] using hx : euclNorm (x - z₀) < r₂).trans_le hr₂.2)) hne1 hsub
    have h2 := csInf_le_csInf (hu_bdd_lo.mono (Set.image_mono fun x hx ↦
      (by simpa [euclBall] using hx : euclNorm (x - z₀) < r₂).trans_le hr₂.2)) hne1 hsub
    dsimp [ω]; linarith
  -- Key step: prove `ω (σ * r) ≤ (1 - θ) * ω r + C_f * r` for ALL `r ∈ (0, R]`!
  have hshrink : ∀ r ∈ Ioc 0 R, ω (σ * r) ≤ (1 - θ) * ω r + C_f * r := by
    intro r hr
    set s_r := r / (8 * Real.sqrt (n : ℝ))
    have hsr : 0 < s_r := div_pos hr.1 (by positivity)
    set m_r := sInf (u '' euclBall z₀ r)
    set M_r := sSup (u '' euclBall z₀ r)
    set m' := sInf (u '' euclBall z₀ (σ * r))
    set M' := sSup (u '' euclBall z₀ (σ * r))
    have hne_r : (u '' euclBall z₀ r).Nonempty := ⟨u z₀, z₀, mem_euclBall_self hr.1, rfl⟩
    have hne_sr : (u '' euclBall z₀ (σ * r)).Nonempty :=
      ⟨u z₀, z₀, mem_euclBall_self (mul_pos hσ0 hr.1), rfl⟩
    have hbdd_lo_r : BddBelow (u '' euclBall z₀ r) :=
      hu_bdd_lo.mono (Set.image_mono fun x hx ↦
        (by simpa [euclBall] using hx : euclNorm (x - z₀) < r).trans_le hr.2)
    have hbdd_hi_r : BddAbove (u '' euclBall z₀ r) :=
      hu_bdd_hi.mono (Set.image_mono fun x hx ↦
        (by simpa [euclBall] using hx : euclNorm (x - z₀) < r).trans_le hr.2)
    have hm_le : ∀ x ∈ euclBall z₀ r, m_r ≤ u x := fun x hx ↦ csInf_le hbdd_lo_r ⟨x, hx, rfl⟩
    have hM_ge : ∀ x ∈ euclBall z₀ r, u x ≤ M_r := fun x hx ↦ le_csSup hbdd_hi_r ⟨x, hx, rfl⟩
    have hm_le_M : m_r ≤ M_r := (hm_le z₀ (mem_euclBall_self hr.1)).trans
      (hM_ge z₀ (mem_euclBall_self hr.1))
    have hsub_σ : euclBall z₀ (σ * r) ⊆ euclBall z₀ r := fun x hx ↦
      (by simpa [euclBall] using hx : euclNorm (x - z₀) < σ * r).trans (by nlinarith [hσ1, hr.1])
    have hmm' : m_r ≤ m' := csInf_le_csInf hbdd_lo_r hne_sr (Set.image_mono hsub_σ)
    have hM'M : M' ≤ M_r := csSup_le_csSup hbdd_hi_r hne_sr (Set.image_mono hsub_σ)
    -- Affine rescaling `Ψ(y) := z₀ + s_r • (y - unitCenter n)` maps `B_{8√n}(c₀)` to `B_r(z₀)`.
    let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ z₀ + s_r • (y - unitCenter n)
    have hΨ_cont : Continuous Ψ :=
      continuous_const.add ((continuous_id.sub continuous_const).const_smul s_r)
    have hΨ_meas : Measurable Ψ := hΨ_cont.measurable
    have hΨ_fd : ∀ y, HasFDerivAt Ψ (s_r • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := fun y ↦ by
      have h1 := (hasFDerivAt_id y).sub (hasFDerivAt_const (𝕜 := ℝ) (unitCenter n) y)
      have h2 := (hasFDerivAt_const (𝕜 := ℝ) z₀ y).add (h1.const_smul s_r)
      simpa [Ψ] using h2
    have hΨ_mem : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
        Ψ y ∈ euclBall z₀ r := fun y hy ↦ by
      have hlt : euclNorm (y - unitCenter n) < 8 * Real.sqrt (n : ℝ) := by
        simpa [euclBall] using hy
      have heq : Ψ y - z₀ = s_r • (y - unitCenter n) := by dsimp [Ψ]; abel
      have hnorm : euclNorm (s_r • (y - unitCenter n)) = s_r * euclNorm (y - unitCenter n) := by
        unfold euclNorm
        have hsq : euclSq (s_r • (y - unitCenter n)) = s_r ^ 2 * euclSq (y - unitCenter n) := by
          simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg s_r), Real.sqrt_sq hsr.le]
      change euclNorm (Ψ y - z₀) < r; rw [heq, hnorm]
      calc s_r * euclNorm (y - unitCenter n)
          < s_r * (8 * Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left hlt hsr
        _ = r := by dsimp [s_r]; field_simp [hsqn_pos.ne']
    have hΨ_half : ∀ y ∈ euclBall (unitCenter n) (1 / 2), Ψ y ∈ euclBall z₀ (σ * r) := fun y hy ↦ by
      have hlt : euclNorm (y - unitCenter n) < 1 / 2 := by simpa [euclBall] using hy
      have heq : Ψ y - z₀ = s_r • (y - unitCenter n) := by dsimp [Ψ]; abel
      have hnorm : euclNorm (s_r • (y - unitCenter n)) = s_r * euclNorm (y - unitCenter n) := by
        unfold euclNorm
        have hsq : euclSq (s_r • (y - unitCenter n)) = s_r ^ 2 * euclSq (y - unitCenter n) := by
          simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg s_r), Real.sqrt_sq hsr.le]
      change euclNorm (Ψ y - z₀) < σ * r; rw [heq, hnorm]
      calc s_r * euclNorm (y - unitCenter n)
          < s_r * (1 / 2) := mul_lt_mul_of_pos_left hlt hsr
        _ = σ * r := by dsimp [s_r, σ]; field_simp [hsqn_pos.ne']; ring
    have hBhalf_sub : euclBall (unitCenter n) (1 / 2) ⊆ unitCube n := fun y hy i _ ↦ by
      have hlt : euclNorm (y - unitCenter n) < 1 / 2 := by simpa [euclBall] using hy
      have hci : |y i - 1 / 2| ≤ euclNorm (y - unitCenter n) :=
        (norm_le_pi_norm (y - unitCenter n) i).trans (norm_le_euclNorm _)
      have h := abs_lt.mp (hci.trans_lt hlt); exact ⟨by linarith [h.1], by linarith [h.2]⟩
    -- Change of variables via `lintegral_image_eq_lintegral_abs_det_fderiv_mul`!
    have hlint_f : (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
        ENNReal.ofReal (max (s_r ^ 2 * |f (Ψ y)|) 0 ^ n)) ≤
        ENNReal.ofReal (s_r ^ n) * ∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n) := by
      have himg : Ψ '' euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)) = euclBall z₀ r := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact hΨ_mem y hy
        · intro hx
          refine ⟨unitCenter n + s_r⁻¹ • (x - z₀), ?_, by dsimp [Ψ]; simp [smul_smul, hsr.ne']⟩
          change euclNorm ((unitCenter n + s_r⁻¹ • (x - z₀)) - unitCenter n) < 8 * Real.sqrt (n : ℝ)
          rw [add_sub_cancel_left]
          have hnorm : euclNorm (s_r⁻¹ • (x - z₀)) = s_r⁻¹ * euclNorm (x - z₀) := by
            unfold euclNorm
            have hsq : euclSq (s_r⁻¹ • (x - z₀)) = (s_r⁻¹) ^ 2 * euclSq (x - z₀) := by
              simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          rw [hnorm]
          have hx' : euclNorm (x - z₀) < r := by simpa [euclBall] using hx
          calc s_r⁻¹ * euclNorm (x - z₀) < s_r⁻¹ * r := mul_lt_mul_of_pos_left hx' (by positivity)
            _ = 8 * Real.sqrt (n : ℝ) := by dsimp [s_r]; field_simp [hsqn_pos.ne', hr.1.ne']
      have hinj : InjOn Ψ (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))) := fun y₁ _ y₂ _ h ↦ by
        have h1 : s_r • (y₁ - unitCenter n) = s_r • (y₂ - unitCenter n) := add_left_cancel h
        have h2 : y₁ - unitCenter n = y₂ - unitCenter n := smul_right_injective _ hsr.ne' h1
        exact sub_left_injective h2
      have hdet : |(s_r • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = s_r ^ n := by
        change |(s_r • LinearMap.id (R := ℝ) (M := Fin n → ℝ)).det| = s_r ^ n
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
          abs_of_pos (pow_pos hsr n)]
      have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
        (measurableSet_euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))
        (fun y _ ↦ (hΨ_fd y).hasFDerivWithinAt) hinj
        (fun x ↦ ENNReal.ofReal (|f x| ^ n))
      rw [himg] at hcov
      simp_rw [hdet] at hcov
      calc ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
              ENNReal.ofReal (max (s_r ^ 2 * |f (Ψ y)|) 0 ^ n)
          = ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
              ENNReal.ofReal (s_r ^ n) *
                (ENNReal.ofReal (s_r ^ n) * ENNReal.ofReal (|f (Ψ y)| ^ n)) := by
            refine lintegral_congr fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [max_eq_left (by positivity), mul_pow, ← pow_mul,
              show 2 * n = n + n by omega, pow_add, mul_assoc]
        _ = ENNReal.ofReal (s_r ^ n) *
              ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
                ENNReal.ofReal (s_r ^ n) * ENNReal.ofReal (|f (Ψ y)| ^ n) :=
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (s_r ^ n) * ∫⁻ x in euclBall z₀ r, ENNReal.ofReal (|f x| ^ n) := by
            rw [hcov]
        _ ≤ ENNReal.ofReal (s_r ^ n) * ∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n) :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set fun x hx ↦
              (by simpa [euclBall] using hx : euclNorm (x - z₀) < r).trans_le hr.2) bot_le
    have hfin_f : (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
        ENNReal.ofReal (max (s_r ^ 2 * |f (Ψ y)|) 0 ^ n)) ≠ ⊤ :=
      (hlint_f.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin.lt_top)).ne
    have hFn_bound : (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
        ENNReal.ofReal (max (s_r ^ 2 * |f (Ψ y)|) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤ r * F_all := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin) hlint_f
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (by positivity : 0 ≤ 1 / (n : ℝ))
      rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        ← Real.rpow_natCast s_r n, ← Real.rpow_mul hsr.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h2
      have hsr_le : s_r ≤ r := by
        dsimp [s_r]; exact div_le_self hr.1.le (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_right hsr_le hFall_nn)
    have hΨ_cube : ∀ y ∈ unitCube n, Ψ y ∈ euclBall z₀ r := fun y hy ↦
      hΨ_mem y (by
        have hci : ∀ i, |y i - 1 / 2| ≤ 1 / 2 := fun i ↦ by
          have hi : 0 ≤ y i ∧ y i < 1 := hy i (mem_univ i)
          exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
        have hsq : euclSq (y - unitCenter n) ≤ (Real.sqrt (n : ℝ) / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          unfold euclSq dotProduct
          calc ∑ i : Fin n, (y i - 1 / 2) * (y i - 1 / 2)
              ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                nlinarith [(abs_le.mp (hci i)).1, (abs_le.mp (hci i)).2]
            _ = (n : ℝ) / 2 ^ 2 := by simp; ring
        have hle : euclNorm (y - unitCenter n) ≤ Real.sqrt (n : ℝ) / 2 :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        change euclNorm (y - unitCenter n) < 8 * Real.sqrt (n : ℝ)
        linarith [hle, hsqn_pos])
    -- Apply `krylov_safonov_weak_harnack_c2` to `v₁ := u ∘ Ψ - m_r` and `v₂ := M_r - u ∘ Ψ`.
    have hwh_v1 : ∀ δ > 0, (∫⁻ y in unitCube n,
        ENNReal.ofReal (max (u (Ψ y) - m_r) 0 ^ p)).toReal ^ (1 / p) ≤
        C_h * ((m' - m_r + δ) + c_f * (r * F_all)) := by
      intro δ hδ
      have hlt_inf : m' < m' + δ := by linarith
      obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := exists_lt_of_csInf_lt hne_sr hlt_inf
      let y₁ := unitCenter n + s_r⁻¹ • (x₁ - z₀)
      have hpre_half : Ψ y₁ = x₁ := by dsimp [Ψ, y₁]; simp [smul_smul, hsr.ne']
      have hy₁_mem : y₁ ∈ unitCube n := by
        apply hBhalf_sub
        change euclNorm ((unitCenter n + s_r⁻¹ • (x₁ - z₀)) - unitCenter n) < 1 / 2
        rw [add_sub_cancel_left]
        have hnorm : euclNorm (s_r⁻¹ • (x₁ - z₀)) = s_r⁻¹ * euclNorm (x₁ - z₀) := by
          unfold euclNorm
          have hsq : euclSq (s_r⁻¹ • (x₁ - z₀)) = (s_r⁻¹) ^ 2 * euclSq (x₁ - z₀) := by
            simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        rw [hnorm]
        have hx₁_lt' : euclNorm (x₁ - z₀) < σ * r := by simpa [euclBall] using hx₁
        calc s_r⁻¹ * euclNorm (x₁ - z₀) < s_r⁻¹ * (σ * r) :=
              mul_lt_mul_of_pos_left hx₁_lt' (by positivity)
          _ = 1 / 2 := by dsimp [s_r, σ]; field_simp [hsqn_pos.ne', hr.1.ne']; ring
      have hB_r_sub : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
          Ψ y ∈ euclBall z₀ R := fun y hy ↦
        (by simpa [euclBall] using hΨ_mem y hy : euclNorm (Ψ y - z₀) < r).trans_le hr.2
      have hwh := krylov_safonov_weak_harnack_c2 hn hlam hll (by linarith [hmm'] : 0 ≤ m' - m_r + δ)
        hp hp_lt
        (u := fun y ↦ u (Ψ y) - m_r) (g := fun y ↦ s_r • g (Ψ y))
        (H := fun y ↦ s_r ^ 2 • H (Ψ y)) (A := fun y ↦ A (Ψ y))
        (f := fun y ↦ s_r ^ 2 * |f (Ψ y)|) (x₀ := y₁)
        ((hcont.comp hΨ_cont.continuousOn hB_r_sub).sub continuousOn_const)
        (fun y hy ↦ by
          have hg1 : HasFDerivAt (fun w ↦ u (Ψ w)) (s_r • dotCLM (g (Ψ y))) y := by
            have := (hgrad (Ψ y) (hB_r_sub y hy)).comp y (hΨ_fd y)
            simpa [Function.comp_def] using this
          exact (hg1.sub_const m_r).congr_fderiv (by
            ext v; change s_r * dotProduct (g (Ψ y)) v = dotProduct (s_r • g (Ψ y)) v
            rw [smul_dotProduct, smul_eq_mul]))
        ((hg_cont.comp hΨ_cont.continuousOn hB_r_sub).const_smul s_r)
        (fun y hy ↦ (hH_symm (Ψ y) (hB_r_sub y hy)).smul (s_r ^ 2))
        (fun y hy ↦ by
          have hg1 : HasFDerivAt (fun w ↦ g (Ψ w))
              (s_r • (Matrix.toLin' (H (Ψ y))).toContinuousLinearMap) y := by
            have := (hg_diff (Ψ y) (hB_r_sub y hy)).comp y (hΨ_fd y)
            simpa [Function.comp_def] using this
          exact (hg1.const_smul s_r).congr_fderiv (by
            ext v i; simp [Matrix.toLin'_apply, smul_smul, sq]))
        (fun y hy ↦ hA_lo (Ψ y) (hB_r_sub y hy))
        (fun y hy ↦ hA_hi (Ψ y) (hB_r_sub y hy))
        (fun y hy ↦ sub_nonneg.mpr (hm_le (Ψ y) (hΨ_mem y hy)))
        ((hu_meas.comp hΨ_meas).sub measurable_const)
        hy₁_mem (by rw [hpre_half]; linarith)
        (fun y hy ↦ by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hpde (Ψ y) (hB_r_sub y hy)]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg s_r))
        hfin_f
      exact hwh.2.2.2.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFn_bound (by positivity)))
        (by positivity))
    have hwh_v2 : ∀ δ > 0, (∫⁻ y in unitCube n,
        ENNReal.ofReal (max (M_r - u (Ψ y)) 0 ^ p)).toReal ^ (1 / p) ≤
        C_h * ((M_r - M' + δ) + c_f * (r * F_all)) := by
      intro δ hδ
      obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_gt⟩ := exists_lt_of_lt_csSup hne_sr (by linarith : M' - δ < M')
      let y₂ := unitCenter n + s_r⁻¹ • (x₂ - z₀)
      have hpre_half : Ψ y₂ = x₂ := by dsimp [Ψ, y₂]; simp [smul_smul, hsr.ne']
      have hy₂_mem : y₂ ∈ unitCube n := by
        apply hBhalf_sub
        change euclNorm ((unitCenter n + s_r⁻¹ • (x₂ - z₀)) - unitCenter n) < 1 / 2
        rw [add_sub_cancel_left]
        have hnorm : euclNorm (s_r⁻¹ • (x₂ - z₀)) = s_r⁻¹ * euclNorm (x₂ - z₀) := by
          unfold euclNorm
          have hsq : euclSq (s_r⁻¹ • (x₂ - z₀)) = (s_r⁻¹) ^ 2 * euclSq (x₂ - z₀) := by
            simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        rw [hnorm]
        have hx₂_lt' : euclNorm (x₂ - z₀) < σ * r := by simpa [euclBall] using hx₂
        calc s_r⁻¹ * euclNorm (x₂ - z₀) < s_r⁻¹ * (σ * r) :=
              mul_lt_mul_of_pos_left hx₂_lt' (by positivity)
          _ = 1 / 2 := by dsimp [s_r, σ]; field_simp [hsqn_pos.ne', hr.1.ne']; ring
      have hB_r_sub : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
          Ψ y ∈ euclBall z₀ R := fun y hy ↦
        (by simpa [euclBall] using hΨ_mem y hy : euclNorm (Ψ y - z₀) < r).trans_le hr.2
      have hwh := krylov_safonov_weak_harnack_c2 hn hlam hll (by linarith [hM'M] : 0 ≤ M_r - M' + δ)
        hp hp_lt
        (u := fun y ↦ M_r - u (Ψ y)) (g := fun y ↦ -(s_r • g (Ψ y)))
        (H := fun y ↦ -(s_r ^ 2 • H (Ψ y))) (A := fun y ↦ A (Ψ y))
        (f := fun y ↦ s_r ^ 2 * |f (Ψ y)|) (x₀ := y₂)
        (continuousOn_const.sub (hcont.comp hΨ_cont.continuousOn hB_r_sub))
        (fun y hy ↦ by
          have hg1 : HasFDerivAt (fun w ↦ u (Ψ w)) (s_r • dotCLM (g (Ψ y))) y := by
            have := (hgrad (Ψ y) (hB_r_sub y hy)).comp y (hΨ_fd y)
            simpa [Function.comp_def] using this
          exact ((hasFDerivAt_const (𝕜 := ℝ) M_r y).sub hg1).congr_fderiv (by
            ext v; change 0 - s_r * dotProduct (g (Ψ y)) v = dotProduct (-(s_r • g (Ψ y))) v
            rw [zero_sub, neg_dotProduct, smul_dotProduct, smul_eq_mul]))
        ((hg_cont.comp hΨ_cont.continuousOn hB_r_sub).const_smul s_r).neg
        (fun y hy ↦ ((hH_symm (Ψ y) (hB_r_sub y hy)).smul (s_r ^ 2)).neg)
        (fun y hy ↦ by
          have hg1 : HasFDerivAt (fun w ↦ g (Ψ w))
              (s_r • (Matrix.toLin' (H (Ψ y))).toContinuousLinearMap) y := by
            have := (hg_diff (Ψ y) (hB_r_sub y hy)).comp y (hΨ_fd y)
            simpa [Function.comp_def] using this
          exact (hg1.const_smul s_r).neg.congr_fderiv (by
            ext v i; simp [Matrix.toLin'_apply, smul_smul, sq]))
        (fun y hy ↦ hA_lo (Ψ y) (hB_r_sub y hy))
        (fun y hy ↦ hA_hi (Ψ y) (hB_r_sub y hy))
        (fun y hy ↦ sub_nonneg.mpr (hM_ge (Ψ y) (hΨ_mem y hy)))
        (measurable_const.sub (hu_meas.comp hΨ_meas))
        hy₂_mem (by rw [hpre_half]; linarith)
        (fun y hy ↦ by
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, hpde (Ψ y) (hB_r_sub y hy)]
          have : -f (Ψ y) ≤ |f (Ψ y)| := neg_le_abs _
          nlinarith [sq_nonneg s_r])
        hfin_f
      exact hwh.2.2.2.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFn_bound (by positivity)))
        (by positivity))
    -- Pigeonhole on `B_{1/2}(c₀) ⊆ unitCube n` + Markov inequality!
    set Bh := euclBall (unitCenter n) (1 / 2)
    have hBh_meas : MeasurableSet Bh := measurableSet_euclBall _ _
    have hBh_vol : (volume Bh).toReal = (1 / 2 : ℝ) ^ n * unitBallVol n := by
      rw [volume_euclBall_center, volume_euclBall_toReal (by norm_num)]
    have hBh_fin : volume Bh < ⊤ := by
      rw [volume_euclBall_center]; exact volume_euclBall_lt_top _
    set S_hi := { y ∈ Bh | (m_r + M_r) / 2 ≤ u (Ψ y) }
    set S_lo := { y ∈ Bh | u (Ψ y) ≤ (m_r + M_r) / 2 }
    have hShi_fin : volume S_hi < ⊤ := (measure_mono fun _ hx ↦ hx.1).trans_lt hBh_fin
    have hSlo_fin : volume S_lo < ⊤ := (measure_mono fun _ hx ↦ hx.1).trans_lt hBh_fin
    have hsum_Bh : (volume Bh).toReal ≤ (volume S_hi).toReal + (volume S_lo).toReal := by
      have hcov : volume Bh ≤ volume S_hi + volume S_lo :=
        (measure_mono fun y hy ↦ by
          rcases le_total ((m_r + M_r) / 2) (u (Ψ y)) with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩).trans (measure_union_le _ _)
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hShi_fin.ne, hSlo_fin.ne⟩) hcov
      rwa [ENNReal.toReal_add hShi_fin.ne hSlo_fin.ne] at h
    have hmarkov : ∀ {S : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ},
        MeasurableSet S → S ⊆ Bh →
        (∀ y ∈ S, (M_r - m_r) / 2 ≤ v y) →
        (∀ y ∈ unitCube n, v y ≤ M_r - m_r) →
        c_vol ≤ (volume S).toReal →
        ((M_r - m_r) / 2) * c_vol ^ (1 / p) ≤
          (∫⁻ y in unitCube n, ENNReal.ofReal (max (v y) 0 ^ p)).toReal ^ (1 / p) := by
      intro S v hS_meas hSB hlb hub hvol
      have hSQ : S ⊆ unitCube n := hSB.trans hBhalf_sub
      have hlint : ENNReal.ofReal (((M_r - m_r) / 2) ^ p) * volume S ≤
          ∫⁻ y in unitCube n, ENNReal.ofReal (max (v y) 0 ^ p) := by
        calc ENNReal.ofReal (((M_r - m_r) / 2) ^ p) * volume S
            = ∫⁻ y in unitCube n,
                S.indicator (fun _ ↦ ENNReal.ofReal (((M_r - m_r) / 2) ^ p)) y := by
              rw [MeasureTheory.lintegral_indicator hS_meas, MeasureTheory.setLIntegral_const,
                Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hSQ]
          _ ≤ ∫⁻ y in unitCube n, ENNReal.ofReal (max (v y) 0 ^ p) :=
              lintegral_mono_ae (μ := volume.restrict (unitCube n))
                ((ae_restrict_mem (measurableSet_unitCube n)).mono fun y _ ↦ by
                  by_cases hy : y ∈ S
                  · rw [Set.indicator_of_mem hy]
                    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith)
                      ((hlb y hy).trans (le_max_left _ _)) hp.le)
                  · rw [Set.indicator_of_notMem hy]; exact bot_le)
      have hv_fin : (∫⁻ y in unitCube n, ENNReal.ofReal (max (v y) 0 ^ p)) ≠ ⊤ := by
        have h1 : ∫⁻ y in unitCube n, ENNReal.ofReal (max (v y) 0 ^ p) ≤
            ENNReal.ofReal ((M_r - m_r) ^ p) * volume (unitCube n) := by
          calc ∫⁻ y in unitCube n, ENNReal.ofReal (max (v y) 0 ^ p)
              ≤ ∫⁻ _ in unitCube n, ENNReal.ofReal ((M_r - m_r) ^ p) :=
                lintegral_mono_ae (μ := volume.restrict (unitCube n))
                  ((ae_restrict_mem (measurableSet_unitCube n)).mono fun y hy ↦
                    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
                      (max_le (hub y hy) (by linarith)) hp.le))
            _ = ENNReal.ofReal ((M_r - m_r) ^ p) * volume (unitCube n) :=
                MeasureTheory.setLIntegral_const _ _
        exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [volume_unitCube]; exact ENNReal.one_lt_top))).ne
      have hreal := ENNReal.toReal_mono hv_fin hlint
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
      have h2 : ((M_r - m_r) / 2) ^ p * c_vol ≤
          (∫⁻ y in unitCube n, ENNReal.ofReal (max (v y) 0 ^ p)).toReal :=
        (mul_le_mul_of_nonneg_left hvol (by positivity)).trans hreal
      have hrt := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / p)
      rw [Real.mul_rpow (by positivity) hcvol_pos.le,
        ← Real.rpow_mul (by linarith), mul_one_div_cancel hp.ne', Real.rpow_one] at hrt
      exact hrt
    have hCh_pos : 0 < C_h := lt_of_lt_of_le one_pos hCh_ge1
    have hθ_eq : θ * (M_r - m_r) = ((M_r - m_r) / 2) * c_vol ^ (1 / p) / C_h := by
      dsimp [θ]; rw [Real.rpow_neg hcvol_pos.le]
      field_simp [hCh_pos.ne', (Real.rpow_pos_of_pos hcvol_pos _).ne']
    have hc_f_le : c_f * (r * F_all) ≤ C_f * r := by
      have hnn : 0 ≤ c_f * F_all := mul_nonneg hcf_pos.le hFall_nn
      calc c_f * (r * F_all) = (c_f * F_all) * r := by ring
        _ ≤ (2 * (c_f * F_all)) * r := mul_le_mul_of_nonneg_right (by linarith) hr.1.le
        _ = C_f * r := by dsimp [C_f]; ring
    rcases le_total c_vol (volume S_hi).toReal with hhi | hlo
    · have hfor : ∀ δ > 0, θ * (M_r - m_r) ≤ (m' - m_r + δ) + C_f * r := fun δ hδ ↦ by
        have hlb := hmarkov (hBh_meas.inter ((hu_meas.comp hΨ_meas) measurableSet_Ici))
          (fun _ hx ↦ hx.1) (v := fun y ↦ u (Ψ y) - m_r)
          (fun y hy ↦ by
            have h2 : (m_r + M_r) / 2 ≤ u (Ψ y) := hy.2
            linarith)
          (fun y hy ↦ by linarith [hM_ge (Ψ y) (hΨ_cube y hy)]) hhi
        have hcomb := hlb.trans (hwh_v1 δ hδ)
        have hdiv : θ * (M_r - m_r) ≤ (m' - m_r + δ) + c_f * (r * F_all) := by
          rw [hθ_eq, div_le_iff₀ hCh_pos]; linarith
        linarith [hc_f_le]
      have hfin : θ * (M_r - m_r) ≤ (m' - m_r) + C_f * r := by
        by_contra hlt; push Not at hlt
        set δ := (θ * (M_r - m_r) - ((m' - m_r) + C_f * r)) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hstep := hfor δ hδ
        dsimp [δ] at hstep; linarith
      dsimp [ω]; linarith [hM'M]
    · have hlo' : c_vol ≤ (volume S_lo).toReal := by
        have : c_vol = (volume Bh).toReal / 2 := by dsimp [c_vol]; rw [hBh_vol]; ring
        linarith
      have hfor : ∀ δ > 0, θ * (M_r - m_r) ≤ (M_r - M' + δ) + C_f * r := fun δ hδ ↦ by
        have hlb := hmarkov (hBh_meas.inter ((hu_meas.comp hΨ_meas) measurableSet_Iic))
          (fun _ hx ↦ hx.1) (v := fun y ↦ M_r - u (Ψ y))
          (fun y hy ↦ by
            have h2 : u (Ψ y) ≤ (m_r + M_r) / 2 := hy.2
            linarith)
          (fun y hy ↦ by linarith [hm_le (Ψ y) (hΨ_cube y hy)]) hlo'
        have hcomb := hlb.trans (hwh_v2 δ hδ)
        have hdiv : θ * (M_r - m_r) ≤ (M_r - M' + δ) + c_f * (r * F_all) := by
          rw [hθ_eq, div_le_iff₀ hCh_pos]; linarith
        linarith [hc_f_le]
      have hfin : θ * (M_r - m_r) ≤ (M_r - M') + C_f * r := by
        by_contra hlt; push Not at hlt
        set δ := (θ * (M_r - m_r) - ((M_r - M') + C_f * r)) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hstep := hfor δ hδ
        dsimp [δ] at hstep; linarith
      dsimp [ω]; linarith [hmm']
  have hdec := holder_osc_geom_decay hσ0 hσ1 hθ0 hθ1 hα0 hα1 hgap hR hCf_nn hmono hshrink
  set K_f := 2 * c_f / (σ ^ α - (1 - θ))
  set C_osc := σ ^ (-α) * max 1 K_f
  have hden : 0 < σ ^ α - (1 - θ) := sub_pos.mpr hgap
  have hCosc_pos : 0 < C_osc := by
    have : 0 < max 1 K_f := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  refine ⟨α, C_osc, hα0, hα1, hCosc_pos, fun r hr ↦ ?_⟩
  have hωR_nn : 0 ≤ ω R := by
    have h1 : sInf (u '' euclBall z₀ R) ≤ u z₀ := csInf_le hu_bdd_lo ⟨z₀, mem_euclBall_self hR, rfl⟩
    have h2 : u z₀ ≤ sSup (u '' euclBall z₀ R) := le_csSup hu_bdd_hi ⟨z₀, mem_euclBall_self hR, rfl⟩
    dsimp [ω]; linarith
  have hmax_le : max (ω R) (C_f * R / (σ ^ α - (1 - θ))) ≤
      max 1 K_f * (ω R + R * F_all) := by
    refine max_le ?_ ?_
    · calc ω R = 1 * ω R := (one_mul _).symm
        _ ≤ max 1 K_f * (ω R + R * F_all) :=
            mul_le_mul (le_max_left _ _) (by linarith [mul_nonneg hR.le hFall_nn])
              hωR_nn (le_trans zero_le_one (le_max_left _ _))
    · calc C_f * R / (σ ^ α - (1 - θ))
          = K_f * (R * F_all) := by dsimp [C_f, K_f]; ring
        _ ≤ max 1 K_f * (ω R + R * F_all) :=
            mul_le_mul (le_max_right _ _) (by linarith [hωR_nn])
              (mul_nonneg hR.le hFall_nn) (le_trans zero_le_one (le_max_left _ _))
  calc ω r ≤ (σ ^ (-α) * max (ω R) (C_f * R / (σ ^ α - (1 - θ)))) * (r / R) ^ α := hdec r hr
    _ ≤ (σ ^ (-α) * (max 1 K_f * (ω R + R * F_all))) * (r / R) ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity))
          (Real.rpow_nonneg (div_nonneg hr.1.le hR.le) α)
    _ = C_osc * (ω R + R * F_all) * (r / R) ^ α := by dsimp [C_osc]; ring

end UnconditionalWeakHarnackAndHolder

end OptimizationDynamics.PDE.Viscosity
