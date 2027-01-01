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
import Mathlib.MeasureTheory.Measure.Hausdorff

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

set_option linter.style.longFile 6000

namespace OptimizationDynamics.PDE.Viscosity

private lemma dotCLM_apply {n : ℕ} (g v : Fin n → ℝ) :
    dotCLM g v = dotProduct g v := rfl

open Set Filter Topology MeasureTheory Finset
open scoped BigOperators ENNReal Matrix NNReal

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

/-- First derivative identity for `coreBarrierProfile q s₀` at EVERY `s : ℝ` (`s₀ > 0`).
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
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

/-- Second derivative identity for `coreBarrierProfile q s₀` at EVERY `s : ℝ` (`s₀ > 0`).
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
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

theorem continuous_coreBarrierProfile'' (q : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Continuous (coreBarrierProfile'' q s₀) := by
  have hcon : coreBarrierProfile'' q s₀ = fun s ↦
      q * (q + 1) * (max s s₀) ^ (-q - 2) := funext fun s ↦ by
    unfold coreBarrierProfile''; split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]
  rw [hcon]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun s ↦ Or.inl (lt_of_lt_of_le hs₀
      (le_max_right s s₀)).ne')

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
   **`-(2 q (q + 2) s₀^(-q-1) Lam n / R²) ≤ trace (A * coreBarrierHess q s₀ R x)`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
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
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ)) n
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
  whenever `∃ x₀ ∈ unitCube n, u x₀ ≤ b` (and `0 ≤ b`).
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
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
**`∀ r ∈ (0, R], osc (B_r) u ≤ C * (osc (B_R) u + R * ‖f‖_{L^n}) * (r / R)^α`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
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
          refine ⟨unitCenter n + s_r⁻¹ • (x - z₀), ?_, by simp [Ψ, smul_smul, hsr.ne']⟩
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

/-! ## Section 3: Viscosity Pucci Theory & Viscosity ABP Maximum Principle -/

section ViscosityPucciAndABP

variable {n : ℕ}

private theorem ks_euclNorm_add_le (a b : Fin n → ℝ) :
    euclNorm (a + b) ≤ euclNorm a + euclNorm b := by
  have hsq : euclSq (a + b) ≤ (euclNorm a + euclNorm b) ^ 2 := by
    have hexp : euclSq (a + b) = euclSq a + 2 * dotProduct a b + euclSq b := by
      simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, ← euclNorm_sq a, ← euclNorm_sq b]
    nlinarith [(abs_le.mp (abs_dotProduct_le_euclNorm a b)).2]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (euclNorm_nonneg a) (euclNorm_nonneg b)))

private theorem ks_euclNorm_sub_le (a b c : Fin n → ℝ) :
    euclNorm (a - c) ≤ euclNorm (a - b) + euclNorm (b - c) := by
  rw [show a - c = (a - b) + (b - c) by abel]; exact ks_euclNorm_add_le _ _

private theorem ks_euclNorm_neg (v : Fin n → ℝ) : euclNorm (-v) = euclNorm v := by
  unfold euclNorm
  congr 1; simp only [euclSq, dotProduct, Pi.neg_apply, neg_mul_neg]

private theorem ks_euclNorm_smul (c : ℝ) (v : Fin n → ℝ) :
    euclNorm (c • v) = |c| * euclNorm v := by
  unfold euclNorm
  have hsq : euclSq (c • v) = c ^ 2 * euclSq v := by
    simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem ks_euclNorm_le_sqrt_mul_norm (v : Fin n → ℝ) :
    euclNorm v ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
  have hsq : euclSq v ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    simpa [Fintype.card_fin] using euclSq_le_card_mul_norm_sq v
  calc euclNorm v = Real.sqrt (euclSq v) := rfl
    _ ≤ Real.sqrt ((n : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (n : ℝ) * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg v)]

theorem ks_isHermitian_of_isSymm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM

private theorem ks_posSemidef_smul_one {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨ks_isHermitian_of_isSymm (Matrix.isSymm_one.smul c), fun v ↦ by
      rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hc (euclSq_nonneg v)⟩

private theorem ks_posDef_smul_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨ks_isHermitian_of_isSymm (Matrix.isSymm_one.smul c), fun v hv ↦ by
      rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos hc (lt_of_le_of_ne (euclSq_nonneg v) fun hz ↦
        hv ((euclSq_eq_zero_iff v).mp hz.symm))⟩

private theorem ks_memJet2_of_fderiv_grad_on {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {φ : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hx : x ∈ Ω)
    (hφ : ∀ y ∈ Ω, HasFDerivAt φ (dotCLM (g y)) y)
    (hH_symm : (H x).IsSymm)
    (hg : ∀ y ∈ Ω, HasFDerivAt g (Matrix.toLin' (H y)).toContinuousLinearMap y) :
    memSuperjet2 φ x (g x) (H x) ∧ memSubjet2 φ x (g x) (H x) := by
  have hbound : ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      |φ y - φ x - dotProduct (g x) (y - x) - (1 / 2 : ℝ) * quadForm (H x) (y - x)| ≤
        ε * euclSq (y - x) := by
    intro ε hε
    set η := ε / ((n : ℝ) + 1)
    have hη : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp (hg x hx).isLittleO) hη)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hΩ x hx
    set δ := min δ₁ δ₂
    refine Metric.eventually_nhds_iff.mpr ⟨δ, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
    set h := y - x
    have hray_Ω : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω := fun t ht ↦ hball₂ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      have hy_lt : ‖h‖ < δ₂ := (by simpa [dist_eq_norm] using hy : ‖h‖ < δ).trans_le
        (min_le_right _ _)
      nlinarith [ht.2, norm_nonneg h])
    have hray_δ1 : ∀ t ∈ Icc (0 : ℝ) 1, dist (x + t • h) x < δ₁ := fun t ht ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have hy_lt : ‖h‖ < δ₁ := (by simpa [dist_eq_norm] using hy : ‖h‖ < δ).trans_le
        (min_le_left _ _)
      nlinarith [ht.2, norm_nonneg h]
    let ψ : ℝ → ℝ := fun t ↦
      φ (x + t • h) - φ x - t * dotProduct (g x) h - (t ^ 2 / 2) * quadForm (H x) h
    have hψ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ
        (dotProduct (g (x + t • h) - g x - (H x).mulVec (t • h)) h) t := fun t ht ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x
      have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • h)) (dotProduct (g (x + t • h)) h) t :=
        ((hφ _ (hray_Ω t ht)).comp_hasDerivAt t hp).congr_deriv (dotCLM_apply _ _)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * dotProduct (g x) h) (dotProduct (g x) h) t := by
        simpa using (hasDerivAt_id t).mul_const (dotProduct (g x) h)
      have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * quadForm (H x) h)
          (t * quadForm (H x) h) t := by
        have := ((hasDerivAt_pow 2 t).div_const 2).mul_const (quadForm (H x) h)
        exact this.congr_deriv (by ring)
      refine (((h1.sub_const (φ x)).sub h2).sub h3).congr_deriv ?_
      rw [sub_dotProduct, sub_dotProduct, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
      unfold quadForm; rw [dotProduct_comm ((H x).mulVec h) h]
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt
    have hψ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        |dotProduct (g (x + t • h) - g x - (H x).mulVec (t • h)) h| ≤ ε * euclSq h := fun t ht ↦ by
      have ho := hball₁ (hray_δ1 t ht)
      rw [add_sub_cancel_left] at ho
      have hnorm_le : ‖g (x + t • h) - g x - (H x).mulVec (t • h)‖ ≤ η * ‖h‖ := by
        calc ‖g (x + t • h) - g x - (H x).mulVec (t • h)‖
            ≤ η * ‖t • h‖ := ho
          _ = η * (t * ‖h‖) := by rw [norm_smul, Real.norm_of_nonneg ht.1]
          _ ≤ η * ‖h‖ := by
            have h1 : t * ‖h‖ ≤ ‖h‖ := mul_le_of_le_one_left (norm_nonneg h) ht.2
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      calc |dotProduct (g (x + t • h) - g x - (H x).mulVec (t • h)) h|
          ≤ euclNorm (g (x + t • h) - g x - (H x).mulVec (t • h)) * euclNorm h :=
              abs_dotProduct_le_euclNorm _ _
        _ ≤ (Real.sqrt (n : ℝ) * ‖g (x + t • h) - g x - (H x).mulVec (t • h)‖) *
              (Real.sqrt (n : ℝ) * ‖h‖) :=
              mul_le_mul (ks_euclNorm_le_sqrt_mul_norm _) (ks_euclNorm_le_sqrt_mul_norm _)
                (euclNorm_nonneg _) (by positivity)
        _ ≤ (Real.sqrt (n : ℝ) * (η * ‖h‖)) * (Real.sqrt (n : ℝ) * ‖h‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)) (by positivity)
        _ = (n : ℝ) * η * ‖h‖ ^ 2 := by
              rw [show Real.sqrt (n : ℝ) * (η * ‖h‖) * (Real.sqrt (n : ℝ) * ‖h‖) =
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * η * ‖h‖ ^ 2 by ring,
                Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ ≤ ε * euclSq h := by
              have hsq : ‖h‖ ^ 2 ≤ euclSq h := by
                have := norm_le_euclNorm h
                nlinarith [norm_nonneg h, euclNorm_nonneg h, euclNorm_sq h]
              have hcoef : (n : ℝ) * η ≤ ε := by
                dsimp [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith [hε]
              nlinarith [sq_nonneg ‖h‖, euclSq_nonneg h]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ 1 = φ y - φ x - dotProduct (g x) h - (1 / 2 : ℝ) * quadForm (H x) h := by
      simp [ψ, h]
    have hmvt : ∃ t ∈ Ioo (0 : ℝ) 1,
        dotProduct (g (x + t • h) - g x - (H x).mulVec (t • h)) h = (ψ 1 - ψ 0) / (1 - 0) :=
      exists_hasDerivAt_eq_slope ψ _ zero_lt_one hψ_cont
        (fun t ht ↦ hψ_d t (Ioo_subset_Icc_self ht))
    obtain ⟨t, ht, ht_eq⟩ := hmvt
    have h1 : ψ 1 = dotProduct (g (x + t • h) - g x - (H x).mulVec (t • h)) h := by
      rw [hψ0, sub_zero, sub_zero, div_one] at ht_eq; exact ht_eq.symm
    rw [← hψ1, h1]; exact hψ_bd t (Ioo_subset_Icc_self ht)
  exact ⟨⟨hH_symm, fun ε hε ↦ (hbound ε hε).mono fun y hy ↦ by linarith [(abs_le.mp hy).2]⟩,
    ⟨hH_symm, fun ε hε ↦ (hbound ε hε).mono fun y hy ↦ by linarith [(abs_le.mp hy).1]⟩⟩

private theorem ks_trace_bound_of_psd {lam Lam : ℝ} (_hll : lam ≤ Lam) (hlam : 0 < lam)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hlo : (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hhi : (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef) :
    0 ≤ Matrix.trace A ∧ Matrix.trace A ≤ Lam * (n : ℝ) := by
  constructor
  · have h := hlo.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at h
    nlinarith [hlam, Nat.cast_nonneg (α := ℝ) n]
  · have h := hhi.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at h
    linarith

private theorem ks_volume_sphere_eq_zero {ρ : ℝ} (hρ : 0 < ρ) :
    volume { x : Fin n → ℝ | euclNorm x = ρ } = 0 := by
  have hsub : { x : Fin n → ℝ | euclNorm x = ρ } ⊆
      (⋂ k : ℕ, euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1))) \ euclBall 0 ρ := by
    intro x hx
    refine ⟨Set.mem_iInter.mpr fun k ↦ ?_, ?_⟩
    · change euclNorm (x - 0) < ρ + 1 / ((k : ℝ) + 1)
      rw [sub_zero, hx]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    · intro hlt; change euclNorm (x - 0) < ρ at hlt; rw [sub_zero, hx] at hlt; linarith
  have hanti : Antitone fun k : ℕ ↦ euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1)) := by
    intro i j hij x hx
    change euclNorm (x - 0) < ρ + 1 / ((i : ℝ) + 1)
    have hlt : euclNorm (x - 0) < ρ + 1 / ((j : ℝ) + 1) := hx
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hI : volume (⋂ k : ℕ, euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1))) =
      ⨅ k : ℕ, volume (euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1))) :=
    hanti.measure_iInter (fun k ↦ (measurableSet_euclBall 0 _).nullMeasurableSet)
      ⟨0, (volume_euclBall_lt_top _).ne⟩
  have hlim : Tendsto (fun k : ℕ ↦ volume (euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1))))
      atTop (𝓝 (volume (euclBall (0 : Fin n → ℝ) ρ))) := by
    have hvol : ∀ r > 0, volume (euclBall (0 : Fin n → ℝ) r) =
        ENNReal.ofReal (r ^ n * unitBallVol n) := fun r hr ↦ by
      rw [← ENNReal.ofReal_toReal (volume_euclBall_lt_top r).ne, volume_euclBall_toReal hr]
    have hcon : (fun k : ℕ ↦ volume (euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1)))) =
        fun (k : ℕ) ↦ ENNReal.ofReal ((ρ + 1 / ((k : ℝ) + 1)) ^ n * unitBallVol n) :=
      funext fun k ↦ hvol (ρ + 1 / ((k : ℝ) + 1))
        (add_pos hρ (one_div_pos.mpr (Nat.cast_add_one_pos k)))
    rw [hcon, hvol ρ hρ]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hr_lim : Tendsto (fun k : ℕ ↦ ρ + 1 / ((k : ℝ) + 1)) atTop (𝓝 ρ) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add ρ
    exact (hr_lim.pow n).mul_const (unitBallVol n)
  have hle : volume (⋂ k : ℕ, euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1))) ≤
      volume (euclBall (0 : Fin n → ℝ) ρ) := by
    rw [hI]
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ iInf_le _ k)
  have hdiff : volume ((⋂ k : ℕ, euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1))) \
      euclBall 0 ρ) = 0 := by
    have hsub' : euclBall (0 : Fin n → ℝ) ρ ⊆
        ⋂ k : ℕ, euclBall (0 : Fin n → ℝ) (ρ + 1 / ((k : ℝ) + 1)) :=
      Set.subset_iInter fun k x hx ↦ by
        have hlt : euclNorm (x - 0) < ρ := hx
        change euclNorm (x - 0) < ρ + 1 / ((k : ℝ) + 1)
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    rw [measure_sdiff hsub' (measurableSet_euclBall 0 ρ).nullMeasurableSet
      (volume_euclBall_lt_top ρ).ne]
    exact tsub_eq_zero_of_le hle
  exact measure_mono_null hsub hdiff

/-- Superadditivity of the minimal Pucci operator `pucciMinus`. -/
theorem pucciMinus_add_ge {lam Lam : ℝ} (hll : lam ≤ Lam)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    pucciMinus lam Lam hM + pucciMinus lam Lam hN ≤
      pucciMinus lam Lam (hM.add hN) := by
  obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll (hM.add hN)
  rw [← htr, Matrix.mul_add, Matrix.trace_add]
  exact add_le_add (pucciMinus_le_trace_le_pucciPlus hM hlo hhi).1
    (pucciMinus_le_trace_le_pucciPlus hN hlo hhi).1

/-- Negation duality: `pucciMinus lam Lam (-M) = -pucciPlus lam Lam M`. -/
theorem pucciMinus_neg_eq_neg_pucciPlus {lam Lam : ℝ} (hll : lam ≤ Lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    pucciMinus lam Lam hM.neg = -pucciPlus lam Lam hM := by
  have h1 : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef →
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef →
      -pucciPlus lam Lam hM ≤ Matrix.trace (A * (-M)) := fun A hlo hhi ↦ by
    rw [Matrix.mul_neg, Matrix.trace_neg]
    linarith [(pucciMinus_le_trace_le_pucciPlus hM hlo hhi).2]
  have hle : -pucciPlus lam Lam hM ≤ pucciMinus lam Lam hM.neg := by
    obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll hM.neg
    rw [← htr]; exact h1 A hlo hhi
  have hge : pucciMinus lam Lam hM.neg ≤ -pucciPlus lam Lam hM := by
    obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll hM
    -- Construct the dual maximizer for `pucciPlus` by flipping eigenvalues of `M`.
    let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hUUt : U * Uᵀ = 1 := by
      have h := (hM.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ).2.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hUtU : Uᵀ * U = 1 := by
      have h := (hM.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ).2.1
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    let d : Fin n → ℝ := fun i ↦ if 0 ≤ hM.eigenvalues i then Lam else lam
    let B : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
    have hpsd_diag : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) →
        (U * Matrix.diagonal f * Uᵀ).PosSemidef := fun f hf ↦ by
      have hd : (Matrix.diagonal f).PosSemidef :=
        Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply,
                star_trivial, eq_comm]; split_ifs with h <;> simp [h],
           fun v ↦ by
            rw [star_trivial]; simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hf i, mul_self_nonneg (v i)]⟩
      rw [show Uᵀ = Uᴴ from (Matrix.conjTranspose_eq_transpose_of_trivial U).symm]
      exact hd.mul_mul_conjTranspose_same U
    have hBlo : (B - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have heq : B - lam • 1 = U * Matrix.diagonal (fun i ↦ d i - lam) * Uᵀ := by
        have h1' : lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
            U * Matrix.diagonal (fun _ ↦ lam) * Uᵀ := by
          rw [show Matrix.diagonal (fun _ : Fin n ↦ lam) = lam • (1 : Matrix (Fin n) (Fin n) ℝ) by
              ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
        rw [h1']; dsimp [B]; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
      rw [heq]; exact hpsd_diag _ fun i ↦ by dsimp [d]; split_ifs <;> linarith
    have hBhi : (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - B).PosSemidef := by
      have heq : Lam • 1 - B = U * Matrix.diagonal (fun i ↦ Lam - d i) * Uᵀ := by
        have h1' : Lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
            U * Matrix.diagonal (fun _ ↦ Lam) * Uᵀ := by
          rw [show Matrix.diagonal (fun _ : Fin n ↦ Lam) = Lam • (1 : Matrix (Fin n) (Fin n) ℝ) by
              ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
        rw [h1']; dsimp [B]; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
      rw [heq]; exact hpsd_diag _ fun i ↦ by dsimp [d]; split_ifs <;> linarith
    have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hM.spectral_theorem
    have htrB : Matrix.trace (B * M) = pucciPlus lam Lam hM := by
      calc Matrix.trace (B * M)
          = Matrix.trace ((U * Matrix.diagonal d * Uᵀ) *
              (U * Matrix.diagonal hM.eigenvalues * Uᵀ)) := by
            conv_lhs => rw [hspec]
        _ = Matrix.trace (U * (Matrix.diagonal d * (Uᵀ * U) *
              Matrix.diagonal hM.eigenvalues) * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Uᵀ * (U * (Matrix.diagonal d * Matrix.diagonal hM.eigenvalues))) := by
            rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = ∑ i : Fin n, d i * hM.eigenvalues i := by
            rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul,
              Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        _ = pucciPlus lam Lam hM := Finset.sum_congr rfl fun i _ ↦ by
            dsimp [d]; split_ifs with he
            · rw [max_eq_left he, max_eq_right (by linarith)]; ring
            · push Not at he; rw [max_eq_right he.le, max_eq_left (by linarith)]; ring
    have h0 := (pucciMinus_le_trace_le_pucciPlus hM.neg hBlo hBhi).1
    rw [Matrix.mul_neg, Matrix.trace_neg, htrB] at h0; exact h0
  exact le_antisymm hge hle

/-- On a negative semidefinite matrix `M` (`(-M).PosSemidef`),
`pucciPlus lam Lam M = lam * tr M`. -/
theorem pucciPlus_of_neg_posSemidef {lam Lam : ℝ} (_hlam : 0 < lam) (_hll : lam ≤ Lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hnsd : (-M).PosSemidef) :
    pucciPlus lam Lam hM = lam * Matrix.trace M := by
  have heig : ∀ i : Fin n, hM.eigenvalues i ≤ 0 := fun i ↦ by
    let v := hM.eigenvectorBasis i
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hnsd).2 v
    have hmul : M.mulVec v = hM.eigenvalues i • v := by
      simpa [v] using hM.mulVec_eigenvectorBasis i
    have hnorm : dotProduct v v = 1 := by
      have h1 : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hM.eigenvectorBasis i‖ ^ 2 = dotProduct v v := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq]
      rw [← h2, h1, one_pow]
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, hmul, dotProduct_smul, smul_eq_mul,
      hnorm, mul_one] at hv
    linarith
  have htr : Matrix.trace M = ∑ i : Fin n, hM.eigenvalues i := by
    simpa using hM.trace_eq_sum_eigenvalues
  rw [htr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [max_eq_right (heig i), max_eq_left (by linarith [heig i])]; ring

/-- Continuity of `x ↦ pucciMinus lam Lam (hM x)` whenever `x ↦ M x` is continuous. -/
theorem continuous_pucciMinus_comp {X : Type*} [TopologicalSpace X] {lam Lam : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam)
    {M : X → Matrix (Fin n) (Fin n) ℝ} (hM_symm : ∀ x, (M x).IsSymm)
    (hM_cont : Continuous M) :
    Continuous (fun x ↦ pucciMinus lam Lam (ks_isHermitian_of_isSymm (hM_symm x))) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set c_fac := Lam * (n : ℝ) * (n : ℝ) + 1
  have hcfac_pos : 0 < c_fac := by
    have : 0 ≤ Lam := hlam.le.trans hll; positivity
  have hcont_ent : ∀ i j : Fin n, Continuous (fun x ↦ M x i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hM_cont)
  have hall : ∀ᶠ x in 𝓝 x₀, ∀ i j : Fin n, |M x i j - M x₀ i j| < ε / (2 * c_fac) := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have h := ((hcont_ent i j).continuousAt (x := x₀)).tendsto
    have hmem := h.eventually (Metric.ball_mem_nhds (M x₀ i j)
      (by positivity : 0 < ε / (2 * c_fac)))
    exact hmem.mono fun x hx ↦ by simpa [Real.dist_eq] using hx
  filter_upwards [hall] with x hball
  set η := ε / (2 * c_fac)
  have hη_pos : 0 < η := by positivity
  have hent : ∀ i j : Fin n, |M x i j - M x₀ i j| ≤ η := fun i j ↦ (hball i j).le
  have hdiff_bound : ∀ {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian),
      (∀ i j, |P i j - Q i j| ≤ η) →
      pucciMinus lam Lam hQ - pucciMinus lam Lam hP ≤ Lam * (n : ℝ) * (n : ℝ) * η := by
    intro P Q hP hQ hpq
    obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll hP
    have h1 := (pucciMinus_le_trace_le_pucciPlus hQ hlo hhi).1
    have hsub : pucciMinus lam Lam hQ - pucciMinus lam Lam hP ≤
        Matrix.trace (A * (Q - P)) := by
      rw [Matrix.mul_sub, Matrix.trace_sub, htr]
      exact sub_le_sub_right h1 _
    have hpsd_qp : (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨(Matrix.isSymm_one.smul _).sub (by
          have hQs : Q.IsSymm := by
            rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
          have hPs : P.IsSymm := by
            rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hP
          exact hQs.sub hPs) |> ks_isHermitian_of_isSymm, fun v ↦ ?_⟩
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hbd : |dotProduct v ((Q - P).mulVec v)| ≤ (n : ℝ) * η * euclSq v := by
        calc |dotProduct v ((Q - P).mulVec v)|
            = |∑ i : Fin n, ∑ j : Fin n, v i * (Q i j - P i j) * v j| := by
                congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * (Q i j - P i j) * v j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, η * (|v i| * |v j|) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                  rw [abs_mul, abs_mul]
                  have h' : |Q i j - P i j| ≤ η := by rw [abs_sub_comm]; exact hpq i j
                  calc |v i| * |Q i j - P i j| * |v j|
                      = |Q i j - P i j| * (|v i| * |v j|) := by ring
                    _ ≤ η * (|v i| * |v j|) := mul_le_mul_of_nonneg_right h' (by positivity)
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, η * ((v i ^ 2 + v j ^ 2) / 2) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                  nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
          _ = (n : ℝ) * η * euclSq v := by
                have hinner : ∀ i : Fin n, ∑ j : Fin n, (v i ^ 2 + v j ^ 2) / 2 =
                    ((n : ℝ) * v i ^ 2 + ∑ j : Fin n, v j ^ 2) / 2 := fun i ↦ by
                  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_fin, nsmul_eq_mul]
                simp_rw [← Finset.mul_sum, hinner, ← Finset.sum_div,
                  Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                  Finset.card_fin, nsmul_eq_mul]
                have hsq : ∑ i : Fin n, v i ^ 2 = euclSq v := by
                  unfold euclSq dotProduct; exact Finset.sum_congr rfl fun _ _ ↦ sq _
                rw [hsq]; ring
      change ((n : ℝ) * η) * euclSq v - dotProduct v ((Q - P).mulVec v) ≥ 0
      linarith [(abs_le.mp hbd).2]
    have hA_psd : A.PosSemidef := by
      have heq : A = (A - lam • 1) + lam • 1 := (sub_add_cancel _ _).symm
      rw [heq]; exact hlo.add (ks_posSemidef_smul_one hlam.le)
    have htr_le : Matrix.trace (A * (Q - P)) ≤ (n : ℝ) * η * Matrix.trace A := by
      let U : Matrix (Fin n) (Fin n) ℝ :=
        (hA_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      have hspec : A = U * Matrix.diagonal hA_psd.isHermitian.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
          hA_psd.isHermitian.spectral_theorem
      set D := Uᵀ * (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)) * U
      have htr_nn : 0 ≤ Matrix.trace
          (A * (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P))) := by
        have h1' : Matrix.trace (A * (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P))) =
            ∑ i : Fin n, D i i * hA_psd.isHermitian.eigenvalues i := by
          calc Matrix.trace (A * (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)))
              = Matrix.trace ((((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)) * A) :=
                Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)) *
                  (U * Matrix.diagonal hA_psd.isHermitian.eigenvalues * Uᵀ)) := by
                conv_lhs => rw [hspec]
            _ = Matrix.trace (D * Matrix.diagonal hA_psd.isHermitian.eigenvalues) := by
                  rw [show (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)) *
                        (U * Matrix.diagonal hA_psd.isHermitian.eigenvalues * Uᵀ) =
                      ((((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)) * U *
                        Matrix.diagonal hA_psd.isHermitian.eigenvalues) * Uᵀ by
                      simp only [Matrix.mul_assoc],
                    Matrix.trace_mul_comm]; simp only [D, Matrix.mul_assoc]
            _ = ∑ i : Fin n, D i i * hA_psd.isHermitian.eigenvalues i := by
                  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [h1']; refine Finset.sum_nonneg fun i _ ↦ ?_
        have hDii : 0 ≤ D i i := by
          let u : Fin n → ℝ := fun j ↦ U j i
          have hD_eq : D i i = dotProduct u
              ((((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q - P)).mulVec u) := by
            simp only [D, u, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hD_eq]
          simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_qp).2 u
        exact mul_nonneg hDii (hA_psd.eigenvalues_nonneg i)
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Matrix.mul_one] at htr_nn
      linarith
    have htrA := (ks_trace_bound_of_psd hll hlam hlo hhi).2
    have h1' : (n : ℝ) * η * Matrix.trace A ≤ (n : ℝ) * η * (Lam * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left htrA (by positivity)
    linarith
  rw [Real.dist_eq, abs_lt]
  have hbound_eps : Lam * (n : ℝ) * (n : ℝ) * η < ε := by
    dsimp [η]
    calc Lam * (n : ℝ) * (n : ℝ) * (ε / (2 * c_fac))
        ≤ c_fac * (ε / (2 * c_fac)) := by
            have : Lam * (n : ℝ) * (n : ℝ) ≤ c_fac := by dsimp [c_fac]; linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε / 2 := by field_simp [hcfac_pos.ne']
      _ < ε := by linarith
  constructor
  · have := hdiff_bound (ks_isHermitian_of_isSymm (hM_symm x))
      (ks_isHermitian_of_isSymm (hM_symm x₀)) hent
    linarith
  · have := hdiff_bound (ks_isHermitian_of_isSymm (hM_symm x₀))
      (ks_isHermitian_of_isSymm (hM_symm x)) (fun i j ↦ by rw [abs_sub_comm]; exact hent i j)
    linarith

/-- **Viscosity supersolution of `M⁻_{λ,Λ}(D²u) ≤ f` on `Ω`** (Caffarelli–Cabré Ch. 2 & 4):
at every `x ∈ Ω` and every second-order subjet `(p, H) ∈ J^{2,-} u(x)`, `M⁻_{λ,Λ}(H) ≤ f x`. -/
def IsPucciViscSuper (lam Lam : ℝ) (Ω : Set (Fin n → ℝ))
    (u f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm),
    memSubjet2 u x p H → pucciMinus lam Lam (ks_isHermitian_of_isSymm hH) ≤ f x

/-- **Viscosity subsolution of `M⁺_{λ,Λ}(D²u) ≥ f` on `Ω`** (Caffarelli–Cabré Ch. 2 & 4). -/
def IsPucciViscSub (lam Lam : ℝ) (Ω : Set (Fin n → ℝ))
    (u f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm),
    memSuperjet2 u x p H → f x ≤ pucciPlus lam Lam (ks_isHermitian_of_isSymm hH)

/-- **Viscosity solution `u ∈ S(λ, Λ, f)` on `Ω`** (Caffarelli–Cabré Ch. 2 & 4):
continuous on `Ω`, viscosity supersolution of `M⁻(D²u) ≤ f`, and viscosity subsolution of
`M⁺(D²u) ≥ f`. -/
def IsPucciViscSol (lam Lam : ℝ) (Ω : Set (Fin n → ℝ))
    (u f : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn u Ω ∧ IsPucciViscSuper lam Lam Ω u f ∧ IsPucciViscSub lam Lam Ω u f

/-- Negation duality: `u` is a viscosity supersolution of `M⁻(D²u) ≤ f` iff `-u` is a viscosity
subsolution of `M⁺(D²(-u)) ≥ -f`. -/
theorem IsPucciViscSuper.neg_sub {lam Lam : ℝ} (hll : lam ≤ Lam) {Ω : Set (Fin n → ℝ)}
    {u f : (Fin n → ℝ) → ℝ} (hu : IsPucciViscSuper lam Lam Ω u f) :
    IsPucciViscSub lam Lam Ω (-u) (-f) := by
  intro x hx p H hH hjet
  have hsub : memSubjet2 u x (-p) (-H) := by
    refine ⟨hH.neg, fun ε hε ↦ (hjet.2 ε hε).mono fun y hy ↦ ?_⟩
    have hq : quadForm (-H) (y - x) = -quadForm H (y - x) := by
      simp [quadForm, Matrix.neg_mulVec, dotProduct_neg]
    dsimp [Pi.neg_apply] at hy; rw [hq, neg_dotProduct]; linarith
  have h0 := hu x hx (-p) (-H) hH.neg hsub
  have hneg := pucciMinus_neg_eq_neg_pucciPlus hll (ks_isHermitian_of_isSymm hH)
  change pucciMinus lam Lam (ks_isHermitian_of_isSymm hH).neg = _ at hneg
  dsimp [Pi.neg_apply]; linarith

/-- Negation duality: `u` is a viscosity subsolution of `M⁺(D²u) ≥ f` iff `-u` is a viscosity
supersolution of `M⁻(D²(-u)) ≤ -f`. -/
theorem IsPucciViscSub.neg_super {lam Lam : ℝ} (hll : lam ≤ Lam) {Ω : Set (Fin n → ℝ)}
    {u f : (Fin n → ℝ) → ℝ} (hu : IsPucciViscSub lam Lam Ω u f) :
    IsPucciViscSuper lam Lam Ω (-u) (-f) := by
  intro x hx p H hH hjet
  have hsup : memSuperjet2 u x (-p) (-H) := by
    refine ⟨hH.neg, fun ε hε ↦ (hjet.2 ε hε).mono fun y hy ↦ ?_⟩
    have hq : quadForm (-H) (y - x) = -quadForm H (y - x) := by
      simp [quadForm, Matrix.neg_mulVec, dotProduct_neg]
    dsimp [Pi.neg_apply] at hy; rw [hq, neg_dotProduct]; linarith
  have h0 := hu x hx (-p) (-H) hH.neg hsup
  have hneg' : pucciMinus lam Lam (ks_isHermitian_of_isSymm hH) =
      -pucciPlus lam Lam (ks_isHermitian_of_isSymm hH).neg := by
    have := pucciMinus_neg_eq_neg_pucciPlus hll (ks_isHermitian_of_isSymm hH).neg
    simpa only [neg_neg] using this
  dsimp [Pi.neg_apply]; linarith

/-- Adding a `C²` function `φ` shifts a Pucci viscosity subsolution by `pucciMinus(D²φ)`. -/
theorem IsPucciViscSub.add_c2 {lam Lam : ℝ} (hll : lam ≤ Lam) {Ω : Set (Fin n → ℝ)}
    {u f φ : (Fin n → ℝ) → ℝ} {gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Hφ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hu : IsPucciViscSub lam Lam Ω u f)
    (hgrad : ∀ x ∈ Ω, HasFDerivAt φ (dotCLM (gφ x)) x)
    (hH_symm : ∀ x, (Hφ x).IsSymm)
    (hg_diff : ∀ x ∈ Ω, HasFDerivAt gφ (Matrix.toLin' (Hφ x)).toContinuousLinearMap x)
    (hΩ : IsOpen Ω) :
    IsPucciViscSub lam Lam Ω (fun x ↦ u x + φ x)
      (fun x ↦ f x + pucciMinus lam Lam (ks_isHermitian_of_isSymm (hH_symm x))) := by
  intro x hx p H hH hjet
  have hφ_sub : memSubjet2 φ x (gφ x) (Hφ x) := by
    exact (ks_memJet2_of_fderiv_grad_on hΩ hx hgrad (hH_symm x) hg_diff).2
  have hu_sup : memSuperjet2 u x (p - gφ x) (H - Hφ x) := by
    refine ⟨hH.sub (hH_symm x), fun ε hε ↦ ?_⟩
    filter_upwards [hjet.2 (ε / 2) (by positivity), hφ_sub.2 (ε / 2) (by positivity)] with y hy1 hy2
    have hq : quadForm (H - Hφ x) (y - x) = quadForm H (y - x) - quadForm (Hφ x) (y - x) := by
      simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]
    rw [hq, sub_dotProduct]; linarith
  have h0 := hu x hx (p - gφ x) (H - Hφ x) (hH.sub (hH_symm x)) hu_sup
  -- Superadditivity of `pucciMinus` implies `pucciPlus (H - Hφ) + pucciMinus Hφ ≤ pucciPlus H`.
  have hadd : pucciPlus lam Lam (ks_isHermitian_of_isSymm (hH.sub (hH_symm x))) +
      pucciMinus lam Lam (ks_isHermitian_of_isSymm (hH_symm x)) ≤
      pucciPlus lam Lam (ks_isHermitian_of_isSymm hH) := by
    have h1 := pucciMinus_add_ge hll (ks_isHermitian_of_isSymm hH).neg
      (ks_isHermitian_of_isSymm (hH_symm x))
    have hsum : -H + Hφ x = -(H - Hφ x) := by abel
    have hneg1 := pucciMinus_neg_eq_neg_pucciPlus hll (ks_isHermitian_of_isSymm hH)
    have hneg2 := pucciMinus_neg_eq_neg_pucciPlus hll
      (ks_isHermitian_of_isSymm (hH.sub (hH_symm x)))
    have h1' : pucciMinus lam Lam (ks_isHermitian_of_isSymm hH).neg +
        pucciMinus lam Lam (ks_isHermitian_of_isSymm (hH_symm x)) ≤
        pucciMinus lam Lam (ks_isHermitian_of_isSymm (hH.sub (hH_symm x))).neg := by
      convert h1 using 2; exact hsum.symm
    linarith
  linarith

/-- Positive constant shift preserves `IsPucciViscSuper`. -/
theorem IsPucciViscSuper.sub_const {lam Lam : ℝ} {Ω : Set (Fin n → ℝ)}
    {u f : (Fin n → ℝ) → ℝ} (hu : IsPucciViscSuper lam Lam Ω u f) (c : ℝ) :
    IsPucciViscSuper lam Lam Ω (fun x ↦ u x - c) f := fun x hx p H hH hjet ↦
  hu x hx p H hH ⟨hH, fun ε hε ↦ (hjet.2 ε hε).mono fun y hy ↦ by linarith⟩

/-- Affine rescaling `v(y) = a * u(c + s • y)` (`a, s > 0`) preserves `IsPucciViscSuper`. -/
theorem IsPucciViscSuper.comp_affine {lam Lam a s : ℝ} (hll : lam ≤ Lam) (ha : 0 < a) (hs : 0 < s)
    {Ω Ω' : Set (Fin n → ℝ)} {c : Fin n → ℝ} {u f : (Fin n → ℝ) → ℝ}
    (hmap : ∀ y ∈ Ω', c + s • y ∈ Ω)
    (hu : IsPucciViscSuper lam Lam Ω u f) :
    IsPucciViscSuper lam Lam Ω' (fun y ↦ a * u (c + s • y))
      (fun y ↦ a * s ^ 2 * f (c + s • y)) := by
  intro y hy p H hH hjet
  set α := (a * s ^ 2)⁻¹
  have hα_pos : 0 < α := by positivity
  have hu_jet : memSubjet2 u (c + s • y) ((a * s)⁻¹ • p) (α • H) := by
    refine ⟨hH.smul α, fun ε hε ↦ ?_⟩
    have hcont : Continuous (fun z : Fin n → ℝ ↦ s⁻¹ • (z - c)) :=
      (continuous_id.sub continuous_const).const_smul s⁻¹
    have hlim : Tendsto (fun z : Fin n → ℝ ↦ s⁻¹ • (z - c)) (𝓝 (c + s • y)) (𝓝 y) := by
      have h0 : s⁻¹ • (c + s • y - c) = y := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      have ht := (hcont.continuousAt (x := c + s • y)).tendsto
      rwa [h0] at ht
    filter_upwards [hlim.eventually (hjet.2 (a * s ^ 2 * ε) (by positivity))] with z hz
    have hz_eq : c + s • (s⁻¹ • (z - c)) = z := by
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
    have hdiff : s⁻¹ • (z - c) - y = s⁻¹ • (z - (c + s • y)) := by
      funext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp [hs.ne']; ring
    rw [hz_eq, hdiff] at hz
    have hq : quadForm H (s⁻¹ • (z - (c + s • y))) =
        s⁻¹ ^ 2 * quadForm H (z - (c + s • y)) := by
      simp only [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    have heu : euclSq (s⁻¹ • (z - (c + s • y))) =
        s⁻¹ ^ 2 * euclSq (z - (c + s • y)) := by
      simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hqα : quadForm (α • H) (z - (c + s • y)) = α * quadForm H (z - (c + s • y)) := by
      simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hq, heu, dotProduct_smul, smul_eq_mul] at hz
    rw [hqα, smul_dotProduct, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ha.le)
    have h1 : a⁻¹ * (a * u z) = u z := inv_mul_cancel_left₀ ha.ne' _
    have h2 : a⁻¹ * (a * u (c + s • y)) = u (c + s • y) := inv_mul_cancel_left₀ ha.ne' _
    have h3 : a⁻¹ * (s⁻¹ * dotProduct p (z - (c + s • y))) =
        (a * s)⁻¹ * dotProduct p (z - (c + s • y)) := by field_simp [ha.ne', hs.ne']
    have h4 : a⁻¹ * (1 / 2 * (s⁻¹ ^ 2 * quadForm H (z - (c + s • y)))) =
        1 / 2 * (α * quadForm H (z - (c + s • y))) := by dsimp [α]; field_simp [ha.ne', hs.ne']
    have h5 : a⁻¹ * (a * s ^ 2 * ε * (s⁻¹ ^ 2 * euclSq (z - (c + s • y)))) =
        ε * euclSq (z - (c + s • y)) := by field_simp [ha.ne', hs.ne']
    linarith
  have h0 := hu (c + s • y) (hmap y hy) ((a * s)⁻¹ • p) (α • H) (hH.smul α) hu_jet
  have hhom : pucciMinus lam Lam (ks_isHermitian_of_isSymm (hH.smul α)) =
      α * pucciMinus lam Lam (ks_isHermitian_of_isSymm hH) := by
    obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll (ks_isHermitian_of_isSymm hH)
    have hle1 : α * pucciMinus lam Lam (ks_isHermitian_of_isSymm hH) ≤
        pucciMinus lam Lam (ks_isHermitian_of_isSymm (hH.smul α)) := by
      obtain ⟨B, hBlo, hBhi, hBtr⟩ := exists_matrix_eq_pucciMinus hll
        (ks_isHermitian_of_isSymm (hH.smul α))
      rw [← hBtr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (pucciMinus_le_trace_le_pucciPlus (ks_isHermitian_of_isSymm hH) hBlo hBhi).1 hα_pos.le
    have hge1 : pucciMinus lam Lam (ks_isHermitian_of_isSymm (hH.smul α)) ≤
        α * pucciMinus lam Lam (ks_isHermitian_of_isSymm hH) := by
      have h1 := (pucciMinus_le_trace_le_pucciPlus
        (ks_isHermitian_of_isSymm (hH.smul α)) hlo hhi).1
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr] at h1; exact h1
    exact le_antisymm hge1 hle1
  rw [hhom] at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ a * s ^ 2)
  have hcancel : a * s ^ 2 * α = 1 := by dsimp [α]; field_simp [ha.ne', hs.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul; exact hmul

/-- Every `C²` supersolution of `tr(A(x) D²u(x)) ≤ f(x)` is automatically a Pucci viscosity
supersolution `IsPucciViscSuper lam Lam Ω u f`. -/
theorem isPucciViscSuper_of_c2 {lam Lam : ℝ} (hlam : 0 < lam) {Ω : Set (Fin n → ℝ)}
    {u f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsOpen Ω)
    (hgrad : ∀ x ∈ Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    (hg_diff : ∀ x ∈ Ω, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ Ω, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ Ω, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hpde : ∀ x ∈ Ω, Matrix.trace (A x * H x) ≤ f x) :
    IsPucciViscSuper lam Lam Ω u f := by
  intro x hx p X hX hjet
  have hu_jet : memSuperjet2 u x (g x) (H x) := by
    exact (ks_memJet2_of_fderiv_grad_on hΩ hx hgrad (hH_symm x hx) hg_diff).1
  have hpg : p = g x := by
    have hdif : ∀ ε > 0, ∀ᶠ y in 𝓝 x,
        dotProduct (p - g x) (y - x) ≤ (1 / 2 : ℝ) * quadForm (H x - X) (y - x) +
          2 * ε * euclSq (y - x) := fun ε hε ↦ by
      filter_upwards [hjet.2 ε hε, hu_jet.2 ε hε] with y hy1 hy2
      have hq : quadForm (H x - X) (y - x) = quadForm (H x) (y - x) - quadForm X (y - x) := by
        simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]
      rw [hq, sub_dotProduct]; linarith
    by_contra hne
    have hdir_ne : p - g x ≠ 0 := sub_ne_zero.mpr hne
    set w := p - g x
    have hsq_pos : 0 < euclSq w := lt_of_le_of_ne (euclSq_nonneg w) fun hz ↦
      hdir_ne ((euclSq_eq_zero_iff w).mp hz.symm)
    have hlim : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ ↦ x + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
    have hq_t : ∀ r : ℝ, quadForm (H x - X) (r • w) = r ^ 2 * quadForm (H x - X) w := fun r ↦ by
      simp [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have heu_t : ∀ r : ℝ, euclSq (r • w) = r ^ 2 * euclSq w := fun r ↦ by
      simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    set C := max (1 / 2 * quadForm (H x - X) w + 2 * euclSq w) 1
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < euclSq w / (2 * C) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    obtain ⟨s, hs_bd, hs_lt, hs_pos⟩ :=
      ((hlim.eventually (hdif 1 zero_lt_one)).and (hsmall.and self_mem_nhdsWithin)).exists
    rw [show x + s • w - x = s • w by abel, dotProduct_smul, smul_eq_mul, hq_t s, heu_t s] at hs_bd
    have h1 : s * euclSq w ≤ s ^ 2 * C := by
      have hww : dotProduct w w = euclSq w := rfl
      rw [hww] at hs_bd
      have : 1 / 2 * (s ^ 2 * quadForm (H x - X) w) + 2 * 1 * (s ^ 2 * euclSq w) =
          s ^ 2 * (1 / 2 * quadForm (H x - X) w + 2 * euclSq w) := by ring
      nlinarith [le_max_left (1 / 2 * quadForm (H x - X) w + 2 * euclSq w) 1, sq_nonneg s]
    have h2 : euclSq w ≤ s * C := by nlinarith [hs_pos]
    have h3 : s * C < euclSq w / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hs_lt; linarith
    linarith
  subst hpg
  have hpsd : (H x - X).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨ks_isHermitian_of_isSymm ((hH_symm x hx).sub hX), fun w ↦ ?_⟩
    rw [star_trivial]
    suffices h : ∀ ε > 0, 0 ≤ quadForm (H x - X) w + 4 * ε * euclSq w by
      by_contra hlt; push Not at hlt
      have hpos : 0 < euclSq w + 1 := by linarith [euclSq_nonneg w]
      have h1 := h (-quadForm (H x - X) w / (8 * (euclSq w + 1)))
        (div_pos (neg_pos.mpr hlt) (by positivity))
      have h2 : 4 * (-quadForm (H x - X) w / (8 * (euclSq w + 1))) * euclSq w <
          -quadForm (H x - X) w := by
        rw [show 4 * (-quadForm (H x - X) w / (8 * (euclSq w + 1))) * euclSq w =
          (-quadForm (H x - X) w) * (4 * euclSq w / (8 * (euclSq w + 1))) by ring]
        exact mul_lt_of_lt_one_right (neg_pos.mpr hlt)
          ((div_lt_one (by positivity)).mpr (by linarith [euclSq_nonneg w]))
      linarith
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ ↦ x + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht1, ht2⟩, ht_pos⟩ :=
      (((hlim.eventually (hjet.2 ε hε)).and (hlim.eventually (hu_jet.2 ε hε))).and
        self_mem_nhdsWithin).exists
    rw [show x + t • w - x = t • w by abel] at ht1 ht2
    have hq_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ, quadForm M (t • w) = t ^ 2 * quadForm M w :=
      fun M ↦ by simp [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have heu_t : euclSq (t • w) = t ^ 2 * euclSq w := by
      simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hq_sub : quadForm (H x - X) w = quadForm (H x) w - quadForm X w := by
      simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]
    rw [hq_eq, heu_t] at ht1 ht2
    have : 0 ≤ t ^ 2 * (quadForm (H x - X) w + 4 * ε * euclSq w) := by rw [hq_sub]; linarith
    exact nonneg_of_mul_nonneg_right this (sq_pos_of_pos ht_pos)
  have htr_le : Matrix.trace (A x * X) ≤ Matrix.trace (A x * H x) := by
    have hA_psd : (A x).PosSemidef := by
      have heq : A x = (A x - lam • 1) + lam • 1 := (sub_add_cancel _ _).symm
      rw [heq]; exact (hA_lo x hx).add (ks_posSemidef_smul_one hlam.le)
    let U : Matrix (Fin n) (Fin n) ℝ :=
      (hA_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hspec : A x = U * Matrix.diagonal hA_psd.isHermitian.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
        hA_psd.isHermitian.spectral_theorem
    set D := Uᵀ * (H x - X) * U
    have htr_nn : 0 ≤ Matrix.trace (A x * (H x - X)) := by
      have h1' : Matrix.trace (A x * (H x - X)) =
          ∑ i : Fin n, D i i * hA_psd.isHermitian.eigenvalues i := by
        calc Matrix.trace (A x * (H x - X))
            = Matrix.trace ((H x - X) * A x) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((H x - X) *
                (U * Matrix.diagonal hA_psd.isHermitian.eigenvalues * Uᵀ)) := by
              conv_lhs => rw [hspec]
          _ = Matrix.trace (D * Matrix.diagonal hA_psd.isHermitian.eigenvalues) := by
                rw [show (H x - X) * (U * Matrix.diagonal hA_psd.isHermitian.eigenvalues * Uᵀ) =
                    ((H x - X) * U * Matrix.diagonal hA_psd.isHermitian.eigenvalues) * Uᵀ by
                    simp only [Matrix.mul_assoc],
                  Matrix.trace_mul_comm]; simp only [D, Matrix.mul_assoc]
          _ = ∑ i : Fin n, D i i * hA_psd.isHermitian.eigenvalues i := by
                simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [h1']; refine Finset.sum_nonneg fun i _ ↦ ?_
      have hDii : 0 ≤ D i i := by
        let u : Fin n → ℝ := fun j ↦ U j i
        have hD_eq : D i i = dotProduct u ((H x - X).mulVec u) := by
          simp only [D, u, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hD_eq]; simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u
      exact mul_nonneg hDii (hA_psd.eigenvalues_nonneg i)
    rw [Matrix.mul_sub, Matrix.trace_sub] at htr_nn; linarith
  exact (pucciMinus_le_trace_le_pucciPlus (ks_isHermitian_of_isSymm hX) (hA_lo x hx)
    (hA_hi x hx)).1.trans (htr_le.trans (hpde x hx))

/-- `LipschitzOnWith` maps Lebesgue null sets to Lebesgue null sets (via Hausdorff measure). -/
private theorem volume_image_zero_of_lipschitzOn {K : ℝ≥0} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} (hg : LipschitzOnWith K g s) (hs : volume s = 0) :
    volume (g '' s) = 0 := by
  have h := LipschitzOnWith.hausdorffMeasure_image_le hg (d := (n : ℝ)) (Nat.cast_nonneg n)
  have hv : (MeasureTheory.Measure.hausdorffMeasure (n : ℝ) : Measure (Fin n → ℝ)) = volume := by
    simpa [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin n))
  rw [hv] at h
  have hle : volume (g '' s) ≤ 0 := by simpa [hs] using h
  exact le_antisymm hle zero_le

/-- **Sup-convolution** on a compact set `K`:
`ksSupConv K w ε x = sup_{y ∈ K} (w y - ‖x - y‖² / (2 ε))`. -/
noncomputable def ksSupConv (K : Set (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ)
    (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun y ↦ w y - euclSq (x - y) / (2 * ε)) '' K)

private theorem ksSupConv_exists_max {K : Set (Fin n → ℝ)} {w : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hw : ContinuousOn w K) (x : Fin n → ℝ) :
    ∃ y ∈ K, ksSupConv K w ε x = w y - euclSq (x - y) / (2 * ε) := by
  have hcont : ContinuousOn (fun y ↦ w y - euclSq (x - y) / (2 * ε)) K :=
    hw.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩; exact hmax hz
  · exact le_csSup (hK.image_of_continuousOn hcont).bddAbove ⟨y, hy, rfl⟩

private theorem ksSupConv_ge {K : Set (Fin n → ℝ)} {w : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hw : ContinuousOn w K) {x : Fin n → ℝ} (hx : x ∈ K) :
    w x ≤ ksSupConv K w ε x := by
  have hcont : ContinuousOn (fun y ↦ w y - euclSq (x - y) / (2 * ε)) K :=
    hw.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn
  have h := le_csSup (hK.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩
  simpa [ksSupConv, euclSq] using h

private theorem ksSupConv_semiconvex_and_cont {K : Set (Fin n → ℝ)} {w : (Fin n → ℝ) → ℝ}
    {ε R : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hε : 0 < ε) (hR : 0 ≤ R)
    (hK_bdd : ∀ y ∈ K, euclNorm y ≤ R) (hw : ContinuousOn w K) :
    ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ ksSupConv K w ε x + (1 / ε) / 2 * euclSq x) ∧
      Continuous (ksSupConv K w ε) := by
  let g : (Fin n → ℝ) → ℝ := fun x ↦ ksSupConv K w ε x + (1 / ε) / 2 * euclSq x
  have hg_eq : ∀ x, g x = sSup ((fun y ↦ w y - euclSq y / (2 * ε) + dotProduct x y / ε) '' K) := by
    intro x
    have hshift : ∀ y : Fin n → ℝ,
        w y - euclSq (x - y) / (2 * ε) + (1 / ε) / 2 * euclSq x =
          w y - euclSq y / (2 * ε) + dotProduct x y / ε := fun y ↦ by
      have hexp : euclSq (x - y) = euclSq x - 2 * dotProduct x y + euclSq y := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp]; field_simp [hε.ne']; ring
    obtain ⟨y₀, hy₀, hmax⟩ := ksSupConv_exists_max hK hne hw x
    have hcont2 : ContinuousOn (fun y ↦ w y - euclSq y / (2 * ε) + dotProduct x y / ε) K :=
      (hw.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn).add
        (by unfold dotProduct; fun_prop : Continuous _).continuousOn
    refine le_antisymm ?_ ?_
    · change ksSupConv K w ε x + (1 / ε) / 2 * euclSq x ≤ _
      rw [hmax, hshift y₀]
      exact le_csSup (hK.image_of_continuousOn hcont2).bddAbove ⟨y₀, hy₀, rfl⟩
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only; rw [← hshift y]
      have hcont1 : ContinuousOn (fun z ↦ w z - euclSq (x - z) / (2 * ε)) K :=
        hw.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn
      have hle := le_csSup (hK.image_of_continuousOn hcont1).bddAbove ⟨y, hy, rfl⟩
      change w y - euclSq (x - y) / (2 * ε) + (1 / ε) / 2 * euclSq x ≤
        ksSupConv K w ε x + (1 / ε) / 2 * euclSq x
      exact add_le_add_left hle _
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rw [hg_eq (a • x₁ + b • x₂)]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩; dsimp only
    have hcont_i : ∀ z, ContinuousOn (fun y ↦ w y - euclSq y / (2 * ε) + dotProduct z y / ε) K :=
      fun z ↦ (hw.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn).add
        (by unfold dotProduct; fun_prop : Continuous _).continuousOn
    have h1 : w y - euclSq y / (2 * ε) + dotProduct x₁ y / ε ≤ g x₁ := by
      rw [hg_eq x₁]; exact le_csSup (hK.image_of_continuousOn (hcont_i x₁)).bddAbove ⟨y, hy, rfl⟩
    have h2 : w y - euclSq y / (2 * ε) + dotProduct x₂ y / ε ≤ g x₂ := by
      rw [hg_eq x₂]; exact le_csSup (hK.image_of_continuousOn (hcont_i x₂)).bddAbove ⟨y, hy, rfl⟩
    have hlin : dotProduct (a • x₁ + b • x₂) y = a * dotProduct x₁ y + b * dotProduct x₂ y := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    simp only [smul_eq_mul]
    have heq : w y - euclSq y / (2 * ε) + (a * dotProduct x₁ y + b * dotProduct x₂ y) / ε =
        a * (w y - euclSq y / (2 * ε) + dotProduct x₁ y / ε) +
        b * (w y - euclSq y / (2 * ε) + dotProduct x₂ y / ε) := by
      have h1' : a * (w y - euclSq y / (2 * ε)) + b * (w y - euclSq y / (2 * ε)) =
          w y - euclSq y / (2 * ε) := by rw [← add_mul, hab, one_mul]
      have h2' : (a * dotProduct x₁ y + b * dotProduct x₂ y) / ε =
          a * (dotProduct x₁ y / ε) + b * (dotProduct x₂ y / ε) := by ring
      linarith
    rw [heq]; linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hg_cont : Continuous g := by
    have hside : ∀ x₁ x₂ : Fin n → ℝ, g x₁ - g x₂ ≤ (R / ε) * euclNorm (x₁ - x₂) := fun x₁ x₂ ↦ by
      obtain ⟨y₁, hy₁, hmax₁⟩ := ksSupConv_exists_max hK hne hw x₁
      have h1 : g x₁ = w y₁ - euclSq y₁ / (2 * ε) + dotProduct x₁ y₁ / ε := by
        have hexp : euclSq (x₁ - y₁) = euclSq x₁ - 2 * dotProduct x₁ y₁ + euclSq y₁ := by
          simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        change ksSupConv K w ε x₁ + (1 / ε) / 2 * euclSq x₁ = _
        rw [hmax₁, hexp]; field_simp [hε.ne']; ring
      have hcont2 : ContinuousOn (fun y ↦ w y - euclSq y / (2 * ε) + dotProduct x₂ y / ε) K :=
        (hw.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn).add
          (by unfold dotProduct; fun_prop : Continuous _).continuousOn
      have h2 : w y₁ - euclSq y₁ / (2 * ε) + dotProduct x₂ y₁ / ε ≤ g x₂ := by
        rw [hg_eq x₂]; exact le_csSup (hK.image_of_continuousOn hcont2).bddAbove ⟨y₁, hy₁, rfl⟩
      have hd : dotProduct x₁ y₁ - dotProduct x₂ y₁ = dotProduct (x₁ - x₂) y₁ :=
        (sub_dotProduct x₁ x₂ y₁).symm
      have hcs : dotProduct (x₁ - x₂) y₁ ≤ R * euclNorm (x₁ - x₂) := by
        have := (le_abs_self _).trans (abs_dotProduct_le_euclNorm (x₁ - x₂) y₁)
        nlinarith [hK_bdd y₁ hy₁, euclNorm_nonneg (x₁ - x₂)]
      have hstep : g x₁ - g x₂ ≤ (dotProduct x₁ y₁ - dotProduct x₂ y₁) / ε := by
        rw [h1]; have := h2; field_simp [hε.ne'] at this ⊢; linarith
      calc g x₁ - g x₂ ≤ dotProduct (x₁ - x₂) y₁ / ε := by rwa [hd] at hstep
        _ ≤ R * euclNorm (x₁ - x₂) / ε := div_le_div_of_nonneg_right hcs hε.le
        _ = (R / ε) * euclNorm (x₁ - x₂) := by ring
    refine Metric.continuous_iff.mpr fun x₀ η hη ↦ ?_
    set L := (R / ε) * Real.sqrt (n : ℝ) + 1
    refine ⟨η / L, by positivity, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hx
    have hbd : ∀ a b, g a - g b ≤ (R / ε) * Real.sqrt (n : ℝ) * ‖a - b‖ := fun a b ↦
      (hside a b).trans (by
        have := mul_le_mul_of_nonneg_left (ks_euclNorm_le_sqrt_mul_norm (a - b))
          (div_nonneg hR hε.le)
        linarith)
    have hlt : L * ‖x - x₀‖ < η := by
      have := (lt_div_iff₀ (by positivity : 0 < L)).mp hx; linarith
    have hn_eq : ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev x₀ x
    constructor
    · have := hbd x₀ x; rw [hn_eq] at this; nlinarith [norm_nonneg (x - x₀)]
    · have := hbd x x₀; nlinarith [norm_nonneg (x - x₀)]
  have hw_cont : Continuous (ksSupConv K w ε) := by
    have heq : ksSupConv K w ε = fun x ↦ g x - (1 / ε) / 2 * euclSq x := by
      funext x; dsimp [g]; ring
    rw [heq]; exact hg_cont.sub (continuous_const.mul (by unfold euclSq dotProduct; fun_prop))
  exact ⟨hg_conv, hw_cont⟩

set_option maxHeartbeats 600000 in
-- Elaborating the full viscosity proof term needs extra heartbeats.
/-- **Semiconvex Viscosity ABP Estimate (Caffarelli–Cabré Lemma 3.5):**
if `v : (Fin n → ℝ) → ℝ` is continuous, `C`-semiconvex (`C > 0`), satisfies
`IsPucciViscSub lam Lam (euclBall 0 R') v h`, `v ≤ s` on `frontier (euclBall 0 R')`, and
`s < v x₀` (`x₀ ∈ euclBall 0 R'`), then:
`ofReal (n^n * ((v x₀ - s) / (2 R'))^n * ω_n * lam^n) ≤ ∫⁻_{B_{R'}} g_ub`. -/
private theorem abp_pucci_semiconvex_ennreal (hn : 0 < n) {lam Lam C R' s : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hC : 0 < C) (hR' : 0 < R')
    {v h : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ} {g_ub : (Fin n → ℝ) → ℝ≥0∞}
    (hv_conv : ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ v x + (C / 2) * euclSq x))
    (hv_cont : Continuous v)
    (hsub : IsPucciViscSub lam Lam (euclBall 0 R') v h)
    (hbdy : ∀ y ∈ frontier (euclBall 0 R'), v y ≤ s)
    (hx₀ : x₀ ∈ euclBall 0 R') (hvs : s < v x₀)
    (hub : ∀ x ∈ euclBall 0 R', s ≤ v x → ENNReal.ofReal (max (-h x) 0 ^ n) ≤ g_ub x) :
    ENNReal.ofReal ((n : ℝ) ^ n * ((v x₀ - s) / (2 * R')) ^ n * unitBallVol n * lam ^ n) ≤
      ∫⁻ x in euclBall 0 R', g_ub x := by
  classical
  set Ω : Set (Fin n → ℝ) := euclBall 0 R'
  have hΩ_open : IsOpen Ω := isOpen_euclBall 0 R'
  have hcl_sub : closure Ω ⊆ { x : Fin n → ℝ | euclNorm x ≤ R' } :=
    closure_minimal (fun x hx ↦ (by simpa [Ω, euclBall] using hx : euclNorm x < R').le)
      (isClosed_le continuous_euclNorm continuous_const)
  have hK : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R').of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclNorm x).trans (hcl_sub hx)
  -- Helper: semiconvexity lower bound from any subgradient `q` of `φ(x) = v x + (C/2) * euclSq x`.
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ v x + (C / 2) * euclSq x
  have hφ_cont : Continuous φ :=
    hv_cont.add (continuous_const.mul (by unfold euclSq dotProduct; fun_prop))
  have hlower_sub : ∀ x : Fin n → ℝ, ∃ p : Fin n → ℝ, ∀ y : Fin n → ℝ,
      v x + dotProduct p (y - x) - (C / 2) * euclSq (y - x) ≤ v y := fun x ↦ by
    obtain ⟨q, hq⟩ := subdiff_nonempty_of_continuous_convex hv_conv hφ_cont x
    refine ⟨q - C • x, fun y ↦ ?_⟩
    have h1 : φ x + dotProduct q (y - x) ≤ φ y := hq y
    have hexp : euclSq y - euclSq x = 2 * dotProduct x (y - x) + euclSq (y - x) := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [φ] at h1
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hC2 : C / 2 * euclSq y - C / 2 * euclSq x =
        C * dotProduct x (y - x) + C / 2 * euclSq (y - x) := by
      have := congrArg (fun t ↦ C / 2 * t) hexp; linarith
    linarith
  -- Differentiability and unique gradient on `upperContactSet Ω v`.
  have hdiff_on_Γ : ∀ x ∈ upperContactSet Ω v, ∀ p : Fin n → ℝ,
      (∀ y ∈ Ω, v y ≤ v x + dotProduct p (y - x)) →
      HasFDerivAt v (dotCLM p) x ∧
      ∀ y : Fin n → ℝ, v x + dotProduct p (y - x) - (C / 2) * euclSq (y - x) ≤ v y := by
    intro x hx p hsup
    obtain ⟨p₀, hp₀⟩ := hlower_sub x
    have hpeq : p₀ = p := by
      by_contra hne
      set w := p₀ - p
      have hsq_pos : 0 < euclSq w := lt_of_le_of_ne (euclSq_nonneg w) fun hz ↦
        hne (sub_eq_zero.mp ((euclSq_eq_zero_iff w).mp hz.symm))
      have hlim : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ ↦ x + t • w) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / C :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
      obtain ⟨t, ht_Ω, ht_lt, ht_pos⟩ :=
        ((hlim.eventually (hΩ_open.mem_nhds hx.1)).and (hsmall.and self_mem_nhdsWithin)).exists
      have hlo := hp₀ (x + t • w)
      have hhi := hsup (x + t • w) ht_Ω
      rw [show x + t • w - x = t • w by abel, dotProduct_smul, smul_eq_mul] at hlo hhi
      have heu : euclSq (t • w) = t ^ 2 * euclSq w := by
        simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heu] at hlo
      have h1 : t * euclSq w ≤ (C / 2) * t ^ 2 * euclSq w := by
        have : dotProduct p₀ w - dotProduct p w = euclSq w := by
          change dotProduct p₀ w - dotProduct p w = dotProduct w w
          rw [← sub_dotProduct]
        nlinarith
      have h2 : t * C < 1 := (lt_div_iff₀ hC).mp ht_lt
      have h3 : (C / 2) * t ^ 2 * euclSq w = ((C * t) / 2) * (t * euclSq w) := by ring
      have h4 : (C * t) / 2 < 1 := by linarith
      have h5 : ((C * t) / 2) * (t * euclSq w) < 1 * (t * euclSq w) :=
        mul_lt_mul_of_pos_right h4 (mul_pos ht_pos hsq_pos)
      linarith
    subst hpeq
    refine ⟨hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_),
      hp₀⟩
    have hlim : Tendsto (fun h : Fin n → ℝ ↦ x + h) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun h : Fin n → ℝ ↦ x + h) := continuous_const.add continuous_id
      simpa using (hc.continuousAt (x := (0 : Fin n → ℝ))).tendsto
    have hsmall : ∀ᶠ h : Fin n → ℝ in 𝓝 0, ‖h‖ < 2 * ε / ((C * (n : ℝ)) + 1) := by
      have : Metric.ball (0 : Fin n → ℝ) (2 * ε / (C * (n : ℝ) + 1)) ∈ 𝓝 0 :=
        Metric.ball_mem_nhds 0 (by positivity)
      exact Filter.eventually_of_mem this fun h hh ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hh
    filter_upwards [hlim.eventually (hΩ_open.mem_nhds hx.1), hsmall] with h hh_Ω hh_lt
    have hlo := hp₀ (x + h)
    have hhi := hsup (x + h) hh_Ω
    rw [add_sub_cancel_left] at hlo hhi
    have heq_f : dotCLM p₀ h = dotProduct p₀ h := dotCLM_apply p₀ h
    have habs : |v (x + h) - v x - dotCLM p₀ h| ≤ (C / 2) * euclSq h := by
      rw [heq_f, abs_le]; constructor <;> linarith
    have hsq : euclSq h ≤ (n : ℝ) * ‖h‖ ^ 2 := by
      simpa [Fintype.card_fin] using euclSq_le_card_mul_norm_sq h
    have hlt' : (C * (n : ℝ) + 1) * ‖h‖ < 2 * ε := by
      linarith [(lt_div_iff₀ (by positivity : 0 < C * (n : ℝ) + 1)).mp hh_lt]
    have hcn : C * (n : ℝ) * ‖h‖ ≤ 2 * ε := by linarith [norm_nonneg h]
    rw [Real.norm_eq_abs]
    calc |v (x + h) - v x - dotCLM p₀ h|
        ≤ (C / 2) * euclSq h := habs
      _ ≤ (C / 2) * ((n : ℝ) * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (C * (n : ℝ) * ‖h‖ / 2) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ fderiv ℝ v x (Pi.single i 1)
  have hg_eq : ∀ x ∈ upperContactSet Ω v, ∀ p : Fin n → ℝ,
      (∀ y ∈ Ω, v y ≤ v x + dotProduct p (y - x)) → g x = p := by
    intro x hx p hsup
    have hfd := (hdiff_on_Γ x hx p hsup).1
    funext i
    have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hfd.fderiv
    dsimp [g]; rw [this, dotCLM_apply]; simp [dotProduct, Pi.single_apply]
  -- Define closed exhaustion `Γ_m` of `Γ := upperContactSet Ω v ∩ {x | s ≤ v x}`.
  set Γ : Set (Fin n → ℝ) := upperContactSet Ω v ∩ { x | s ≤ v x }
  let Γ_m : ℕ → Set (Fin n → ℝ) := fun m ↦
    { x : Fin n → ℝ | euclNorm x ≤ R' - 1 / ((m : ℝ) + 1) ∧ s ≤ v x ∧
      ∃ p : Fin n → ℝ, euclNorm p ≤ (m : ℝ) ∧ ∀ y ∈ Ω, v y ≤ v x + dotProduct p (y - x) }
  have hΓ_eq : Γ = ⋃ m : ℕ, Γ_m m := by
    ext x; constructor
    · rintro ⟨⟨hxΩ, p, hsup⟩, hsx⟩
      have hlt : euclNorm x < R' := by simpa [Ω, euclBall] using hxΩ
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt (1 / (R' - euclNorm x))
      obtain ⟨m₂, hm₂⟩ := exists_nat_ge (euclNorm p)
      set m := max m₁ m₂
      refine Set.mem_iUnion.mpr ⟨m, ?_, hsx, p, ?_, hsup⟩
      · have hgap : 0 < R' - euclNorm x := sub_pos.mpr hlt
        have h1 : 1 / ((m : ℝ) + 1) ≤ R' - euclNorm x := by
          have hm_gt : 1 / (R' - euclNorm x) < (m : ℝ) + 1 := by
            have : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₁ m₂
            linarith
          have hm_p : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          rw [div_le_iff₀ hm_p]
          linarith [(div_lt_iff₀ hgap).mp hm_gt]
        linarith
      · exact hm₂.trans (by exact_mod_cast le_max_right m₁ m₂)
    · intro hx; obtain ⟨m, hnorm, hsx, p, _, hsup⟩ := Set.mem_iUnion.mp hx
      have hxΩ : x ∈ Ω := by
        change euclNorm (x - 0) < R'; rw [sub_zero]
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      exact ⟨⟨hxΩ, p, hsup⟩, hsx⟩
  have hΓm_closed : ∀ m : ℕ, IsClosed (Γ_m m) := fun m ↦ by
    rw [← isSeqClosed_iff_isClosed]
    intro xs x hmem hlim
    have h1 : euclNorm x ≤ R' - 1 / ((m : ℝ) + 1) :=
      le_of_tendsto (continuous_euclNorm.continuousAt.tendsto.comp hlim)
        (Filter.Eventually.of_forall fun k ↦ (hmem k).1)
    have h2 : s ≤ v x :=
      ge_of_tendsto ((hv_cont.continuousAt (x := x)).tendsto.comp hlim)
        (Filter.Eventually.of_forall fun k ↦ (hmem k).2.1)
    choose ps hps_bd hps_sup using fun k ↦ (hmem k).2.2
    have hK_p : IsCompact { p : Fin n → ℝ | euclNorm p ≤ (m : ℝ) } :=
      (isCompact_closedBall (0 : Fin n → ℝ) (m : ℝ)).of_isClosed_subset
        (isClosed_le continuous_euclNorm continuous_const) fun p hp ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_euclNorm p).trans hp
    obtain ⟨p, hp_mem, φs, hφ_mono, hp_lim⟩ := hK_p.tendsto_subseq hps_bd
    refine ⟨h1, h2, p, hp_mem, fun y hy ↦ ?_⟩
    have h_l : Tendsto (fun k ↦ v (xs (φs k)) + dotProduct (ps (φs k)) (y - xs (φs k)))
        atTop (𝓝 (v x + dotProduct p (y - x))) :=
      ((hv_cont.continuousAt.tendsto.comp (hlim.comp hφ_mono.tendsto_atTop))).add
        (by
          have hd : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct q.1 (y - q.2)) := by
            unfold dotProduct; fun_prop
          exact hd.continuousAt.tendsto.comp (hp_lim.prodMk_nhds (hlim.comp hφ_mono.tendsto_atTop)))
    exact ge_of_tendsto h_l (Filter.Eventually.of_forall fun k ↦ hps_sup (φs k) y hy)
  have hΓ_meas : MeasurableSet Γ := by
    rw [hΓ_eq]; exact MeasurableSet.iUnion fun m ↦ (hΓm_closed m).measurableSet
  -- `g` is Lipschitz on every `Γ_m`!
  have hg_lip_m : ∀ m : ℕ, ∃ K_m : ℝ≥0, LipschitzOnWith K_m g (Γ_m m) := fun m ↦ by
    set r_m := 1 / ((m : ℝ) + 1)
    set t_m := min (1 / C) (r_m / (2 * (m : ℝ) + 1))
    have hrm_pos : 0 < r_m := by positivity
    have htm_pos : 0 < t_m := lt_min (by positivity) (by positivity)
    set K_r := Real.sqrt (C / t_m) * Real.sqrt (n : ℝ)
    refine ⟨⟨K_r, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    obtain ⟨p_x, hpx_bd, hpx_sup⟩ := hx.2.2
    obtain ⟨p_y, hpy_bd, hpy_sup⟩ := hy.2.2
    have hx_Γ : x ∈ upperContactSet Ω v := (hΓ_eq ▸ Set.mem_iUnion.mpr ⟨m, hx⟩).1
    have hy_Γ : y ∈ upperContactSet Ω v := (hΓ_eq ▸ Set.mem_iUnion.mpr ⟨m, hy⟩).1
    have hgx : g x = p_x := hg_eq x hx_Γ p_x hpx_sup
    have hgy : g y = p_y := hg_eq y hy_Γ p_y hpy_sup
    have hlow_x := (hdiff_on_Γ x hx_Γ p_x hpx_sup).2 y
    set d_p := p_x - p_y
    set w_step := -(t_m • d_p)
    have hdp_bd : euclNorm d_p ≤ 2 * (m : ℝ) := by
      have h1 := ks_euclNorm_add_le p_x (-p_y)
      rw [show p_x + -p_y = d_p by dsimp [d_p]; abel, ks_euclNorm_neg] at h1
      have hpx' : euclNorm p_x ≤ (m : ℝ) := hpx_bd
      have hpy' : euclNorm p_y ≤ (m : ℝ) := hpy_bd
      linarith
    have hyw_Ω : y + w_step ∈ Ω := by
      change euclNorm (y + w_step - 0) < R'; rw [sub_zero]
      have h1 := ks_euclNorm_add_le y w_step
      have h2 : euclNorm w_step = t_m * euclNorm d_p := by
        rw [ks_euclNorm_neg, ks_euclNorm_smul, abs_of_pos htm_pos]
      have h3 : t_m ≤ r_m / (2 * (m : ℝ) + 1) := min_le_right _ _
      have h4 : t_m * euclNorm d_p < r_m := by
        have hle := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ) + 1)).mp h3
        have h1' : t_m * euclNorm d_p ≤ t_m * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hdp_bd htm_pos.le
        linarith
      linarith [hy.1]
    have hlow_y := (hdiff_on_Γ y hy_Γ p_y hpy_sup).2 (y + w_step)
    rw [add_sub_cancel_left] at hlow_y
    have hsup_x := hpx_sup (y + w_step) hyw_Ω
    have hlin : dotProduct p_x (y + w_step - x) =
        dotProduct p_x (y - x) + dotProduct p_x w_step := by
      rw [show y + w_step - x = (y - x) + w_step by abel, dotProduct_add]
    rw [hlin] at hsup_x
    have hdot_w : dotProduct (p_x - p_y) w_step = -t_m * euclSq d_p := by
      dsimp [w_step, d_p]
      rw [dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_mul]; rfl
    have heu_w : euclSq w_step = t_m ^ 2 * euclSq d_p := by
      dsimp [w_step]
      simp only [euclSq, dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomb : 0 ≤ (C / 2) * euclSq (y - x) + (-t_m + (C / 2) * t_m ^ 2) * euclSq d_p := by
      have hdp_sub : dotProduct p_x w_step - dotProduct p_y w_step = dotProduct d_p w_step :=
        (sub_dotProduct p_x p_y w_step).symm
      rw [hdot_w] at hdp_sub
      rw [heu_w] at hlow_y
      linarith [hlow_x, hlow_y, hsup_x, hdp_sub]
    have htm_le : t_m * C ≤ 1 := (le_div_iff₀ hC).mp (min_le_left _ _)
    have hsq_dp : euclSq d_p ≤ (C / t_m) * euclSq (y - x) := by
      have hcoeff : -t_m + (C / 2) * t_m ^ 2 ≤ -(t_m / 2) := by
        have : (C / 2) * t_m ^ 2 = (t_m * C) * (t_m / 2) := by ring
        rw [this]; nlinarith [htm_le, htm_pos]
      have h1 : (t_m / 2) * euclSq d_p ≤ (C / 2) * euclSq (y - x) := by
        nlinarith [hcomb, hcoeff, euclSq_nonneg d_p]
      rw [div_mul_eq_mul_div, le_div_iff₀ htm_pos]; linarith
    have heu_dp : euclNorm d_p ≤ Real.sqrt (C / t_m) * euclNorm (y - x) := by
      calc euclNorm d_p = Real.sqrt (euclSq d_p) := rfl
        _ ≤ Real.sqrt ((C / t_m) * euclSq (y - x)) := Real.sqrt_le_sqrt hsq_dp
        _ = Real.sqrt (C / t_m) * euclNorm (y - x) := Real.sqrt_mul (by positivity) _
    rw [dist_eq_norm, dist_eq_norm, hgx, hgy]
    calc ‖p_x - p_y‖ ≤ euclNorm d_p := norm_le_euclNorm d_p
      _ ≤ Real.sqrt (C / t_m) * euclNorm (y - x) := heu_dp
      _ ≤ Real.sqrt (C / t_m) * (Real.sqrt (n : ℝ) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (ks_euclNorm_le_sqrt_mul_norm _) (Real.sqrt_nonneg _)
      _ = K_r * ‖x - y‖ := by dsimp [K_r]; rw [norm_sub_rev y x]; ring
  -- Cone inclusion: `euclBall 0 ((v x₀ - s) / (2 R')) ⊆ g '' Γ`.
  have hcone : euclBall 0 ((v x₀ - s) / (2 * R')) ⊆ g '' Γ := by
    intro p hp
    have hp_lt : euclNorm p < (v x₀ - s) / (2 * R') := by simpa [euclBall] using hp
    have hcont_φ : ContinuousOn (fun y ↦ v y - dotProduct p y) (closure Ω) :=
      hv_cont.continuousOn.sub (by unfold dotProduct; fun_prop : Continuous _).continuousOn
    obtain ⟨xp, hxp_cl, hxp_max⟩ := hK.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hcont_φ
    have hdiam : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, euclNorm (a - b) ≤ 2 * R' := fun a ha b hb ↦ by
      have h1 := ks_euclNorm_add_le a (-b)
      rw [show a + -b = a - b by abel, ks_euclNorm_neg] at h1
      have ha' : euclNorm a ≤ R' := hcl_sub ha
      have hb' : euclNorm b ≤ R' := hcl_sub hb
      linarith
    have hxp_Ω : xp ∈ Ω := by
      by_contra hnot
      have hfr : xp ∈ frontier Ω := ⟨hxp_cl, by rwa [hΩ_open.interior_eq]⟩
      have h1 : v x₀ - dotProduct p x₀ ≤ v xp - dotProduct p xp := hxp_max (subset_closure hx₀)
      have h3 : dotProduct p (x₀ - xp) ≤ euclNorm p * (2 * R') :=
        ((le_abs_self _).trans (abs_dotProduct_le_euclNorm p (x₀ - xp))).trans
          (mul_le_mul_of_nonneg_left (hdiam x₀ (subset_closure hx₀) xp hxp_cl) (euclNorm_nonneg p))
      rw [dotProduct_sub] at h3
      have h5 : euclNorm p * (2 * R') < v x₀ - s := (lt_div_iff₀ (by positivity)).mp hp_lt
      linarith [hbdy xp hfr]
    have hsup : ∀ y ∈ Ω, v y ≤ v xp + dotProduct p (y - xp) := fun y hy ↦ by
      have h1 : v y - dotProduct p y ≤ v xp - dotProduct p xp := hxp_max (subset_closure hy)
      rw [dotProduct_sub]; linarith
    have hs_le : s ≤ v xp := by
      have h1 : v x₀ - dotProduct p x₀ ≤ v xp - dotProduct p xp := hxp_max (subset_closure hx₀)
      have h3 : dotProduct p (x₀ - xp) ≤ euclNorm p * (2 * R') :=
        ((le_abs_self _).trans (abs_dotProduct_le_euclNorm p (x₀ - xp))).trans
          (mul_le_mul_of_nonneg_left (hdiam x₀ (subset_closure hx₀) xp hxp_cl) (euclNorm_nonneg p))
      rw [dotProduct_sub] at h3
      have h5 : euclNorm p * (2 * R') < v x₀ - s := (lt_div_iff₀ (by positivity)).mp hp_lt
      linarith
    exact ⟨xp, ⟨⟨hxp_Ω, p, hsup⟩, hs_le⟩, hg_eq xp ⟨hxp_Ω, p, hsup⟩ p hsup⟩
  -- Split `Γ` into measurable `S_good` (Alexandrov twice-diff) and null `S_bad`!
  set N_alex : Set (Fin n → ℝ) :=
    { x : Fin n → ℝ | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      (H + C • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        memSuperjet2 v x p H ∧ memSubjet2 v x p H }
  have hN_alex : volume N_alex = 0 := alexandrov_semiconvex_ae hv_conv hv_cont
  set N_meas : Set (Fin n → ℝ) := toMeasurable volume N_alex
  have hN_meas_m : MeasurableSet N_meas := measurableSet_toMeasurable volume N_alex
  have hN_meas_zero : volume N_meas = 0 := by rw [measure_toMeasurable]; exact hN_alex
  set S_good : Set (Fin n → ℝ) := Γ \ N_meas
  set S_bad : Set (Fin n → ℝ) := Γ ∩ N_meas
  have hSgood_meas : MeasurableSet S_good := hΓ_meas.diff hN_meas_m
  have hSbad_img : volume (g '' S_bad) = 0 := by
    have hsub_u : S_bad ⊆ ⋃ m : ℕ, S_bad ∩ Γ_m m := fun x hx ↦ by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hΓ_eq ▸ hx.1)
      exact Set.mem_iUnion.mpr ⟨m, hx, hm⟩
    refine measure_mono_null (Set.image_mono hsub_u) ?_
    rw [Set.image_iUnion]
    refine measure_iUnion_null fun m ↦ ?_
    obtain ⟨K_m, hKm⟩ := hg_lip_m m
    exact volume_image_zero_of_lipschitzOn (hKm.mono Set.inter_subset_right)
      (measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_right) hN_meas_zero)
  -- At every `x ∈ S_good`, obtain `(H_x, (-H_x).PosSemidef, HasFDerivWithinAt g H_x S_good x)`.
  have hgood_data : ∀ x ∈ S_good, ∃ (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm),
      (-H).PosSemidef ∧
      HasFDerivWithinAt g (Matrix.toLin' H).toContinuousLinearMap S_good x ∧
      h x ≤ pucciPlus lam Lam (ks_isHermitian_of_isSymm hH) := by
    intro x hx
    have hx_alex : x ∉ N_alex := fun hmem ↦ hx.2 (subset_toMeasurable volume N_alex hmem)
    simp only [N_alex, Set.mem_ofPred_eq, not_not] at hx_alex
    obtain ⟨px, Hx, _, hsup_j, hsub_j⟩ := hx_alex
    obtain ⟨⟨hxΩ, p, hpsup⟩, _⟩ := hx.1
    have hpx_eq : px = p := by
      have hfd1 := (hdiff_on_Γ x ⟨hxΩ, p, hpsup⟩ p hpsup).1
      have hfd2 : HasFDerivAt v (dotCLM px) x := by
        refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
        have hlim : Tendsto (fun h : Fin n → ℝ ↦ x + h) (𝓝 0) (𝓝 x) := by
          have hc : Continuous (fun h : Fin n → ℝ ↦ x + h) := continuous_const.add continuous_id
          simpa using (hc.continuousAt (x := (0 : Fin n → ℝ))).tendsto
        set KH := (∑ i : Fin n, ∑ j : Fin n, |Hx i j|) + 1
        have hKH_pos : 0 < KH := by positivity
        have hsmall : ∀ᶠ h : Fin n → ℝ in 𝓝 0, ‖h‖ < ε / (KH + 2 * (n : ℝ) + 1) :=
          Filter.eventually_of_mem
            (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (KH + 2 * (n : ℝ) + 1))) fun h hh ↦ by
              simpa [Metric.mem_ball, dist_zero_right] using hh
        filter_upwards [hlim.eventually (hsup_j.2 1 zero_lt_one),
          hlim.eventually (hsub_j.2 1 zero_lt_one), hsmall] with h hh1 hh2 hh_lt
        rw [add_sub_cancel_left] at hh1 hh2
        have hq_bd : |quadForm Hx h| ≤ KH * ‖h‖ ^ 2 := by
          calc |quadForm Hx h|
              = |∑ i : Fin n, ∑ j : Fin n, h i * Hx i j * h j| := by
                  congr 1; simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
            _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Hx i j| * ‖h‖ ^ 2 :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                      rw [abs_mul, abs_mul]
                      have h1 : |h i| ≤ ‖h‖ := norm_le_pi_norm h i
                      have h2 : |h j| ≤ ‖h‖ := norm_le_pi_norm h j
                      calc |h i| * |Hx i j| * |h j|
                          = |Hx i j| * (|h i| * |h j|) := by ring
                        _ ≤ |Hx i j| * (‖h‖ * ‖h‖) := mul_le_mul_of_nonneg_left
                            (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
                        _ = |Hx i j| * ‖h‖ ^ 2 := by ring))
            _ ≤ KH * ‖h‖ ^ 2 := by
                  simp_rw [← Finset.sum_mul]
                  nlinarith [sq_nonneg ‖h‖]
        have heu_bd : euclSq h ≤ (n : ℝ) * ‖h‖ ^ 2 := by
          simpa [Fintype.card_fin] using euclSq_le_card_mul_norm_sq h
        rw [Real.norm_eq_abs, dotCLM_apply, abs_le]
        have hlt' : (KH + 2 * (n : ℝ) + 1) * ‖h‖ < ε := by
          linarith [(lt_div_iff₀ (by positivity : 0 < KH + 2 * (n : ℝ) + 1)).mp hh_lt]
        constructor <;> nlinarith [(abs_le.mp hq_bd).1, (abs_le.mp hq_bd).2, norm_nonneg h]
      funext i
      have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (hfd2.unique hfd1)
      rw [dotCLM_apply, dotCLM_apply] at this; simpa [dotProduct, Pi.single_apply] using this
    subst hpx_eq
    have hgx : g x = px := hg_eq x ⟨hxΩ, px, hpsup⟩ px hpsup
    have hnsd : (-Hx).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨ks_isHermitian_of_isSymm hsub_j.1.neg, fun w ↦ ?_⟩
      rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
      suffices hq : ∀ ε > 0, quadForm Hx w ≤ 2 * ε * euclSq w by
        by_contra hlt; push Not at hlt
        have hqpos : 0 < quadForm Hx w := by change 0 < dotProduct w (Hx.mulVec w); linarith
        have hpos_d : 0 < euclSq w + 1 := by linarith [euclSq_nonneg w]
        have h1 := hq (quadForm Hx w / (4 * (euclSq w + 1)))
          (div_pos hqpos (by positivity))
        have h2 : 2 * (quadForm Hx w / (4 * (euclSq w + 1))) * euclSq w < quadForm Hx w := by
          rw [show 2 * (quadForm Hx w / (4 * (euclSq w + 1))) * euclSq w =
            quadForm Hx w * (2 * euclSq w / (4 * (euclSq w + 1))) by ring]
          exact mul_lt_of_lt_one_right hqpos
            ((div_lt_one (by positivity : 0 < 4 * (euclSq w + 1))).mpr
              (by linarith [euclSq_nonneg w]))
        linarith
      intro ε hε
      have hlim : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ ↦ x + t • w) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨ht1, ht2⟩, ht_pos⟩ :=
        (((hlim.eventually (hsub_j.2 ε hε)).and (hlim.eventually (hΩ_open.mem_nhds hxΩ))).and
          self_mem_nhdsWithin).exists
      have hhi := hpsup (x + t • w) ht2
      rw [show x + t • w - x = t • w by abel] at ht1 hhi
      have hq_t : quadForm Hx (t • w) = t ^ 2 * quadForm Hx w := by
        simp [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
      have heu_t : euclSq (t • w) = t ^ 2 * euclSq w := by
        simp only [euclSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hq_t, heu_t] at ht1
      have : t ^ 2 * (quadForm Hx w - 2 * ε * euclSq w) ≤ 0 := by linarith
      linarith [nonpos_of_mul_nonpos_right this (sq_pos_of_pos ht_pos)]
    have hfd_g : HasFDerivWithinAt g (Matrix.toLin' Hx).toContinuousLinearMap S_good x := by
      refine hasFDerivWithinAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
      set KH := (∑ i : Fin n, ∑ j : Fin n, |Hx i j|) + 1
      have hKH_pos : 0 < KH := by positivity
      set c_k := (KH / 2 + 5) * Real.sqrt (n : ℝ) + 1
      have hck_pos : 0 < c_k := by positivity
      set η := min 1 ((ε / c_k) ^ 2)
      have hη_pos : 0 < η := lt_min one_pos (by positivity)
      have hη_le1 : η ≤ 1 := min_le_left _ _
      have hsqrt_η : Real.sqrt η * c_k ≤ ε := by
        have h1 : Real.sqrt η ≤ ε / c_k :=
          (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
        exact (le_div_iff₀ hck_pos).mp h1
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
        ((hsup_j.2 η hη_pos).and (hsub_j.2 η hη_pos))
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
      set r := min r₁ r₂ / (2 * Real.sqrt (n : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr_pos),
        self_mem_nhdsWithin] with y hy_ball hy_good
      by_cases hyx : y = x
      · subst hyx; simp
      obtain ⟨⟨hyΩ, py, hpysup⟩, _⟩ := hy_good.1
      have hgy : g y = py := hg_eq y ⟨hyΩ, py, hpysup⟩ py hpysup
      set d_v := py - px - Hx.mulVec (y - x)
      change ‖g y - g x - Hx.mulVec (y - x)‖ ≤ ε * ‖y - x‖
      rw [hgy, hgx]
      by_cases hdv0 : d_v = 0
      · rw [show py - px - Hx.mulVec (y - x) = d_v from rfl, hdv0, norm_zero]; positivity
      have hdv_pos : 0 < euclNorm d_v :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (euclSq_nonneg d_v) fun hz ↦
          hdv0 ((euclSq_eq_zero_iff d_v).mp hz.symm))
      have hyx_pos : 0 < euclNorm (y - x) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (euclSq_nonneg _) fun hz ↦
          hyx (sub_eq_zero.mp ((euclSq_eq_zero_iff _).mp hz.symm)))
      set u_dir := -((euclNorm d_v)⁻¹ • d_v)
      have hu_norm : euclNorm u_dir = 1 := by
        rw [ks_euclNorm_neg, ks_euclNorm_smul, abs_of_pos (inv_pos.mpr hdv_pos),
          inv_mul_cancel₀ hdv_pos.ne']
      set t := Real.sqrt η * euclNorm (y - x)
      have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hη_pos) hyx_pos
      have ht_le : t ≤ euclNorm (y - x) := by
        have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt hη_le1).trans_eq Real.sqrt_one
        nlinarith [hyx_pos]
      set z := y + t • u_dir
      have hyx_eu : euclNorm (y - x) < min r₁ r₂ / 2 := by
        have h1 : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
        have h2 := (ks_euclNorm_le_sqrt_mul_norm (y - x)).trans_lt
          (mul_le_mul_of_nonneg_left h1.le (Real.sqrt_nonneg _) |>.trans_lt (by
            have : Real.sqrt (n : ℝ) * r < min r₁ r₂ / 2 := by
              dsimp [r]
              have hpos : 0 < 2 * Real.sqrt (n : ℝ) + 1 := by positivity
              rw [show Real.sqrt (n : ℝ) * (min r₁ r₂ / (2 * Real.sqrt (n : ℝ) + 1)) =
                min r₁ r₂ * (Real.sqrt (n : ℝ) / (2 * Real.sqrt (n : ℝ) + 1)) by ring]
              have : Real.sqrt (n : ℝ) / (2 * Real.sqrt (n : ℝ) + 1) < 1 / 2 := by
                rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith [Real.sqrt_nonneg (n : ℝ)]
              have hm : 0 < min r₁ r₂ := lt_min hr₁_pos hr₂_pos
              nlinarith
            exact this))
        exact h2
      have hzx_eu : euclNorm (z - x) ≤ 2 * euclNorm (y - x) := by
        have h1 : z - x = (y - x) + t • u_dir := by dsimp [z]; abel
        rw [h1]
        have := ks_euclNorm_add_le (y - x) (t • u_dir)
        rw [ks_euclNorm_smul, abs_of_pos ht_pos, hu_norm, mul_one] at this; linarith
      have hy_r1 : dist y x < r₁ := by
        rw [dist_eq_norm]
        exact ((norm_le_euclNorm _).trans_lt hyx_eu).trans_le (by linarith [min_le_left r₁ r₂])
      have hz_r1 : dist z x < r₁ := by
        rw [dist_eq_norm]
        exact ((norm_le_euclNorm _).trans hzx_eu).trans_lt (by linarith [hyx_eu, min_le_left r₁ r₂])
      have hz_Ω : z ∈ Ω := hr₂ (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ((norm_le_euclNorm _).trans hzx_eu).trans_lt
          (by linarith [hyx_eu, min_le_right r₁ r₂]))
      have h1 := (hr₁ hy_r1).1
      have h2 := (hr₁ hz_r1).2
      have h3 := hpysup z hz_Ω
      rw [show z - y = t • u_dir by dsimp [z]; abel, dotProduct_smul, smul_eq_mul] at h3
      have hq_exp : quadForm Hx (z - x) =
          quadForm Hx (y - x) + 2 * t * dotProduct (Hx.mulVec (y - x)) u_dir +
            t ^ 2 * quadForm Hx u_dir := by
        have hsym : Hxᵀ = Hx := hsub_j.1
        have hsym_eq : dotProduct u_dir (Hx.mulVec (y - x)) =
            dotProduct (Hx.mulVec (y - x)) u_dir := dotProduct_comm _ _
        have hsym_eq2 : dotProduct (y - x) (Hx.mulVec u_dir) =
            dotProduct (Hx.mulVec (y - x)) u_dir := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
        have hzx : z - x = (y - x) + t • u_dir := by dsimp [z]; abel
        rw [hzx]
        simp only [quadForm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_eq, hsym_eq2]
        ring
      have hdot_lin : dotProduct px (z - x) =
          dotProduct px (y - x) + t * dotProduct px u_dir := by
        rw [show z - x = (y - x) + t • u_dir by dsimp [z]; abel, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      have hcomb_dir : dotProduct (px + Hx.mulVec (y - x) - py) u_dir = euclNorm d_v := by
        have : px + Hx.mulVec (y - x) - py = -d_v := by dsimp [d_v]; abel
        rw [this]; dsimp [u_dir]
        rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_smul, smul_eq_mul]
        change (euclNorm d_v)⁻¹ * euclSq d_v = euclNorm d_v
        rw [← euclNorm_sq d_v]; field_simp [hdv_pos.ne']
      have hq_u_bd : -quadForm Hx u_dir ≤ KH := by
        have hq_exp : quadForm Hx u_dir =
            ∑ i : Fin n, ∑ j : Fin n, u_dir i * Hx i j * u_dir j := by
          simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        calc -quadForm Hx u_dir ≤ |quadForm Hx u_dir| := neg_le_abs _
          _ = |∑ i : Fin n, ∑ j : Fin n, u_dir i * Hx i j * u_dir j| := by rw [hq_exp]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |u_dir i * Hx i j * u_dir j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                  Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Hx i j| * ‖u_dir‖ ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                  rw [abs_mul, abs_mul]
                  have hi : |u_dir i| ≤ ‖u_dir‖ := norm_le_pi_norm u_dir i
                  have hj : |u_dir j| ≤ ‖u_dir‖ := norm_le_pi_norm u_dir j
                  calc |u_dir i| * |Hx i j| * |u_dir j|
                      = |Hx i j| * (|u_dir i| * |u_dir j|) := by ring
                    _ ≤ |Hx i j| * (‖u_dir‖ * ‖u_dir‖) := mul_le_mul_of_nonneg_left
                        (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
                    _ = |Hx i j| * ‖u_dir‖ ^ 2 := by ring
          _ ≤ KH := by
                have hu1 : ‖u_dir‖ ≤ 1 := (norm_le_euclNorm u_dir).trans_eq hu_norm
                have hsq1 : ‖u_dir‖ ^ 2 ≤ 1 := by
                  rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) hu1 |>.trans hu1
                simp_rw [← Finset.sum_mul]
                have hsnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |Hx i j| :=
                  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
                calc (∑ i : Fin n, ∑ j : Fin n, |Hx i j|) * ‖u_dir‖ ^ 2
                    ≤ (∑ i : Fin n, ∑ j : Fin n, |Hx i j|) * 1 :=
                        mul_le_mul_of_nonneg_left hsq1 hsnn
                  _ ≤ KH := by dsimp [KH]; linarith
      have hzx_sq : euclSq (z - x) ≤ 4 * euclSq (y - x) := by
        rw [← euclNorm_sq, ← euclNorm_sq]
        calc euclNorm (z - x) ^ 2 ≤ (2 * euclNorm (y - x)) ^ 2 :=
              pow_le_pow_left₀ (euclNorm_nonneg _) hzx_eu 2
          _ = 4 * euclNorm (y - x) ^ 2 := by ring
      have ht_sq : t ^ 2 = η * euclSq (y - x) := by
        dsimp [t]; rw [mul_pow, Real.sq_sqrt hη_pos.le, euclNorm_sq]
      have hlin_comb : t * euclNorm d_v ≤ (KH / 2 + 5) * η * euclSq (y - x) := by
        have hdot_exp : t * dotProduct (px + Hx.mulVec (y - x) - py) u_dir =
            t * dotProduct px u_dir + t * dotProduct (Hx.mulVec (y - x)) u_dir -
              t * dotProduct py u_dir := by
          rw [sub_dotProduct, add_dotProduct]; ring
        rw [← hcomb_dir, hdot_exp]
        have ha : t * dotProduct px u_dir + t * dotProduct (Hx.mulVec (y - x)) u_dir ≤
            t * dotProduct py u_dir + (KH / 2) * t ^ 2 + 5 * η * euclSq (y - x) := by
          have hq_t : -(t ^ 2 / 2) * quadForm Hx u_dir ≤ (KH / 2) * t ^ 2 := by
            have := mul_le_mul_of_nonneg_left hq_u_bd (by positivity : 0 ≤ t ^ 2 / 2)
            linarith
          have hz_t : η * euclSq (z - x) ≤ 4 * η * euclSq (y - x) := by
            have := mul_le_mul_of_nonneg_left hzx_sq hη_pos.le; linarith
          linarith [h1, h2, h3, hq_exp, hdot_lin, hq_t, hz_t]
        have hb : (KH / 2) * t ^ 2 = (KH / 2) * η * euclSq (y - x) := by rw [ht_sq]; ring
        linarith
      have heu_dv : euclNorm d_v ≤ (KH / 2 + 5) * Real.sqrt η * euclNorm (y - x) := by
        have hsq_eq : t * ((KH / 2 + 5) * Real.sqrt η * euclNorm (y - x)) =
            (KH / 2 + 5) * η * euclSq (y - x) := by
          dsimp [t]; rw [← euclNorm_sq (y - x)]
          calc Real.sqrt η * euclNorm (y - x) * ((KH / 2 + 5) * Real.sqrt η * euclNorm (y - x))
              = (KH / 2 + 5) * (Real.sqrt η * Real.sqrt η) * euclNorm (y - x) ^ 2 := by ring
            _ = (KH / 2 + 5) * η * euclNorm (y - x) ^ 2 := by rw [Real.mul_self_sqrt hη_pos.le]
        nlinarith [hlin_comb, hsq_eq, ht_pos]
      calc ‖d_v‖ ≤ euclNorm d_v := norm_le_euclNorm d_v
        _ ≤ (KH / 2 + 5) * Real.sqrt η * euclNorm (y - x) := heu_dv
        _ ≤ (KH / 2 + 5) * Real.sqrt η * (Real.sqrt (n : ℝ) * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (ks_euclNorm_le_sqrt_mul_norm _) (by positivity)
        _ ≤ (Real.sqrt η * c_k) * ‖y - x‖ := by
            have hc' : (KH / 2 + 5) * Real.sqrt (n : ℝ) ≤ c_k := by dsimp [c_k]; linarith
            calc (KH / 2 + 5) * Real.sqrt η * (Real.sqrt (n : ℝ) * ‖y - x‖)
                = (Real.sqrt η * ((KH / 2 + 5) * Real.sqrt (n : ℝ))) * ‖y - x‖ := by ring
              _ ≤ (Real.sqrt η * c_k) * ‖y - x‖ := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hc' (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hsqrt_η (norm_nonneg _)
    exact ⟨Hx, hsub_j.1, hnsd, hfd_g, hsub x hxΩ px Hx hsub_j.1 hsup_j⟩
  -- Apply Jacobian area formula on `S_good`!
  let H_pick : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    if hx : x ∈ S_good then Classical.choose (hgood_data x hx) else 0
  have hcone_vol : volume (euclBall (0 : Fin n → ℝ) ((v x₀ - s) / (2 * R'))) ≤
      volume (g '' S_good) := by
    have h1 := measure_mono hcone (μ := volume)
    have hsub_u : g '' Γ ⊆ g '' S_good ∪ g '' S_bad := by
      rw [← Set.image_union]; refine Set.image_mono fun x hx ↦ ?_
      by_cases hm : x ∈ N_meas
      · exact Or.inr ⟨hx, hm⟩
      · exact Or.inl ⟨hx, hm⟩
    exact h1.trans ((measure_mono hsub_u).trans
      ((measure_union_le _ _).trans_eq (by rw [hSbad_img, add_zero])))
  have hjac := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (μ := volume) hSgood_meas
    (f := g) (f' := fun x ↦ (Matrix.toLin' (H_pick x)).toContinuousLinearMap)
    (fun x hx ↦ by
      have hH := Classical.choose_spec (hgood_data x hx)
      simpa [H_pick, dite_eq_left hx] using hH.2.2.1)
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ)) n
  have hlam_pow_pos : 0 < lam ^ n := pow_pos hlam n
  have hvol_eq : ENNReal.ofReal ((n : ℝ) ^ n * lam ^ n) *
      volume (euclBall (0 : Fin n → ℝ) ((v x₀ - s) / (2 * R'))) =
      ENNReal.ofReal ((n : ℝ) ^ n * ((v x₀ - s) / (2 * R')) ^ n * unitBallVol n * lam ^ n) := by
    have hM : 0 < v x₀ - s := sub_pos.mpr hvs
    rw [← ENNReal.ofReal_toReal (volume_euclBall_lt_top _).ne,
      volume_euclBall_toReal (div_pos hM (by positivity)),
      ← ENNReal.ofReal_mul (mul_nonneg hn_pow_pos.le hlam_pow_pos.le)]
    congr 1; ring
  calc ENNReal.ofReal ((n : ℝ) ^ n * ((v x₀ - s) / (2 * R')) ^ n * unitBallVol n * lam ^ n)
      = ENNReal.ofReal ((n : ℝ) ^ n * lam ^ n) *
          volume (euclBall (0 : Fin n → ℝ) ((v x₀ - s) / (2 * R'))) := hvol_eq.symm
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ n * lam ^ n) *
          ∫⁻ x in S_good,
            ENNReal.ofReal |((Matrix.toLin' (H_pick x)).toContinuousLinearMap).det| :=
          mul_le_mul_of_nonneg_left (hcone_vol.trans hjac) bot_le
    _ = ∫⁻ x in S_good,
          ENNReal.ofReal ((n : ℝ) ^ n * lam ^ n) *
            ENNReal.ofReal |((Matrix.toLin' (H_pick x)).toContinuousLinearMap).det| :=
          (MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in S_good, ENNReal.ofReal (max (-h x) 0 ^ n) := by
          refine lintegral_mono_ae ((ae_restrict_mem hSgood_meas).mono fun x hx ↦ ?_)
          have hspec := Classical.choose_spec (hgood_data x hx)
          have hH_eq : H_pick x = Classical.choose (hgood_data x hx) := dite_eq_left hx
          rw [hH_eq, show
              ((Matrix.toLin' (Classical.choose (hgood_data x hx))).toContinuousLinearMap).det =
              LinearMap.det (Matrix.toLin' (Classical.choose (hgood_data x hx))) from rfl,
            LinearMap.det_toLin',
            ← ENNReal.ofReal_mul (mul_nonneg hn_pow_pos.le hlam_pow_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          set Hx := Classical.choose (hgood_data x hx)
          have hp_eq : pucciPlus lam Lam (ks_isHermitian_of_isSymm hspec.1) =
              lam * Matrix.trace Hx :=
            pucciPlus_of_neg_posSemidef hlam hll (ks_isHermitian_of_isSymm hspec.1) hspec.2.1
          have htr_lb : h x ≤ Matrix.trace ((lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * Hx) := by
            rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, ← hp_eq]
            exact hspec.2.2.2
          have hA_pd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
            ks_posDef_smul_one hlam
          have hb := abp_hessian_det_bound hn hA_pd hspec.2.1 htr_lb
          have hdetA : (lam • (1 : Matrix (Fin n) (Fin n) ℝ)).det = lam ^ n := by
            rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
          rw [hdetA] at hb
          have hrew : (n : ℝ) ^ n * lam ^ n * ((max (-h x) 0 / (n : ℝ)) ^ n / lam ^ n) =
              max (-h x) 0 ^ n := by
            rw [div_pow]; field_simp [hn_pow_pos.ne', hlam_pow_pos.ne']
          exact (mul_le_mul_of_nonneg_left hb
            (mul_nonneg hn_pow_pos.le hlam_pow_pos.le)).trans_eq hrew
    _ ≤ ∫⁻ x in Γ, ENNReal.ofReal (max (-h x) 0 ^ n) :=
          lintegral_mono_set Set.sdiff_subset
    _ ≤ ∫⁻ x in Γ, g_ub x :=
          lintegral_mono_ae ((ae_restrict_mem hΓ_meas).mono fun x hx ↦ hub x hx.1.1 hx.2)
    _ ≤ ∫⁻ x in Ω, g_ub x := lintegral_mono_set fun _ hx ↦ hx.1.1

/-- **Contact-set Viscosity ABP Estimate** (via sup-convolution + `abp_pucci_semiconvex_ennreal`):
for any continuous `w, h` on `closure (euclBall 0 R)` with
`IsPucciViscSub lam Lam (euclBall 0 R) w h`,
`w ≤ s` on `frontier (euclBall 0 R)`, `s < w x₀`, and continuous `f₀ ≥ 0` with
`max (-h x) 0 ≤ f₀ x + (if euclNorm x < ρ then K₀ else 0)`. -/
theorem abp_maximum_principle_pucci_visc_contact (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {w h f₀ : (Fin n → ℝ) → ℝ} {s ρ K₀ : ℝ} {x₀ : Fin n → ℝ}
    (hw_cont : ContinuousOn w (closure (euclBall 0 R)))
    (hh_cont : ContinuousOn h (closure (euclBall 0 R)))
    (hsub : IsPucciViscSub lam Lam (euclBall 0 R) w h)
    (hbdy : ∀ y ∈ frontier (euclBall 0 R), w y ≤ s)
    (hx₀ : x₀ ∈ euclBall 0 R) (hws : s < w x₀)
    (hf₀_cont : ContinuousOn f₀ (closure (euclBall 0 R)))
    (hf₀_nn : ∀ x ∈ closure (euclBall 0 R), 0 ≤ f₀ x)
    (hρ : 0 < ρ) (hK₀ : 0 ≤ K₀)
    (hbound : ∀ x ∈ closure (euclBall 0 R),
      max (-h x) 0 ≤ f₀ x + (if euclNorm x < ρ then K₀ else 0)) :
    ENNReal.ofReal ((n : ℝ) ^ n * ((w x₀ - s) / (2 * R)) ^ n * unitBallVol n * lam ^ n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) *
        ((∫⁻ x in euclBall 0 R, ENNReal.ofReal (f₀ x ^ n)) +
          ENNReal.ofReal (K₀ ^ n) * volume { x ∈ euclBall 0 ρ | s ≤ w x }) := by
  set K : Set (Fin n → ℝ) := closure (euclBall 0 R)
  have hcl_sub : K ⊆ { x : Fin n → ℝ | euclNorm x ≤ R } :=
    closure_minimal (fun x hx ↦ (by simpa [euclBall] using hx : euclNorm x < R).le)
      (isClosed_le continuous_euclNorm continuous_const)
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_euclNorm x).trans (hcl_sub hx)
  have hK_ne : K.Nonempty := ⟨x₀, subset_closure hx₀⟩
  obtain ⟨M_w, hMw_bd⟩ := hK_cpt.exists_bound_of_continuousOn hw_cont
  set M := max M_w 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hw_abs : ∀ y ∈ K, |w y| ≤ M := fun y hy ↦ by
    have := hMw_bd y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have huc_w := hK_cpt.uniformContinuousOn_of_continuous hw_cont
  have huc_h := hK_cpt.uniformContinuousOn_of_continuous hh_cont
  have huc_f := hK_cpt.uniformContinuousOn_of_continuous hf₀_cont
  have hM_gap : 0 < w x₀ - s := sub_pos.mpr hws
  have hx₀_lt : euclNorm x₀ < R := by simpa [euclBall] using hx₀
  set I_f : ℝ≥0∞ := ∫⁻ x in euclBall 0 R, ENNReal.ofReal (f₀ x ^ n)
  obtain ⟨M_f, hMf_bd⟩ := hK_cpt.exists_bound_of_continuousOn hf₀_cont
  have hIf_fin : I_f ≠ ⊤ := by
    have h1 : I_f ≤ ∫⁻ _x in euclBall 0 R, ENNReal.ofReal (max M_f 0 ^ n) :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf₀_nn x (subset_closure hx)) ?_ n)
        have := hMf_bd x (subset_closure hx)
        rw [Real.norm_eq_abs, abs_of_nonneg (hf₀_nn x (subset_closure hx))] at this
        exact this.trans (le_max_left _ _))
    rw [setLIntegral_const] at h1
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R))).ne
  -- Sequence `τ_k = 1 / (k + 4)` shrinking to `0`, proving the estimate at each `k`!
  set S_core : Set (Fin n → ℝ) := { x ∈ closure (euclBall 0 ρ) | s ≤ w x }
  have hstep : ∀ k : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / ((k : ℝ) + 1) ∧
      ENNReal.ofReal ((n : ℝ) ^ n * (max (w x₀ - s - τ) 0 / (2 * R)) ^ n *
          unitBallVol n * lam ^ n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n) *
          ((∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τ) ^ n)) +
            ENNReal.ofReal (K₀ ^ n) *
              volume ((K ∩ { x | s ≤ w x }) ∩ euclBall 0 (ρ + 1 / ((k : ℝ) + 1)))) := by
    intro k
    set τ := min (1 / ((k : ℝ) + 1)) ((w x₀ - s) / 2)
    have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
    have hτ_le : τ ≤ 1 / ((k : ℝ) + 1) := min_le_left _ _
    obtain ⟨δ₁, hδ₁, hw_mod⟩ := Metric.uniformContinuousOn_iff.mp huc_w τ hτ_pos
    obtain ⟨δ₂, hδ₂, hh_mod⟩ := Metric.uniformContinuousOn_iff.mp huc_h τ hτ_pos
    obtain ⟨δ₃, hδ₃, hf_mod⟩ := Metric.uniformContinuousOn_iff.mp huc_f τ hτ_pos
    set δ := min (min (min δ₁ δ₂) (min δ₃ (1 / ((k : ℝ) + 1)))) ((R - euclNorm x₀) / 2) / 4
    have hδ_pos : 0 < δ := by
      have : 0 < R - euclNorm x₀ := sub_pos.mpr hx₀_lt; positivity
    have hδ_lt_R : δ < R := by
      have h1 : δ ≤ (R - euclNorm x₀) / 8 := by
        calc δ ≤ ((R - euclNorm x₀) / 2) / 4 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          _ = (R - euclNorm x₀) / 8 := by ring
      linarith [euclNorm_nonneg x₀]
    set ε := δ ^ 2 / (4 * M)
    have hε_pos : 0 < ε := by positivity
    have hdisp : ∀ x ∈ K, ∀ y ∈ K,
        ksSupConv K w ε x = w y - euclSq (x - y) / (2 * ε) → euclNorm (x - y) ≤ δ := by
      intro x hx y hy heq
      have hge := ksSupConv_ge hK_cpt hw_cont hx (ε := ε)
      have hsq : euclSq (x - y) ≤ 4 * ε * M := by
        have h1 : euclSq (x - y) / (2 * ε) ≤ w y - w x := by linarith
        have h2 : w y - w x ≤ 2 * M := by
          linarith [(abs_le.mp (hw_abs y hy)).2, (abs_le.mp (hw_abs x hx)).1]
        have := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp (h1.trans h2); linarith
      have hsq' : euclSq (x - y) ≤ δ ^ 2 := by
        dsimp [ε] at hsq
        have : 4 * (δ ^ 2 / (4 * M)) * M = δ ^ 2 := by field_simp [hM_pos.ne']
        linarith
      exact (Real.sqrt_le_sqrt hsq').trans_eq (Real.sqrt_sq hδ_pos.le)
    have h2δ_le_δ₁ : 2 * δ < δ₁ := by
      have : δ ≤ δ₁ / 4 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) (by norm_num)
      linarith
    have h2δ_le_δ₂ : 2 * δ < δ₂ := by
      have : δ ≤ δ₂ / 4 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) (by norm_num)
      linarith
    have h2δ_le_δ₃ : 2 * δ < δ₃ := by
      have : δ ≤ δ₃ / 4 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
      linarith
    have hδ_le_k : δ ≤ 1 / ((k : ℝ) + 1) := by
      have : δ ≤ (1 / ((k : ℝ) + 1)) / 4 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
      linarith
    set v := ksSupConv K w ε
    obtain ⟨hv_conv, hv_cont⟩ :=
      ksSupConv_semiconvex_and_cont hK_cpt hK_ne hε_pos hR.le hcl_sub hw_cont
    set R' := R - δ
    have hR'_pos : 0 < R' := sub_pos.mpr hδ_lt_R
    have hx₀_R' : x₀ ∈ euclBall 0 R' := by
      change euclNorm (x₀ - 0) < R - δ; rw [sub_zero]
      have : δ ≤ (R - euclNorm x₀) / 8 := by
        calc δ ≤ ((R - euclNorm x₀) / 2) / 4 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          _ = (R - euclNorm x₀) / 8 := by ring
      linarith [sub_pos.mpr hx₀_lt]
    have hv_bdy : ∀ x ∈ frontier (euclBall 0 R'), v x ≤ s + τ := by
      intro x hx
      have hcl_R' : euclNorm x ≤ R' :=
        closure_minimal (fun z hz ↦ (by simpa [euclBall] using hz : euclNorm z < R').le)
          (isClosed_le continuous_euclNorm continuous_const) hx.1
      have heq_R' : euclNorm x = R' := le_antisymm hcl_R' (by
        by_contra hlt; push Not at hlt
        exact hx.2 (by rw [(isOpen_euclBall 0 R').interior_eq]; simpa [euclBall] using hlt))
      have hx_K : x ∈ K :=
        subset_closure (by change euclNorm (x - 0) < R; rw [sub_zero, heq_R']; linarith)
      obtain ⟨y, hy_K, hvy⟩ := ksSupConv_exists_max hK_cpt hK_ne hw_cont x
      have hxy : euclNorm (x - y) ≤ δ := hdisp x hx_K y hy_K hvy
      set b := (R / R') • x
      have hb_norm : euclNorm b = R := by
        dsimp [b]; rw [ks_euclNorm_smul, abs_of_pos (div_pos hR hR'_pos), heq_R',
          div_mul_cancel₀ R hR'_pos.ne']
      have hb_fr : b ∈ frontier (euclBall 0 R) := by
        refine ⟨?_, fun hbi ↦ ?_⟩
        · have hlim : Tendsto (fun j : ℕ ↦ ((1 - 1 / ((j : ℝ) + 2))) • b) atTop (𝓝 b) := by
            have h1 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub
              (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                  change 1 / (((j + 1 : ℕ) : ℝ) + 1) = 1 / ((j : ℝ) + 2); push_cast; ring)
            simpa using h1.smul_const b
          refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ ?_)
          change euclNorm (((1 - 1 / ((j : ℝ) + 2)) • b) - 0) < R; rw [sub_zero]
          have hpos : 0 < 1 / ((j : ℝ) + 2) := by positivity
          have hle : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
          rw [ks_euclNorm_smul, abs_of_pos (by linarith), hb_norm]; nlinarith
        · rw [(isOpen_euclBall 0 R).interior_eq] at hbi
          change euclNorm (b - 0) < R at hbi; rw [sub_zero, hb_norm] at hbi; exact lt_irrefl _ hbi
      have hxb : euclNorm (x - b) = δ := by
        have h : x - b = (-(δ / R')) • x := by
          dsimp [b]; funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hR_eq : R = R' + δ := by dsimp [R']; ring
          rw [hR_eq]; field_simp [hR'_pos.ne']; ring
        rw [h, ks_euclNorm_smul, abs_neg, abs_of_pos (div_pos hδ_pos hR'_pos), heq_R',
          div_mul_cancel₀ δ hR'_pos.ne']
      have hyb : dist y b < δ₁ := by
        rw [dist_eq_norm]
        have h1 : euclNorm (y - b) ≤ 2 * δ := by
          calc euclNorm (y - b) ≤ euclNorm (y - x) + euclNorm (x - b) := ks_euclNorm_sub_le y x b
            _ = euclNorm (x - y) + euclNorm (x - b) := by
                rw [show y - x = -(x - y) by abel, ks_euclNorm_neg]
            _ ≤ 2 * δ := by linarith
        exact ((norm_le_euclNorm _).trans h1).trans_lt h2δ_le_δ₁
      have hw_close := hw_mod y hy_K b hb_fr.1 hyb
      rw [Real.dist_eq] at hw_close
      have hnonneg : 0 ≤ euclSq (x - y) / (2 * ε) := div_nonneg (euclSq_nonneg _) (by positivity)
      have hvy_le : v x ≤ w y := by dsimp [v]; linarith
      linarith [(abs_lt.mp hw_close).2, hbdy b hb_fr]
    have hv_sub : IsPucciViscSub lam Lam (euclBall 0 R') v (fun x ↦ h x - τ) := by
      intro x hx p H hH hjet
      have hx_lt : euclNorm x < R - δ := by simpa [euclBall, R'] using hx
      have hx_K : x ∈ K := subset_closure (by change euclNorm (x - 0) < R; rw [sub_zero]; linarith)
      obtain ⟨y, hy_K, hvy⟩ := ksSupConv_exists_max hK_cpt hK_ne hw_cont x
      have hxy : euclNorm (x - y) ≤ δ := hdisp x hx_K y hy_K hvy
      have hy_Ω : y ∈ euclBall 0 R := by
        change euclNorm (y - 0) < R; rw [sub_zero]
        have h1 := ks_euclNorm_add_le x (y - x)
        rw [show x + (y - x) = y by abel, show y - x = -(x - y) by abel, ks_euclNorm_neg] at h1
        linarith
      have hw_jet : memSuperjet2 w y p H := by
        refine ⟨hH, fun η hη ↦ ?_⟩
        have hlim : Tendsto (fun z : Fin n → ℝ ↦ x + (z - y)) (𝓝 y) (𝓝 x) := by
          have hc : Continuous (fun z : Fin n → ℝ ↦ x + (z - y)) := by fun_prop
          simpa using (hc.continuousAt (x := y)).tendsto
        filter_upwards [hlim.eventually (hjet.2 η hη),
          (isOpen_euclBall 0 R).mem_nhds hy_Ω] with z hz hz_Ω
        have hz_sub : x + (z - y) - x = z - y := by abel
        have hxz : x + (z - y) - z = x - y := by abel
        rw [hz_sub] at hz
        have hge : w z - euclSq (x + (z - y) - z) / (2 * ε) ≤ v (x + (z - y)) := by
          have hc : ContinuousOn (fun t ↦ w t - euclSq (x + (z - y) - t) / (2 * ε)) K :=
            hw_cont.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn
          exact le_csSup (hK_cpt.image_of_continuousOn hc).bddAbove ⟨z, subset_closure hz_Ω, rfl⟩
        rw [hxz] at hge; dsimp [v] at hvy hz; linarith
      have h0 := hsub y hy_Ω p H hH hw_jet
      have hdist : dist x y < δ₂ := by
        rw [dist_eq_norm]; exact ((norm_le_euclNorm _).trans hxy).trans_lt (by linarith)
      have hh_c := hh_mod x hx_K y hy_K hdist; rw [Real.dist_eq] at hh_c
      have hhy : h x - τ < h y := by linarith [(abs_lt.mp hh_c).2]
      exact hhy.le.trans h0
    have hvx₀ : s + τ < v x₀ := by
      have hge := ksSupConv_ge hK_cpt hw_cont (subset_closure hx₀) (ε := ε)
      have hτ_lt : τ < w x₀ - s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    set S_k : Set (Fin n → ℝ) :=
      (K ∩ { x | s ≤ w x }) ∩ euclBall 0 (ρ + 1 / ((k : ℝ) + 1))
    let : DecidablePred (· ∈ S_k) := Classical.decPred _
    let g_ub : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal ((2 : ℝ) ^ n) *
        (ENNReal.ofReal ((f₀ x + 2 * τ) ^ n) +
          S_k.indicator (fun _ ↦ ENNReal.ofReal (K₀ ^ n)) x)
    have hSk_meas : MeasurableSet S_k :=
      ((hw_cont.preimage_isClosed_of_isClosed isClosed_closure (t := Ici s)
        isClosed_Ici).measurableSet).inter
        (measurableSet_euclBall 0 _)
    have hub : ∀ x ∈ euclBall 0 R', s + τ ≤ v x →
        ENNReal.ofReal (max (-(h x - τ)) 0 ^ n) ≤ g_ub x := by
      intro x hx_R' hx_s
      have hx_lt : euclNorm x < R' := by simpa [euclBall] using hx_R'
      have hx_K : x ∈ K := subset_closure (by change euclNorm (x - 0) < R; rw [sub_zero]; linarith)
      have hfx_nn : 0 ≤ f₀ x := hf₀_nn x hx_K
      have hsum_le : max (-(h x - τ)) 0 ≤
          (f₀ x + 2 * τ) + (if x ∈ S_k then K₀ else 0) := by
        have hbd := hbound x hx_K
        have h1 : max (-(h x - τ)) 0 ≤ max (-h x) 0 + τ :=
          max_le (by linarith [le_max_left (-h x) 0]) (by linarith [le_max_right (-h x) 0])
        by_cases hρx : euclNorm x < ρ
        · have hx_Sk : x ∈ S_k := by
            refine ⟨⟨hx_K, ?_⟩, by
              change euclNorm (x - 0) < ρ + _; rw [sub_zero]
              linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
            obtain ⟨y, hy_K, hvy⟩ := ksSupConv_exists_max hK_cpt hK_ne hw_cont x
            have hxy : euclNorm (x - y) ≤ δ := hdisp x hx_K y hy_K hvy
            have hdist : dist x y < δ₁ := by
              rw [dist_eq_norm]; exact ((norm_le_euclNorm _).trans hxy).trans_lt (by linarith)
            have hw_c := hw_mod x hx_K y hy_K hdist; rw [Real.dist_eq] at hw_c
            have : 0 ≤ euclSq (x - y) / (2 * ε) := div_nonneg (euclSq_nonneg _) (by positivity)
            have hvsx : s + τ ≤ v x := hx_s
            have hvy' : v x = w y - euclSq (x - y) / (2 * ε) := hvy
            have hwy_lt : w y < w x + τ := by linarith [(abs_lt.mp hw_c).1]
            change s ≤ w x; linarith
          rw [ite_eq_left hρx] at hbd; rw [ite_eq_left hx_Sk]
          have h1' : -(h x - τ) ≤ f₀ x + 2 * τ + K₀ := by
            have : -h x ≤ f₀ x + K₀ := (le_max_left _ _).trans hbd; linarith
          exact max_le h1' (by positivity)
        · rw [ite_eq_right hρx, add_zero] at hbd
          have hnn : 0 ≤ (if x ∈ S_k then K₀ else 0) := by
            by_cases hxs : x ∈ S_k
            · rw [ite_eq_left hxs]; exact hK₀
            · rw [ite_eq_right hxs]
          have h1' : -(h x - τ) ≤ f₀ x + 2 * τ := by
            have : -h x ≤ f₀ x := (le_max_left _ _).trans hbd; linarith
          exact (max_le h1' (by positivity)).trans (le_add_of_nonneg_right hnn)
      have hpow : max (-(h x - τ)) 0 ^ n ≤
          (2 : ℝ) ^ n * ((f₀ x + 2 * τ) ^ n + (if x ∈ S_k then K₀ ^ n else 0)) := by
        set a_v : ℝ := f₀ x + 2 * τ; set b_v : ℝ := if x ∈ S_k then K₀ else 0
        have ha_v : 0 ≤ a_v := by positivity
        have hb_v : 0 ≤ b_v := by
          dsimp [b_v]; by_cases hxs : x ∈ S_k
          · rw [ite_eq_left hxs]; exact hK₀
          · rw [ite_eq_right hxs]
        calc max (-(h x - τ)) 0 ^ n ≤ (a_v + b_v) ^ n :=
              pow_le_pow_left₀ (le_max_right _ _) hsum_le n
          _ ≤ (2 * max a_v b_v) ^ n := pow_le_pow_left₀ (add_nonneg ha_v hb_v)
              (by linarith [le_max_left a_v b_v, le_max_right a_v b_v]) n
          _ = (2 : ℝ) ^ n * max a_v b_v ^ n := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ n * (a_v ^ n + b_v ^ n) := mul_le_mul_of_nonneg_left (by
              by_cases hab : a_v ≤ b_v
              · rw [max_eq_right hab]; linarith [pow_nonneg ha_v n]
              · push Not at hab; rw [max_eq_left hab.le]; linarith [pow_nonneg hb_v n])
              (by positivity)
          _ = (2 : ℝ) ^ n * (a_v ^ n + if x ∈ S_k then K₀ ^ n else 0) := by
              congr 2; dsimp [b_v]; by_cases hxs : x ∈ S_k <;> simp [hxs, zero_pow hn.ne']
      calc ENNReal.ofReal (max (-(h x - τ)) 0 ^ n)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ n * ((f₀ x + 2 * τ) ^ n +
              if x ∈ S_k then K₀ ^ n else 0)) := ENNReal.ofReal_le_ofReal hpow
        _ = g_ub x := by
              dsimp [g_ub]
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
                (by
                  by_cases hxs : x ∈ S_k
                  · rw [ite_eq_left hxs]; exact pow_nonneg hK₀ n
                  · rw [ite_eq_right hxs])]
              by_cases hxS : x ∈ S_k
              · simp only [Set.indicator_of_mem hxS, ite_eq_left hxS]
              · simp only [Set.indicator_of_notMem hxS, ite_eq_right hxS, ENNReal.ofReal_zero]
    have habp := abp_pucci_semiconvex_ennreal hn hlam hll (by positivity : 0 < 1 / ε) hR'_pos
      hv_conv hv_cont hv_sub hv_bdy hx₀_R' hvx₀ hub
    have hR'_le : max (w x₀ - s - τ) 0 / (2 * R) ≤ (v x₀ - (s + τ)) / (2 * R') := by
      have hge := ksSupConv_ge hK_cpt hw_cont (subset_closure hx₀) (ε := ε)
      have h1 : max (w x₀ - s - τ) 0 ≤ v x₀ - (s + τ) :=
        max_le (by linarith) (sub_pos.mpr hvx₀).le
      exact (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right h1 (by positivity))
    have hlhs : ENNReal.ofReal ((n : ℝ) ^ n * (max (w x₀ - s - τ) 0 / (2 * R)) ^ n *
        unitBallVol n * lam ^ n) ≤
      ENNReal.ofReal ((n : ℝ) ^ n * ((v x₀ - (s + τ)) / (2 * R')) ^ n *
        unitBallVol n * lam ^ n) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow := pow_le_pow_left₀ (by positivity) hR'_le n
      have hω := unitBallVol_pos n
      have h1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg (Nat.cast_nonneg n) n)
      have h2 := mul_le_mul_of_nonneg_right h1 (unitBallVol_pos n).le
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hlam.le n)
    refine ⟨τ, hτ_pos, hτ_le, (hlhs.trans habp).trans ?_⟩
    have hsub_R : euclBall (0 : Fin n → ℝ) R' ⊆ euclBall 0 R :=
      fun x hx ↦ show euclNorm (x - 0) < R from (hx : euclNorm (x - 0) < R').trans (by linarith)
    have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal ((f₀ x + 2 * τ) ^ n))
        (volume.restrict (euclBall 0 R)) :=
      ((ENNReal.continuous_ofReal.comp_continuousOn
        (((hf₀_cont.add continuousOn_const).pow n))).mono subset_closure).aemeasurable
        (measurableSet_euclBall 0 R)
    calc ∫⁻ x in euclBall 0 R', g_ub x
        ≤ ∫⁻ x in euclBall 0 R, g_ub x := lintegral_mono_set hsub_R
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) *
            ∫⁻ x in euclBall 0 R, (ENNReal.ofReal ((f₀ x + 2 * τ) ^ n) +
              S_k.indicator (fun _ ↦ ENNReal.ofReal (K₀ ^ n)) x) :=
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) *
            ((∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τ) ^ n)) +
              ∫⁻ x in euclBall 0 R, S_k.indicator (fun _ ↦ ENNReal.ofReal (K₀ ^ n)) x) := by
            rw [lintegral_add_right' _ (measurable_const.indicator hSk_meas).aemeasurable]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) *
            ((∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τ) ^ n)) +
              ENNReal.ofReal (K₀ ^ n) * volume S_k) := by
            gcongr
            rw [lintegral_indicator hSk_meas, setLIntegral_const]
            exact mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) bot_le
  choose τs hτ_pos hτ_le hineq using hstep
  have hτ_lim : Tendsto τs atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ (hτ_pos k).le) hτ_le
  have hlhs_lim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ n * (max (w x₀ - s - τs k) 0 / (2 * R)) ^ n *
        unitBallVol n * lam ^ n)) atTop
      (𝓝 (ENNReal.ofReal ((n : ℝ) ^ n * ((w x₀ - s) / (2 * R)) ^ n *
        unitBallVol n * lam ^ n))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun k ↦ max (w x₀ - s - τs k) 0) atTop (𝓝 (max (w x₀ - s - 0) 0)) :=
      (tendsto_const_nhds.sub hτ_lim).max tendsto_const_nhds
    rw [sub_zero, max_eq_left hM_gap.le] at h1
    exact ((((h1.div_const (2 * R)).pow n).const_mul ((n : ℝ) ^ n)).mul_const
      (unitBallVol n)).mul_const (lam ^ n)
  let S_seq : ℕ → Set (Fin n → ℝ) := fun k ↦
    (K ∩ { x | s ≤ w x }) ∩ euclBall 0 (ρ + 1 / ((k : ℝ) + 1))
  have hS_anti : Antitone S_seq := fun i j hij x hx ↦
    ⟨hx.1, lt_of_lt_of_le hx.2 (by
      have h1 : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      have h2 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1) h1
      exact add_le_add_right h2 ρ)⟩
  have hS_meas : ∀ k, MeasurableSet (S_seq k) := fun k ↦
    ((hw_cont.preimage_isClosed_of_isClosed isClosed_closure (t := Ici s)
      isClosed_Ici).measurableSet).inter
      (measurableSet_euclBall 0 _)
  have hS_inter_vol : volume (⋂ k : ℕ, S_seq k) ≤ volume { x ∈ euclBall 0 ρ | s ≤ w x } := by
    have hsub : ⋂ k : ℕ, S_seq k ⊆
        { x ∈ euclBall 0 ρ | s ≤ w x } ∪ { x : Fin n → ℝ | euclNorm x = ρ } := by
      intro x hx
      have h0 : x ∈ K ∧ s ≤ w x := (Set.mem_iInter.mp hx 0).1
      have hle : euclNorm x ≤ ρ := by
        by_contra hgt; push Not at hgt
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (euclNorm x - ρ))
        have hlt : euclNorm x < ρ + 1 / ((k : ℝ) + 1) := by
          simpa [euclBall] using (Set.mem_iInter.mp hx k).2
        have : 1 / ((k : ℝ) + 1) < euclNorm x - ρ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hk; linarith
        linarith
      by_cases heq : euclNorm x = ρ
      · exact Or.inr heq
      · exact Or.inl ⟨show euclNorm (x - 0) < ρ by
          rw [sub_zero]; exact lt_of_le_of_ne hle heq, h0.2⟩
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [ks_volume_sphere_eq_zero hρ, add_zero]))
  have hS_lim : Tendsto (fun k ↦ volume (S_seq k)) atTop (𝓝 (volume (⋂ k : ℕ, S_seq k))) :=
    MeasureTheory.tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet)
      hS_anti ⟨0, ((measure_mono Set.inter_subset_right).trans_lt (volume_euclBall_lt_top _)).ne⟩
  -- Bound the integral of `(f₀ + 2 * τs k)^n` by uniform continuity on `[0, max M_f 0 + 2]`.
  set M_f' := max M_f 0
  have hf_ub : ∀ x ∈ K, f₀ x ≤ M_f' := fun x hx ↦ by
    have := hMf_bd x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀_nn x hx)] at this
    exact this.trans (le_max_left _ _)
  have hIf_lim : Tendsto (fun k : ℕ ↦
      ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n)) atTop
      (𝓝 (∫⁻ x in euclBall 0 R, ENNReal.ofReal (f₀ x ^ n))) := by
    have huc_pow : UniformContinuousOn (fun t : ℝ ↦ t ^ n) (Icc 0 (M_f' + 2)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pow n).continuousOn
    have hlim_r : Tendsto (fun k : ℕ ↦
        (∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n)).toReal) atTop
        (𝓝 (∫⁻ x in euclBall 0 R, ENNReal.ofReal (f₀ x ^ n)).toReal) := by
      rw [Metric.tendsto_atTop]; intro η hη
      have hω_pos : 0 < (volume (euclBall (0 : Fin n → ℝ) R)).toReal := by
        rw [volume_euclBall_toReal hR]; have := unitBallVol_pos n; positivity
      obtain ⟨δ, hδ_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc_pow
        (η / ((volume (euclBall (0 : Fin n → ℝ) R)).toReal + 1)) (by positivity)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hτ_lim) (min (δ / 2) 1) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hτk : τs k < min (δ / 2) 1 := by
        have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (hτ_pos k)] at this
      have hτk_le1 : τs k ≤ 1 := (hτk.le.trans (min_le_right _ _))
      have hτk_δ : 2 * τs k < δ := by linarith [hτk.trans_le (min_le_left _ _)]
      set ε_p := η / ((volume (euclBall (0 : Fin n → ℝ) R)).toReal + 1)
      have hpw_le : ∀ x ∈ euclBall 0 R,
          ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n) ≤
            ENNReal.ofReal (f₀ x ^ n) + ENNReal.ofReal ε_p := fun x hx ↦ by
        have hxK : x ∈ K := subset_closure hx
        have h1 : f₀ x ∈ Icc 0 (M_f' + 2) := ⟨hf₀_nn x hxK, by linarith [hf_ub x hxK]⟩
        have h2 : f₀ x + 2 * τs k ∈ Icc 0 (M_f' + 2) :=
          ⟨by linarith [hf₀_nn x hxK, hτ_pos k], by linarith [hf_ub x hxK]⟩
        have hd : dist (f₀ x + 2 * τs k) (f₀ x) < δ := by
          rw [Real.dist_eq, show f₀ x + 2 * τs k - f₀ x = 2 * τs k by ring,
            abs_of_pos (mul_pos two_pos (hτ_pos k))]
          exact hτk_δ
        have hm := hmod _ h2 _ h1 hd; rw [Real.dist_eq] at hm
        rw [← ENNReal.ofReal_add (pow_nonneg (hf₀_nn x hxK) n) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hm).2])
      have hmono_int : I_f ≤ ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n) :=
        lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono fun x hx ↦
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf₀_nn x (subset_closure hx))
            (by linarith [hτ_pos k]) n))
      have hub_int : ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n) ≤
          I_f + ENNReal.ofReal ε_p * volume (euclBall (0 : Fin n → ℝ) R) := by
        calc ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n)
            ≤ ∫⁻ x in euclBall 0 R, (ENNReal.ofReal (f₀ x ^ n) + ENNReal.ofReal ε_p) :=
              lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono hpw_le)
          _ = I_f + ∫⁻ _x in euclBall 0 R, ENNReal.ofReal ε_p :=
              lintegral_add_right _ measurable_const
          _ = I_f + ENNReal.ofReal ε_p * volume (euclBall (0 : Fin n → ℝ) R) := by
              rw [setLIntegral_const]
      have hfin_k : (∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n)) ≠ ⊤ :=
        (hub_int.trans_lt (ENNReal.add_lt_top.mpr ⟨hIf_fin.lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R)⟩)).ne
      have hlo_r := ENNReal.toReal_mono hfin_k hmono_int
      have hhi_r := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hIf_fin,
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R)).ne⟩) hub_int
      rw [ENNReal.toReal_add hIf_fin
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R)).ne,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hhi_r
      have hsmall : ε_p * (volume (euclBall (0 : Fin n → ℝ) R)).toReal < η := by
        dsimp [ε_p]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [hη]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hfin_all : ∀ k, (∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n)) ≠ ⊤ :=
      fun k ↦ by
        have h1 : ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n) ≤
            ∫⁻ _x in euclBall 0 R, ENNReal.ofReal ((M_f' + 2 * τs k) ^ n) :=
          lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono fun x hx ↦
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
              (by linarith [hf₀_nn x (subset_closure hx), hτ_pos k])
              (by linarith [hf_ub x (subset_closure hx)]) n))
        rw [setLIntegral_const] at h1
        exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R))).ne
    have := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_r)
    have heq_f : ∀ k, ENNReal.ofReal
        (∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n)).toReal =
        ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n) :=
      fun k ↦ ENNReal.ofReal_toReal (hfin_all k)
    have hof : ENNReal.ofReal
        (∫⁻ x in euclBall 0 R, ENNReal.ofReal (f₀ x ^ n)).toReal =
        ∫⁻ x in euclBall 0 R, ENNReal.ofReal (f₀ x ^ n) :=
      ENNReal.ofReal_toReal hIf_fin
    simpa [Function.comp_def, heq_f, hof] using this
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ n) *
        ((∫⁻ x in euclBall 0 R, ENNReal.ofReal ((f₀ x + 2 * τs k) ^ n)) +
          ENNReal.ofReal (K₀ ^ n) * volume (S_seq k))) atTop
      (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ n) *
        ((∫⁻ x in euclBall 0 R, ENNReal.ofReal (f₀ x ^ n)) +
          ENNReal.ofReal (K₀ ^ n) * volume (⋂ k : ℕ, S_seq k)))) :=
    ENNReal.Tendsto.const_mul
      (hIf_lim.add (ENNReal.Tendsto.const_mul hS_lim (Or.inr ENNReal.ofReal_ne_top)))
      (Or.inr ENNReal.ofReal_ne_top)
  exact (le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hineq)).trans
    (by gcongr)

/-- **Viscosity Alexandrov–Bakelman–Pucci (ABP) Maximum Principle (Caffarelli–Cabré Thm. 3.2):**
for ANY `n ≥ 1`, `0 < lam ≤ Lam`, `R > 0`, continuous `w, h` on `closure (euclBall 0 R)` with
`IsPucciViscSub lam Lam (euclBall 0 R) w h` and `w ≤ s` on `frontier (euclBall 0 R)`:
**`w x₀ ≤ s + (2 R / (n * ω_n^(1/n) * lam)) * (∫⁻_{B_R} ofReal (max (-h) 0 ^ n)).toReal^(1/n)`!**
Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Theorem 3.2 (ABP maximum principle for viscosity subsolutions)"]
theorem abp_maximum_principle_pucci_visc (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {w h : (Fin n → ℝ) → ℝ} {s : ℝ} {x₀ : Fin n → ℝ}
    (hw_cont : ContinuousOn w (closure (euclBall 0 R)))
    (hh_cont : ContinuousOn h (closure (euclBall 0 R)))
    (hsub : IsPucciViscSub lam Lam (euclBall 0 R) w h)
    (hbdy : ∀ y ∈ frontier (euclBall 0 R), w y ≤ s)
    (hx₀ : x₀ ∈ euclBall 0 R) :
    w x₀ ≤ s + (2 * R / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam)) *
      (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (-h x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) := by
  by_cases hle : w x₀ ≤ s
  · have hnn : 0 ≤ (2 * R / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam)) *
        (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (-h x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) := by
      have := unitBallVol_pos n; positivity
    linarith
  push Not at hle
  set K : Set (Fin n → ℝ) := closure (euclBall 0 R)
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclNorm x).trans (closure_minimal
        (fun z hz ↦ (by simpa [euclBall] using hz : euclNorm z < R).le)
        (isClosed_le continuous_euclNorm continuous_const) hx)
  set I_h := ∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (-h x) 0 ^ n)
  obtain ⟨M_h, hMh_bd⟩ := hK_cpt.exists_bound_of_continuousOn hh_cont
  have hIh_fin : I_h ≠ ⊤ := by
    have h1 : I_h ≤ ∫⁻ _x in euclBall 0 R, ENNReal.ofReal (max M_h 0 ^ n) :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ n)
        have := hMh_bd x (subset_closure hx); rw [Real.norm_eq_abs] at this
        exact max_le ((neg_le_abs _).trans (this.trans (le_max_left _ _))) (le_max_right _ _))
    rw [setLIntegral_const] at h1
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R))).ne
  have h2R_enn : ∀ τ : ℝ, 0 < τ → τ < w x₀ - s →
      ENNReal.ofReal ((n : ℝ) ^ n * ((w x₀ - s - τ) / (2 * R)) ^ n * unitBallVol n * lam ^ n) ≤
        ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τ) ^ n) := by
    intro τ hτ hτ_lt
    have hK_ne : K.Nonempty := ⟨x₀, subset_closure hx₀⟩
    have hcl_sub : K ⊆ { x : Fin n → ℝ | euclNorm x ≤ R } :=
      closure_minimal (fun x hx ↦ (by simpa [euclBall] using hx : euclNorm x < R).le)
        (isClosed_le continuous_euclNorm continuous_const)
    obtain ⟨M_w, hMw_bd⟩ := hK_cpt.exists_bound_of_continuousOn hw_cont
    set M := max M_w 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hw_abs : ∀ y ∈ K, |w y| ≤ M := fun y hy ↦ by
      have := hMw_bd y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    obtain ⟨δ₁, hδ₁, hw_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_cpt.uniformContinuousOn_of_continuous hw_cont) τ hτ
    obtain ⟨δ₂, hδ₂, hh_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_cpt.uniformContinuousOn_of_continuous hh_cont) τ hτ
    have hx₀_lt : euclNorm x₀ < R := by simpa [euclBall] using hx₀
    set δ := min (min δ₁ δ₂) ((R - euclNorm x₀) / 2) / 4
    have hδ_pos : 0 < δ := by have := sub_pos.mpr hx₀_lt; positivity
    have hδ_lt_R : δ < R := by
      have : δ ≤ (R - euclNorm x₀) / 8 := by
        calc δ ≤ ((R - euclNorm x₀) / 2) / 4 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          _ = (R - euclNorm x₀) / 8 := by ring
      linarith [euclNorm_nonneg x₀]
    set ε := δ ^ 2 / (4 * M)
    have hε_pos : 0 < ε := by positivity
    set v := ksSupConv K w ε
    have hdisp : ∀ x ∈ K, ∀ y ∈ K, v x = w y - euclSq (x - y) / (2 * ε) → euclNorm (x - y) ≤ δ :=
      fun x hx y hy heq ↦ by
        have hge := ksSupConv_ge hK_cpt hw_cont hx (ε := ε)
        have hsq : euclSq (x - y) ≤ 4 * ε * M := by
          have h1 : euclSq (x - y) / (2 * ε) ≤ w y - w x := by linarith
          have h2 : w y - w x ≤ 2 * M := by
            linarith [(abs_le.mp (hw_abs y hy)).2, (abs_le.mp (hw_abs x hx)).1]
          have := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp (h1.trans h2); linarith
        have hsq' : euclSq (x - y) ≤ δ ^ 2 := by
          dsimp [ε] at hsq; have : 4 * (δ ^ 2 / (4 * M)) * M = δ ^ 2 := by field_simp [hM_pos.ne']
          linarith
        exact (Real.sqrt_le_sqrt hsq').trans_eq (Real.sqrt_sq hδ_pos.le)
    obtain ⟨hv_conv, hv_cont⟩ :=
      ksSupConv_semiconvex_and_cont hK_cpt hK_ne hε_pos hR.le hcl_sub hw_cont
    set R' := R - δ
    have hR'_pos : 0 < R' := sub_pos.mpr hδ_lt_R
    have hx₀_R' : x₀ ∈ euclBall 0 R' := by
      change euclNorm (x₀ - 0) < R - δ; rw [sub_zero]
      have : δ ≤ (R - euclNorm x₀) / 8 := by
        calc δ ≤ ((R - euclNorm x₀) / 2) / 4 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          _ = (R - euclNorm x₀) / 8 := by ring
      linarith [sub_pos.mpr hx₀_lt]
    have hv_bdy : ∀ x ∈ frontier (euclBall 0 R'), v x ≤ s + τ := fun x hx ↦ by
      have hcl_R' : euclNorm x ≤ R' :=
        closure_minimal (fun z hz ↦ (by simpa [euclBall] using hz : euclNorm z < R').le)
          (isClosed_le continuous_euclNorm continuous_const) hx.1
      have heq_R' : euclNorm x = R' := le_antisymm hcl_R' (by
        by_contra hlt; push Not at hlt
        exact hx.2 (by rw [(isOpen_euclBall 0 R').interior_eq]; simpa [euclBall] using hlt))
      have hx_K : x ∈ K :=
        subset_closure (by change euclNorm (x - 0) < R; rw [sub_zero, heq_R']; linarith)
      obtain ⟨y, hy_K, hvy⟩ := ksSupConv_exists_max hK_cpt hK_ne hw_cont x
      have hxy := hdisp x hx_K y hy_K hvy
      set b := (R / R') • x
      have hb_norm : euclNorm b = R := by
        dsimp [b]; rw [ks_euclNorm_smul, abs_of_pos (div_pos hR hR'_pos), heq_R',
          div_mul_cancel₀ R hR'_pos.ne']
      have hb_fr : b ∈ frontier (euclBall 0 R) := by
        refine ⟨?_, fun hbi ↦ ?_⟩
        · have hlim : Tendsto (fun j : ℕ ↦ ((1 - 1 / ((j : ℝ) + 2))) • b) atTop (𝓝 b) := by
            have h1 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub
              (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                  change 1 / (((j + 1 : ℕ) : ℝ) + 1) = 1 / ((j : ℝ) + 2); push_cast; ring)
            simpa using h1.smul_const b
          refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ ?_)
          change euclNorm (((1 - 1 / ((j : ℝ) + 2)) • b) - 0) < R; rw [sub_zero]
          have hle1 : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
          rw [ks_euclNorm_smul, abs_of_pos (by linarith), hb_norm]
          nlinarith [show (0 : ℝ) < 1 / ((j : ℝ) + 2) by positivity]
        · rw [(isOpen_euclBall 0 R).interior_eq] at hbi
          change euclNorm (b - 0) < R at hbi; rw [sub_zero, hb_norm] at hbi; exact lt_irrefl _ hbi
      have hxb : euclNorm (x - b) = δ := by
        have h : x - b = (-(δ / R')) • x := by
          dsimp [b]; funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hR_eq : R = R' + δ := by dsimp [R']; ring
          rw [hR_eq]; field_simp [hR'_pos.ne']; ring
        rw [h, ks_euclNorm_smul, abs_neg, abs_of_pos (div_pos hδ_pos hR'_pos), heq_R',
          div_mul_cancel₀ δ hR'_pos.ne']
      have hyb : dist y b < δ₁ := by
        rw [dist_eq_norm]
        have h1 : euclNorm (y - b) ≤ 2 * δ := by
          calc euclNorm (y - b) ≤ euclNorm (y - x) + euclNorm (x - b) := ks_euclNorm_sub_le y x b
            _ = euclNorm (x - y) + euclNorm (x - b) := by
                rw [show y - x = -(x - y) by abel, ks_euclNorm_neg]
            _ ≤ 2 * δ := by linarith
        have h2δ : 2 * δ < δ₁ := by
          have : δ ≤ δ₁ / 4 := div_le_div_of_nonneg_right
            ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
          linarith
        exact ((norm_le_euclNorm _).trans h1).trans_lt h2δ
      have hw_c := hw_mod y hy_K b hb_fr.1 hyb; rw [Real.dist_eq] at hw_c
      have : 0 ≤ euclSq (x - y) / (2 * ε) := div_nonneg (euclSq_nonneg _) (by positivity)
      linarith [(abs_lt.mp hw_c).2, hbdy b hb_fr]
    have hv_sub : IsPucciViscSub lam Lam (euclBall 0 R') v (fun x ↦ h x - τ) :=
      fun x hx p H hH hjet ↦ by
        have hx_lt : euclNorm x < R - δ := by simpa [euclBall, R'] using hx
        have hx_K : x ∈ K :=
          subset_closure (by change euclNorm (x - 0) < R; rw [sub_zero]; linarith)
        obtain ⟨y, hy_K, hvy⟩ := ksSupConv_exists_max hK_cpt hK_ne hw_cont x
        have hxy := hdisp x hx_K y hy_K hvy
        have hy_Ω : y ∈ euclBall 0 R := by
          change euclNorm (y - 0) < R; rw [sub_zero]
          have h1 := ks_euclNorm_add_le x (y - x)
          rw [show x + (y - x) = y by abel, show y - x = -(x - y) by abel, ks_euclNorm_neg] at h1
          linarith
        have hw_jet : memSuperjet2 w y p H := by
          refine ⟨hH, fun η hη ↦ ?_⟩
          have hlim : Tendsto (fun z : Fin n → ℝ ↦ x + (z - y)) (𝓝 y) (𝓝 x) := by
            have hc : Continuous (fun z : Fin n → ℝ ↦ x + (z - y)) := by fun_prop
            simpa using (hc.continuousAt (x := y)).tendsto
          filter_upwards [hlim.eventually (hjet.2 η hη),
            (isOpen_euclBall 0 R).mem_nhds hy_Ω] with z hz hz_Ω
          rw [show x + (z - y) - x = z - y by abel] at hz
          have hc : ContinuousOn (fun t ↦ w t - euclSq (x + (z - y) - t) / (2 * ε)) K :=
            hw_cont.sub (by unfold euclSq dotProduct; fun_prop : Continuous _).continuousOn
          have hge :=
            le_csSup (hK_cpt.image_of_continuousOn hc).bddAbove ⟨z, subset_closure hz_Ω, rfl⟩
          dsimp only at hge
          rw [show x + (z - y) - z = x - y by abel] at hge
          have hvy' : v x = w y - euclSq (x - y) / (2 * ε) := hvy
          have hge' : w z - euclSq (x - y) / (2 * ε) ≤ v (x + (z - y)) := hge
          linarith
        have h0 := hsub y hy_Ω p H hH hw_jet
        have h2δ : δ < δ₂ := by
          have hle : δ ≤ δ₂ / 4 := div_le_div_of_nonneg_right
            ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
          linarith [hδ₂]
        have hh_c := hh_mod x hx_K y hy_K (by
          rw [dist_eq_norm]; exact ((norm_le_euclNorm _).trans hxy).trans_lt h2δ)
        rw [Real.dist_eq] at hh_c; linarith [(abs_lt.mp hh_c).2]
    have hvx₀ : s + τ < v x₀ := by
      have := ksSupConv_ge hK_cpt hw_cont (subset_closure hx₀) (ε := ε); linarith
    have habp := abp_pucci_semiconvex_ennreal hn hlam hll (by positivity : 0 < 1 / ε) hR'_pos
      hv_conv hv_cont hv_sub hv_bdy hx₀_R' hvx₀
      (g_ub := fun x ↦ ENNReal.ofReal ((max (-h x) 0 + τ) ^ n))
      (fun x _ _ ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [le_max_left (-h x) 0]) (by linarith [le_max_right (-h x) 0])) n))
    have hR'_le : (w x₀ - s - τ) / (2 * R) ≤ (v x₀ - (s + τ)) / (2 * R') := by
      have := ksSupConv_ge hK_cpt hw_cont (subset_closure hx₀) (ε := ε)
      exact (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    calc ENNReal.ofReal ((n : ℝ) ^ n * ((w x₀ - s - τ) / (2 * R)) ^ n * unitBallVol n * lam ^ n)
        ≤ ENNReal.ofReal ((n : ℝ) ^ n * ((v x₀ - (s + τ)) / (2 * R')) ^ n *
            unitBallVol n * lam ^ n) := ENNReal.ofReal_le_ofReal (by
              have hpow := pow_le_pow_left₀ (by positivity) hR'_le n
              have h1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg (Nat.cast_nonneg n) n)
              have h2 := mul_le_mul_of_nonneg_right h1 (unitBallVol_pos n).le
              exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hlam.le n))
      _ ≤ ∫⁻ x in euclBall 0 R', ENNReal.ofReal ((max (-h x) 0 + τ) ^ n) := habp
      _ ≤ ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τ) ^ n) :=
            lintegral_mono_set fun x hx ↦ show euclNorm (x - 0) < R from
              (hx : euclNorm (x - 0) < R').trans (by linarith)
  set τseq : ℕ → ℝ := fun k ↦ min (1 / ((k : ℝ) + 1)) ((w x₀ - s) / 2)
  have hτ_pos : ∀ k, 0 < τseq k := fun k ↦ lt_min (by positivity) (by positivity)
  have hτ_lt : ∀ k, τseq k < w x₀ - s := fun k ↦ lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hτ_lim : Tendsto τseq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun k ↦ (hτ_pos k).le)
      (fun k ↦ min_le_left _ _)
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τseq k) ^ n)) atTop (𝓝 I_h) := by
    have huc_p : UniformContinuousOn (fun t : ℝ ↦ t ^ n) (Icc 0 (max M_h 0 + (w x₀ - s))) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pow n).continuousOn
    have hlim_r : Tendsto (fun k : ℕ ↦
        (∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τseq k) ^ n)).toReal)
        atTop (𝓝 I_h.toReal) := by
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨δ, hδ_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc_p
        (η / ((volume (euclBall (0 : Fin n → ℝ) R)).toReal + 1)) (by positivity)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hτ_lim δ hδ_pos
      refine ⟨N, fun k hk ↦ ?_⟩
      have hτk : τseq k < δ := by
        have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (hτ_pos k)] at this
      set ε_p := η / ((volume (euclBall (0 : Fin n → ℝ) R)).toReal + 1)
      have hub : ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τseq k) ^ n) ≤
          I_h + ENNReal.ofReal ε_p * volume (euclBall (0 : Fin n → ℝ) R) := by
        calc ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τseq k) ^ n)
            ≤ ∫⁻ x in euclBall 0 R, (ENNReal.ofReal (max (-h x) 0 ^ n) + ENNReal.ofReal ε_p) :=
              lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono fun x hx ↦ by
                have hbm : max (-h x) 0 ≤ max M_h 0 := by
                  have := hMh_bd x (subset_closure hx); rw [Real.norm_eq_abs] at this
                  exact max_le ((neg_le_abs _).trans (this.trans (le_max_left _ _)))
                    (le_max_right _ _)
                have hm := hmod (max (-h x) 0 + τseq k)
                  ⟨by linarith [le_max_right (-h x) 0, hτ_pos k], by linarith [hτ_lt k]⟩
                  (max (-h x) 0) ⟨le_max_right _ _, by linarith⟩
                  (by rw [Real.dist_eq, show max (-h x) 0 + τseq k - max (-h x) 0 = τseq k by ring,
                        abs_of_pos (hτ_pos k)]; exact hτk)
                rw [Real.dist_eq] at hm
                rw [← ENNReal.ofReal_add (pow_nonneg (le_max_right _ _) n) (by positivity)]
                exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hm).2]))
          _ = I_h + ENNReal.ofReal ε_p * volume (euclBall (0 : Fin n → ℝ) R) := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      have hlo : I_h ≤ ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τseq k) ^ n) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (le_max_right _ _) (by linarith [hτ_pos k]) n)
      have hfin_k := (hub.trans_lt (ENNReal.add_lt_top.mpr ⟨hIh_fin.lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R)⟩)).ne
      have hlo_r := ENNReal.toReal_mono hfin_k hlo
      have hhi_r := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hIh_fin,
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R)).ne⟩) hub
      rw [ENNReal.toReal_add hIh_fin
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R)).ne,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hhi_r
      have hsmall : ε_p * (volume (euclBall (0 : Fin n → ℝ) R)).toReal < η := by
        dsimp [ε_p]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hη]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hfin_all : ∀ k, (∫⁻ x in euclBall 0 R,
        ENNReal.ofReal ((max (-h x) 0 + τseq k) ^ n)) ≠ ⊤ := fun k ↦ by
      have h1 : ∫⁻ x in euclBall 0 R, ENNReal.ofReal ((max (-h x) 0 + τseq k) ^ n) ≤
          ∫⁻ _x in euclBall 0 R, ENNReal.ofReal ((max M_h 0 + (w x₀ - s)) ^ n) :=
        lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono fun x hx ↦ by
          have := hMh_bd x (subset_closure hx); rw [Real.norm_eq_abs] at this
          have hbm : max (-h x) 0 ≤ max M_h 0 :=
            max_le ((neg_le_abs _).trans (this.trans (le_max_left _ _))) (le_max_right _ _)
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
            (by linarith [le_max_right (-h x) 0, hτ_pos k]) (by linarith [hτ_lt k]) n))
      rw [setLIntegral_const] at h1
      exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R))).ne
    simpa [Function.comp_def, fun k ↦ ENNReal.ofReal_toReal (hfin_all k),
      ENNReal.ofReal_toReal hIh_fin] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_r
  have hlim_lhs : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ n * ((w x₀ - s - τseq k) / (2 * R)) ^ n *
        unitBallVol n * lam ^ n)) atTop
      (𝓝 (ENNReal.ofReal ((n : ℝ) ^ n * ((w x₀ - s) / (2 * R)) ^ n *
        unitBallVol n * lam ^ n))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 := (((tendsto_const_nhds (x := w x₀ - s)).sub hτ_lim).div_const (2 * R)).pow n
    rw [sub_zero] at h1
    exact ((h1.const_mul ((n : ℝ) ^ n)).mul_const (unitBallVol n)).mul_const (lam ^ n)
  have henn := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.Eventually.of_forall fun k ↦ h2R_enn (τseq k) (hτ_pos k) (hτ_lt k))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hω_pos : 0 < unitBallVol n := unitBallVol_pos n
  have hpow_le :
      (n : ℝ) ^ n * ((w x₀ - s) / (2 * R)) ^ n * unitBallVol n * lam ^ n ≤ I_h.toReal := by
    have htr := ENNReal.toReal_mono hIh_fin henn
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hroot := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hlhs_r : ((n : ℝ) ^ n * ((w x₀ - s) / (2 * R)) ^ n * unitBallVol n * lam ^ n) ^
      (1 / (n : ℝ)) = (n : ℝ) * ((w x₀ - s) / (2 * R)) * unitBallVol n ^ (1 / (n : ℝ)) * lam := by
    have h1 : (n : ℝ) ^ n * ((w x₀ - s) / (2 * R)) ^ n * unitBallVol n * lam ^ n =
        ((n : ℝ) * ((w x₀ - s) / (2 * R)) * lam) ^ n * unitBallVol n := by
      rw [mul_pow, mul_pow]; ring
    rw [h1, Real.mul_rpow (pow_nonneg (by positivity) n) hω_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]; ring
  rw [hlhs_r] at hroot
  have hm := mul_le_mul_of_nonneg_left hroot
    (by positivity : 0 ≤ 2 * R / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam))
  have hcancel : 2 * R / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam) *
      ((n : ℝ) * ((w x₀ - s) / (2 * R)) * unitBallVol n ^ (1 / (n : ℝ)) * lam) = w x₀ - s := by
    field_simp [hR.ne', hn_pos.ne', hlam.ne', (Real.rpow_pos_of_pos hω_pos _).ne']
  linarith

end ViscosityPucciAndABP

/-! ## Section 4: Viscosity Krylov–Safonov Weak Harnack & Interior `C^{0,α}` Hölder Regularity -/

section ViscosityWeakHarnackAndHolder

variable {n : ℕ}

/-- **Viscosity Core-Barrier Growth Lemma on `euclBall 0 R`:**
reuses `coreBarrier` + `trace_coreBarrierHess_bounds` + `exists_matrix_eq_pucciMinus` +
`abp_maximum_principle_pucci_visc_contact` — ZERO `C²` hypothesis on `u`! -/
theorem core_barrier_growth_ball_visc (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {u f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hcont : ContinuousOn u (closure (euclBall 0 R)))
    (hf_cont : ContinuousOn f (closure (euclBall 0 R)))
    (hsuper : IsPucciViscSuper lam Lam (euclBall 0 R) u f)
    (hu_nn : ∀ x ∈ closure (euclBall 0 R), 0 ≤ u x)
    (hx₀ : x₀ ∈ euclBall 0 (R / 2)) (hux₀ : u x₀ ≤ 1)
    (hf_small : (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R)) :
    ENNReal.ofReal ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
        R ^ n * unitBallVol n) ≤
      volume { x ∈ euclBall 0 (R / (16 * Real.sqrt (n : ℝ))) | u x ≤ ksGrowthM n lam Lam } := by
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
  have hΩ_open : IsOpen Ω := isOpen_euclBall 0 R
  have hcl_sub : closure Ω ⊆ { x : Fin n → ℝ | euclNorm x ≤ R } :=
    closure_minimal (fun x hx ↦ (by simpa [Ω, euclBall] using hx : euclNorm x < R).le)
      (isClosed_le continuous_euclNorm continuous_const)
  have hK : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_euclNorm x).trans (hcl_sub hx)
  set w : (Fin n → ℝ) → ℝ := fun x ↦ -u x + M_s * coreBarrier q s₀ R x
  let pm : (Fin n → ℝ) → ℝ := fun x ↦
    pucciMinus lam Lam (ks_isHermitian_of_isSymm (coreBarrierHess_isSymm q s₀ R x))
  set h : (Fin n → ℝ) → ℝ := fun x ↦ -f x + M_s * pm x
  have hφ_cont : Continuous (coreBarrier (n := n) q s₀ R) :=
    (continuous_coreBarrierProfile q hs₀_pos).comp (by unfold euclSq dotProduct; fun_prop)
  have hpm_cont : Continuous pm := by
    have hH_cont : Continuous (coreBarrierHess (n := n) q s₀ R) := by
      have hp1 : Continuous (fun x : Fin n → ℝ ↦
          coreBarrierProfile' q s₀ (euclSq x / R ^ 2)) :=
        (continuous_coreBarrierProfile' q hs₀_pos).comp (by unfold euclSq dotProduct; fun_prop)
      have hp2 : Continuous (fun x : Fin n → ℝ ↦
          coreBarrierProfile'' q s₀ (euclSq x / R ^ 2)) :=
        (continuous_coreBarrierProfile'' q hs₀_pos).comp (by unfold euclSq dotProduct; fun_prop)
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun x : Fin n → ℝ ↦
        (2 / R ^ 2) * (coreBarrierProfile' q s₀ (euclSq x / R ^ 2) *
          (1 : Matrix (Fin n) (Fin n) ℝ) i j +
          (2 * coreBarrierProfile'' q s₀ (euclSq x / R ^ 2) / R ^ 2) * (x i * x j))
      fun_prop
    exact continuous_pucciMinus_comp hlam hll (coreBarrierHess_isSymm q s₀ R) hH_cont
  have hw_cont : ContinuousOn w (closure Ω) :=
    hcont.neg.add (continuous_const.mul hφ_cont).continuousOn
  have hh_cont : ContinuousOn h (closure Ω) :=
    hf_cont.neg.add (continuous_const.mul hpm_cont).continuousOn
  have hw_sub : IsPucciViscSub lam Lam Ω w h := by
    have h1 := hsuper.neg_sub hll
    have h2 := h1.add_c2 hll (φ := fun x ↦ M_s * coreBarrier q s₀ R x)
      (gφ := fun x ↦ M_s • coreBarrierGrad q s₀ R x)
      (Hφ := fun x ↦ M_s • coreBarrierHess q s₀ R x)
      (fun x _ ↦ (hasFDerivAt_coreBarrier q hs₀_pos x).const_mul M_s |>.congr_fderiv
        (by ext v; simp [dotCLM_apply, smul_dotProduct]))
      (fun x ↦ (coreBarrierHess_isSymm q s₀ R x).smul M_s)
      (fun x _ ↦ (hasFDerivAt_coreBarrierGrad q hs₀_pos x).const_smul M_s |>.congr_fderiv
        (by ext v i; simp))
      hΩ_open
    intro x hx p H hH hjet
    have h0 := h2 x hx p H hH hjet
    have hhom : pucciMinus lam Lam
        (ks_isHermitian_of_isSymm ((coreBarrierHess_isSymm q s₀ R x).smul M_s)) =
        M_s * pm x := by
      obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll
        (ks_isHermitian_of_isSymm (coreBarrierHess_isSymm q s₀ R x))
      have hle1 : pucciMinus lam Lam
          (ks_isHermitian_of_isSymm ((coreBarrierHess_isSymm q s₀ R x).smul M_s)) ≤ M_s * pm x := by
        have := (pucciMinus_le_trace_le_pucciPlus
          (ks_isHermitian_of_isSymm ((coreBarrierHess_isSymm q s₀ R x).smul M_s)) hlo hhi).1
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr] at this; exact this
      have hge1 : M_s * pm x ≤ pucciMinus lam Lam
          (ks_isHermitian_of_isSymm ((coreBarrierHess_isSymm q s₀ R x).smul M_s)) := by
        obtain ⟨B, hBlo, hBhi, hBtr⟩ := exists_matrix_eq_pucciMinus hll
          (ks_isHermitian_of_isSymm ((coreBarrierHess_isSymm q s₀ R x).smul M_s))
        rw [← hBtr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (pucciMinus_le_trace_le_pucciPlus
            (ks_isHermitian_of_isSymm (coreBarrierHess_isSymm q s₀ R x)) hBlo hBhi).1 hMs_pos.le
      exact le_antisymm hle1 hge1
    dsimp only [Pi.neg_apply] at h0; rw [hhom] at h0; exact h0
  have hanti := coreBarrierProfile_antitone hq_pos hs₀_pos
  have hbdy : ∀ y ∈ frontier Ω, w y ≤ 0 := fun y hy ↦ by
    have heq : euclNorm y = R := le_antisymm (hcl_sub hy.1) (by
      by_contra hlt; push Not at hlt
      exact hy.2 (by rw [hΩ_open.interior_eq]; simpa [Ω, euclBall] using hlt))
    have hφ0 : coreBarrier q s₀ R y = 0 := by
      dsimp [coreBarrier]; rw [← euclNorm_sq, heq, div_self (sq_pos_of_pos hR).ne']
      simp [coreBarrierProfile, show ¬ (1 : ℝ) ≤ s₀ by linarith]
    dsimp [w]; rw [hφ0, mul_zero, add_zero]; linarith [hu_nn y hy.1]
  have hx₀_Ω : x₀ ∈ Ω := by
    have hlt : euclNorm x₀ < R / 2 := by simpa [euclBall] using hx₀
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
  have hbound : ∀ x ∈ closure Ω,
      max (-h x) 0 ≤ max (f x) 0 + (if euclNorm x < ρ then K_s / R ^ 2 else 0) := by
    intro x _
    obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll
      (ks_isHermitian_of_isSymm (coreBarrierHess_isSymm q s₀ R x))
    have htb := trace_coreBarrierHess_bounds hlam hll (le_max_right _ _) hq_pos hs₀_pos hR
      hlo hhi x
    have hpm_eq : pm x = Matrix.trace (A * coreBarrierHess q s₀ R x) := htr.symm
    by_cases hh : euclNorm x < ρ
    · rw [ite_eq_left hh]
      have hsq : euclSq x ≤ s₀ * R ^ 2 := by
        rw [← euclNorm_sq, ← hρ_sq]; nlinarith [euclNorm_nonneg x]
      have hm := mul_le_mul_of_nonneg_left (htb.2 hsq) hMs_pos.le
      have heq' : M_s * (-(2 * q * (q + 2) * s₀ ^ (-q - 1) * Lam * (n : ℝ) / R ^ 2)) =
          -(K_s / R ^ 2) := by dsimp [K_s, ksHessConst]; ring
      have hm' : -(K_s / R ^ 2) ≤ M_s * Matrix.trace (A * coreBarrierHess q s₀ R x) :=
        heq'.symm.le.trans hm
      have hpm_le : M_s * pm x ≥ -(K_s / R ^ 2) := by rw [hpm_eq]; exact hm'
      exact max_le (by dsimp [h]; linarith [le_max_left (f x) 0, hpm_le])
        (add_nonneg (le_max_right _ _) (by positivity))
    · rw [ite_eq_right hh, add_zero]
      have hge_sq : s₀ * R ^ 2 ≤ euclSq x := by
        push Not at hh; rw [← hρ_sq, ← euclNorm_sq]; nlinarith [hρ_pos]
      have hm : 0 ≤ M_s * pm x := by rw [hpm_eq]; exact mul_nonneg hMs_pos.le (htb.1 hge_sq)
      exact max_le (by dsimp [h]; linarith [le_max_left (f x) 0]) (le_max_right _ _)
  have habp := abp_maximum_principle_pucci_visc_contact hn hlam hll hR hw_cont hh_cont hw_sub
    hbdy hx₀_Ω (by linarith : (0 : ℝ) < w x₀) (hf_cont.sup continuousOn_const)
    (fun x _ ↦ le_max_right _ _) hρ_pos (by positivity : 0 ≤ K_s / R ^ 2) hbound
  -- Same exact volume extraction algebra as `core_barrier_growth_ball`!
  have hS_sub : { x ∈ euclBall 0 ρ | 0 ≤ w x } ⊆ { x ∈ euclBall 0 ρ | u x ≤ M_b } := by
    rintro x ⟨hxρ, hwx⟩
    refine ⟨hxρ, ?_⟩
    have hφ_le : coreBarrier q s₀ R x ≤ coreBarrierProfile q s₀ 0 :=
      hanti (div_nonneg (euclSq_nonneg x) (sq_nonneg R))
    have h1 : u x ≤ M_s * coreBarrierProfile q s₀ 0 := by
      dsimp [w] at hwx; nlinarith [hMs_pos, hφ_le]
    exact h1.trans (le_max_right _ _)
  have hvol_le : volume { x ∈ euclBall 0 ρ | 0 ≤ w x } ≤
      volume { x ∈ euclBall 0 ρ | u x ≤ M_b } := measure_mono hS_sub
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ)) n
  have hlam_pow : 0 < lam ^ n := pow_pos hlam n
  have h2_pow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hlhs_le : ENNReal.ofReal ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n * lam ^ n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) *
        ((∫⁻ x in Ω, ENNReal.ofReal (max (f x) 0 ^ n)) +
          ENNReal.ofReal ((K_s / R ^ 2) ^ n) * volume { x ∈ euclBall 0 ρ | u x ≤ M_b }) := by
    have hsub_le : (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (f x) 0 ^ n)) +
        ENNReal.ofReal ((K_s / R ^ 2) ^ n) * volume { x ∈ euclBall 0 ρ | 0 ≤ w x } ≤
        (∫⁻ x in Ω, ENNReal.ofReal (max (f x) 0 ^ n)) +
        ENNReal.ofReal ((K_s / R ^ 2) ^ n) * volume { x ∈ euclBall 0 ρ | u x ≤ M_b } :=
      by gcongr
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (habp.trans (mul_le_mul_of_nonneg_left hsub_le bot_le))
    have hpow := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hwx₀ (by positivity : 0 ≤ 2 * R)) n
    have hω := unitBallVol_pos n
    have h1 := mul_le_mul_of_nonneg_left hpow hn_pow_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 hω.le
    have h3 := mul_le_mul_of_nonneg_right h2 hlam_pow.le
    simpa [sub_zero] using h3
  set I_f := ∫⁻ x in Ω, ENNReal.ofReal (max (f x) 0 ^ n)
  obtain ⟨M_f, hMf_bd⟩ := hK.exists_bound_of_continuousOn hf_cont
  have hIf_fin : I_f ≠ ⊤ := by
    have h1 : I_f ≤ ∫⁻ _x in Ω, ENNReal.ofReal (max M_f 0 ^ n) :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall 0 R)).mono fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ n)
        have := hMf_bd x (subset_closure hx); rw [Real.norm_eq_abs] at this
        exact max_le ((le_abs_self _).trans (this.trans (le_max_left _ _))) (le_max_right _ _))
    rw [setLIntegral_const] at h1
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R))).ne
  have hV_fin : volume { x ∈ euclBall 0 ρ | u x ≤ M_b } ≠ ⊤ :=
    ((measure_mono fun _ hx ↦ hx.1).trans_lt (volume_euclBall_lt_top ρ)).ne
  have htr : (n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n * lam ^ n ≤
      (2 : ℝ) ^ n * (I_f.toReal + (K_s / R ^ 2) ^ n *
        (volume { x ∈ euclBall 0 ρ | u x ≤ M_b }).toReal) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hIf_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_fin⟩))
      hlhs_le
    rw [ENNReal.toReal_ofReal (by have := unitBallVol_pos n; positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h2_pow.le,
      ENNReal.toReal_add hIf_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_fin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hIf_le : I_f.toReal ≤ (n : ℝ) ^ n * unitBallVol n * lam ^ n / ((8 * R) ^ n) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ENNReal.toReal_nonneg _) hf_small n
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hn_pow_pos.ne' |> fun _ ↦ one_div_mul_cancel hn_pos.ne',
      Real.rpow_one] at hpow
    calc I_f.toReal
        ≤ ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R)) ^ n := hpow
      _ = (n : ℝ) ^ n * unitBallVol n * lam ^ n / (8 * R) ^ n := by
            rw [div_pow, mul_pow, mul_pow,
              ← Real.rpow_natCast (unitBallVol n ^ (1 / (n : ℝ))),
              ← Real.rpow_mul (unitBallVol_pos n).le,
              one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hhalf : (2 : ℝ) ^ n * I_f.toReal ≤
      (1 / 2 : ℝ) * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n * lam ^ n) := by
    calc (2 : ℝ) ^ n * I_f.toReal
        ≤ (2 : ℝ) ^ n * ((n : ℝ) ^ n * unitBallVol n * lam ^ n / (8 * R) ^ n) :=
          mul_le_mul_of_nonneg_left hIf_le h2_pow.le
      _ = (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n * lam ^ n) := by
            have : (8 * R) ^ n = (4 : ℝ) ^ n * (2 * R) ^ n := by
              rw [← mul_pow]; congr 1; ring
            have : (2 : ℝ) ^ n / (4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
              rw [← div_pow]; congr 1; norm_num
            rw [one_div, inv_pow, div_eq_mul_inv]
            rw [show (8 * R) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 * R) ^ n by
              rw [← mul_pow, ← mul_pow]; congr 1; ring]
            rw [one_div, inv_pow, mul_pow]
            field_simp [h2_pow.ne', (pow_pos hR n).ne']
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n * lam ^ n) := by
            refine mul_le_mul_of_nonneg_right ?_ (by have := unitBallVol_pos n; positivity)
            calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
              _ = 1 / 2 := pow_one _
  have hmain : (1 / 2 : ℝ) * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n * lam ^ n) ≤
      (2 : ℝ) ^ n * (K_s / R ^ 2) ^ n * (volume { x ∈ euclBall 0 ρ | u x ≤ M_b }).toReal := by
    nlinarith [htr, hhalf]
  have hvol_r : (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_s)) ^ n * R ^ n * unitBallVol n ≤
      (volume { x ∈ euclBall 0 ρ | u x ≤ M_b }).toReal := by
    have hcoeff_pos : 0 < (2 : ℝ) ^ n * (K_s / R ^ 2) ^ n := by positivity
    have hmul_eq : (2 : ℝ) ^ n * (K_s / R ^ 2) ^ n *
        ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_s)) ^ n * R ^ n * unitBallVol n) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n * lam ^ n) := by
      have hKs_p : K_s ^ n ≠ 0 := (pow_pos hKs_pos n).ne'
      have hR_p : R ^ n ≠ 0 := (pow_pos hR n).ne'
      have h2_p : (2 : ℝ) ^ n ≠ 0 := h2_pow.ne'
      have hK_eq : (K_s / R ^ 2) ^ n = K_s ^ n / (R ^ n * R ^ n) := by
        rw [div_pow, ← pow_mul, mul_comm 2 n, pow_mul, sq]
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      have h12 : (1 / (2 * R)) ^ n = 1 / ((2 : ℝ) ^ n * R ^ n) := by
        rw [div_pow, one_pow, mul_pow]
      rw [hK_eq, div_pow, mul_pow, mul_pow, h12, h4_eq]
      field_simp [h2_p, hKs_p, hR_p]
    nlinarith [hmain, hmul_eq, hcoeff_pos]
  rw [← ENNReal.ofReal_toReal hV_fin]
  exact ENNReal.ofReal_le_ofReal hvol_r

/-- Translated and scaled viscosity cube-growth lemma (exact analogue of
`core_barrier_growth_translated_scaled`, zero `C²` hypothesis on `u`). -/
theorem core_barrier_growth_translated_scaled_visc (hn : 0 < n) {lam Lam ℓ a : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hℓ : 0 < ℓ) (ha : 0 < a)
    {c x₀ : Fin n → ℝ} {u f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall c (4 * Real.sqrt (n : ℝ) * ℓ))))
    (hf_cont : ContinuousOn f (closure (euclBall c (4 * Real.sqrt (n : ℝ) * ℓ))))
    (hsuper : IsPucciViscSuper lam Lam (euclBall c (4 * Real.sqrt (n : ℝ) * ℓ)) u f)
    (hu_nn : ∀ x ∈ closure (euclBall c (4 * Real.sqrt (n : ℝ) * ℓ)), 0 ≤ u x)
    (hx₀ : x₀ ∈ euclBall c (2 * Real.sqrt (n : ℝ) * ℓ)) (hux₀ : u x₀ ≤ a)
    (hf_small : (∫⁻ x in euclBall c (4 * Real.sqrt (n : ℝ) * ℓ),
        ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
        (8 * (4 * Real.sqrt (n : ℝ) * ℓ)))) :
    ENNReal.ofReal (ksEps n lam Lam * ℓ ^ n) ≤
      volume { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } := by
  set R := 4 * Real.sqrt (n : ℝ) * ℓ
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hR : 0 < R := by positivity
  let v : (Fin n → ℝ) → ℝ := fun y ↦ a⁻¹ * u (c + y)
  let fv : (Fin n → ℝ) → ℝ := fun y ↦ a⁻¹ * f (c + y)
  have hshift_cont : Continuous (fun y : Fin n → ℝ ↦ c + y) :=
    continuous_const.add continuous_id
  have hshift_map : ∀ y ∈ closure (euclBall (0 : Fin n → ℝ) R),
      c + y ∈ closure (euclBall c R) := fun y hy ↦ by
    have hcl : euclNorm y ≤ R :=
      closure_minimal (fun z hz ↦ (by simpa [euclBall] using hz : euclNorm z < R).le)
        (isClosed_le continuous_euclNorm continuous_const) hy
    have hlim : Tendsto (fun j : ℕ ↦ c + (1 - 1 / ((j : ℝ) + 2)) • y) atTop (𝓝 (c + y)) := by
      have h1 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          refine h.congr fun j ↦ ?_
          change 1 / (((j + 1 : ℕ) : ℝ) + 1) = 1 / ((j : ℝ) + 2)
          push_cast; ring)
      simpa using tendsto_const_nhds.add (h1.smul_const y)
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ ?_)
    change euclNorm (c + (1 - 1 / ((j : ℝ) + 2)) • y - c) < R
    rw [add_sub_cancel_left, ks_euclNorm_smul]
    have hpos : 0 < 1 / ((j : ℝ) + 2) := by positivity
    have hle1 : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    rw [abs_of_pos (by linarith)]
    by_cases hy0 : euclNorm y = 0
    · rw [hy0, mul_zero]; exact hR
    · have := lt_of_le_of_ne (euclNorm_nonneg y) (Ne.symm hy0); nlinarith
  have hv_super : IsPucciViscSuper lam Lam (euclBall 0 R) v fv := by
    have h := hsuper.comp_affine hll (inv_pos.mpr ha) one_pos (c := c)
      (Ω' := euclBall 0 R) (fun y hy ↦ by
        change euclNorm (c + (1 : ℝ) • y - c) < R; simpa [euclBall] using hy)
    simpa [v, fv, one_smul, one_pow, mul_one] using h
  have hf_int_eq : ∫⁻ y in euclBall (0 : Fin n → ℝ) R, ENNReal.ofReal (max (fv y) 0 ^ n) =
      ENNReal.ofReal ((a⁻¹) ^ n) *
        ∫⁻ x in euclBall c R, ENNReal.ofReal (max (f x) 0 ^ n) := by
    have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) c
    have hpre : (fun y ↦ c + y) ⁻¹' euclBall c R = euclBall 0 R := by
      ext y; simp [euclBall]
    have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft c)
      (fun x ↦ ENNReal.ofReal (max (f x) 0 ^ n)) (euclBall c R)
    rw [hpre] at h1
    rw [← h1, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    dsimp [fv]
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) n), ← mul_pow]
    congr 2; rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le), mul_zero]
  have hfv_small :
      (∫⁻ y in euclBall 0 R, ENNReal.ofReal (max (fv y) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hf_int_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast (a⁻¹) n, ← Real.rpow_mul (inv_nonneg.mpr ha.le),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have := mul_le_mul_of_nonneg_left hf_small (inv_nonneg.mpr ha.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
  have hgl := core_barrier_growth_ball_visc hn hlam hll hR
    (hcont.comp hshift_cont.continuousOn hshift_map |> fun hc ↦ continuousOn_const.mul hc)
    (hf_cont.comp hshift_cont.continuousOn hshift_map |> fun hc ↦ continuousOn_const.mul hc)
    hv_super
    (fun y hy ↦ mul_nonneg (inv_nonneg.mpr ha.le) (hu_nn (c + y) (hshift_map y hy)))
    (x₀ := x₀ - c)
    (by
      have h : euclNorm (x₀ - c) < 2 * Real.sqrt (n : ℝ) * ℓ := by simpa [euclBall] using hx₀
      change euclNorm (x₀ - c - 0) < R / 2; rw [sub_zero]; dsimp [R]; linarith)
    (by dsimp [v]; rw [add_sub_cancel]; exact (inv_mul_le_iff₀ ha).mpr (by linarith))
    hfv_small
  have hρ_eq : R / (16 * Real.sqrt (n : ℝ)) = ℓ / 4 := by
    dsimp [R]; field_simp [hsqn_pos.ne']; ring
  rw [hρ_eq] at hgl
  have hvol_eq : volume { y ∈ euclBall (0 : Fin n → ℝ) (ℓ / 4) | v y ≤ ksGrowthM n lam Lam } =
      volume { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } := by
    have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) c
    have hpre : (fun y ↦ c + y) ⁻¹' { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } =
        { y ∈ euclBall 0 (ℓ / 4) | v y ≤ ksGrowthM n lam Lam } := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, euclBall, sub_zero,
        add_sub_cancel_left, v]
      exact and_congr_right fun _ ↦ by rw [inv_mul_le_iff₀ ha, mul_comm]
    rw [← hpre]; exact hmp.measure_preimage_emb (measurableEmbedding_addLeft c) _
  have hgl' : ENNReal.ofReal (1 / 2 * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
      R ^ n * unitBallVol n) ≤ volume { x ∈ euclBall c (ℓ / 4) | u x ≤ ksGrowthM n lam Lam * a } :=
    hvol_eq ▸ (by simpa [v] using hgl)
  refine (ENNReal.ofReal_le_ofReal ?_).trans hgl'
  have heps : ksEps n lam Lam ≤
      (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
        (4 * Real.sqrt (n : ℝ)) ^ n * unitBallVol n := min_le_right _ _
  calc ksEps n lam Lam * ℓ ^ n
      ≤ ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
          (4 * Real.sqrt (n : ℝ)) ^ n * unitBallVol n) * ℓ ^ n :=
        mul_le_mul_of_nonneg_right heps (pow_nonneg hℓ.le n)
    _ = (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * ksHessConst n lam Lam)) ^ n *
          R ^ n * unitBallVol n := by
        dsimp [R]; rw [mul_pow]; ring

/-- **Unconditional Viscosity Krylov–Safonov Weak Harnack Inequality (Caffarelli–Cabré Thm. 4.8):**
ZERO `C²` hypothesis, ZERO `hcube`, ZERO `hdiff`, ZERO smoothness on `A`!
For ANY `n ≥ 1`, `0 < lam ≤ Lam`, continuous nonnegative viscosity supersolution `u` of
`M⁻_{λ,Λ}(D²u) ≤ f` on `B_{8√n}(unitCenter n)` (`f` continuous on its closure), and `p ∈ (0, ε)`:
**`(∫⁻_{unitCube n} ofReal ((u⁺ x)^p)).toReal^(1/p) ≤ C_p * M_b * (b + c_f * ‖f⁺‖_{L^n})`!**
Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Theorem 4.8 (Weak Harnack inequality for viscosity supersolutions)"]
theorem krylov_safonov_weak_harnack_visc (hn : 0 < n) {lam Lam b p : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hb : 0 ≤ b)
    (hp : 0 < p)
    (hp_lt : p < -Real.log (1 - ksEps n lam Lam) / Real.log (ksGrowthM n lam Lam))
    {u f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hcont : ContinuousOn u (closure (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))))
    (hf_cont : ContinuousOn f (closure (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))))
    (hsuper : IsPucciViscSuper lam Lam (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))) u f)
    (hu_nn : ∀ x ∈ closure (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))), 0 ≤ u x)
    (hu_meas : Measurable u)
    (hx₀ : x₀ ∈ unitCube n) (hux₀ : u x₀ ≤ b) :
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
  have hsuper_sub : ∀ {Ω' : Set (Fin n → ℝ)}, Ω' ⊆ Ω₀ → IsPucciViscSuper lam Lam Ω' u f :=
    fun hsub x hx p H hH hj ↦ hsuper x (hsub hx) p H hH hj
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
  have hK₀ : IsCompact (closure Ω₀) :=
    (isCompact_closedBall (unitCenter n) (8 * Real.sqrt (n : ℝ))).of_isClosed_subset
      isClosed_closure fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_euclNorm _).trans (closure_minimal
          (fun z hz ↦ (by simpa [Ω₀, euclBall] using hz : euclNorm (z - unitCenter n) < _).le)
          (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
            continuous_const) hx)
  obtain ⟨M_f, hMf_bd⟩ := hK₀.exists_bound_of_continuousOn hf_cont
  have hf_fin : (∫⁻ x in Ω₀, ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤ := by
    have h1 : ∫⁻ x in Ω₀, ENNReal.ofReal (max (f x) 0 ^ n) ≤
        ∫⁻ _x in Ω₀, ENNReal.ofReal (max M_f 0 ^ n) :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall _ _)).mono fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ n)
        have := hMf_bd x (subset_closure hx); rw [Real.norm_eq_abs] at this
        exact max_le ((le_abs_self _).trans (this.trans (le_max_left _ _))) (le_max_right _ _))
    rw [setLIntegral_const] at h1
    have hvol : volume Ω₀ < ⊤ := by
      have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) (unitCenter n)
      have hpre : (fun y ↦ unitCenter n + y) ⁻¹' Ω₀ = euclBall 0 (8 * Real.sqrt (n : ℝ)) := by
        ext y; simp [Ω₀, euclBall]
      rw [← hmp.measure_preimage_emb (measurableEmbedding_addLeft (unitCenter n)) Ω₀, hpre]
      exact volume_euclBall_lt_top _
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)).ne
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
        field_simp [hn_pos.ne', hlam.ne', hsqn_pos.ne',
          (Real.rpow_pos_of_pos hω_pos _).ne']; norm_num
      have hpos : 0 < (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
          (8 * (4 * Real.sqrt (n : ℝ))) := by positivity
      have h1 : c_f * F_n ≤ a := by linarith
      calc F_n = (c_f * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
              (8 * (4 * Real.sqrt (n : ℝ))))) * F_n := by rw [hcf_mul, one_mul]
        _ = (c_f * F_n) * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
              (8 * (4 * Real.sqrt (n : ℝ)))) := by ring
        _ ≤ a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
              (8 * (4 * Real.sqrt (n : ℝ)))) := mul_le_mul_of_nonneg_right h1 hpos.le
    have hB0_sub : closure (euclBall (unitCenter n) (4 * Real.sqrt (n : ℝ) * 1)) ⊆ closure Ω₀ := by
      refine closure_mono fun x hx ↦ ?_
      change euclNorm (x - unitCenter n) < 8 * Real.sqrt (n : ℝ)
      have hlt : euclNorm (x - unitCenter n) < 4 * Real.sqrt (n : ℝ) * 1 := by
        simpa [euclBall] using hx
      linarith
    have hB0_open : euclBall (unitCenter n) (4 * Real.sqrt (n : ℝ) * 1) ⊆ Ω₀ :=
      fun x hx ↦ by
        have hlt : euclNorm (x - unitCenter n) < 4 * Real.sqrt (n : ℝ) * 1 := by
          simpa [euclBall] using hx
        change euclNorm (x - unitCenter n) < 8 * Real.sqrt (n : ℝ); linarith
    have hx₀_half : x₀ ∈ euclBall (unitCenter n) (2 * Real.sqrt (n : ℝ) * 1) := by
      change euclNorm (x₀ - unitCenter n) < 2 * Real.sqrt (n : ℝ) * 1
      have hsq : euclSq (x₀ - unitCenter n) ≤ (n : ℝ) / 4 := by
        unfold euclSq dotProduct
        calc ∑ i : Fin n, (x₀ i - unitCenter n i) * (x₀ i - unitCenter n i)
            ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                have hi := hx₀ i (mem_univ i); dsimp [unitCenter]; nlinarith [hi.1, hi.2]
          _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
      have hle : euclNorm (x₀ - unitCenter n) ≤ Real.sqrt (n : ℝ) / 2 := by
        calc euclNorm (x₀ - unitCenter n)
            ≤ Real.sqrt ((n : ℝ) / 4) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (n : ℝ) / 2 := by
              rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      linarith
    have hinit : volume { x ∈ unitCube n | M_b * a < u x } ≤
        ENNReal.ofReal (1 - ε₁) * volume (unitCube n) := by
      have hgl0 := core_barrier_growth_translated_scaled_visc hn hlam hll one_pos ha
        (c := unitCenter n) (x₀ := x₀) (hcont.mono hB0_sub) (hf_cont.mono hB0_sub)
        (hsuper_sub hB0_open)
        (fun x hx ↦ hu_nn x (hB0_sub hx)) hx₀_half
        (by dsimp only [a]; linarith [hux₀, mul_nonneg hcf_pos.le hFn_nn])
        ((Real.rpow_le_rpow ENNReal.toReal_nonneg
          (ENNReal.toReal_mono hf_fin (lintegral_mono_set hB0_open)) (by positivity)).trans
          (by simpa only [mul_one] using hFn_le_a))
      have hS₁ : ENNReal.ofReal ε₁ ≤ volume { x ∈ unitCube n | u x ≤ M_b * a } := by
        refine (by simpa using hgl0 : ENNReal.ofReal ε₁ ≤ _).trans (measure_mono fun x hx ↦ ?_)
        refine ⟨fun i _ ↦ ?_, hx.2⟩
        have hlt : euclNorm (x - unitCenter n) < 1 / 4 := by simpa [euclBall] using hx.1
        have hci : |x i - 1 / 2| < 1 / 4 :=
          ((norm_le_pi_norm (x - unitCenter n) i).trans (norm_le_euclNorm _)).trans_lt hlt
        exact ⟨by linarith [(abs_lt.mp hci).1], by linarith [(abs_lt.mp hci).2]⟩
      set S₁ := { x ∈ unitCube n | u x ≤ M_b * a }
      set S₂ := { x ∈ unitCube n | M_b * a < u x }
      have hS₂_meas : MeasurableSet S₂ :=
        (measurableSet_unitCube n).inter (hu_meas measurableSet_Ioi)
      have hS₁_eq : S₁ = unitCube n \ S₂ := by
        ext x; simp only [S₁, S₂, Set.mem_sdiff, mem_ofPred_eq]; constructor
        · rintro ⟨hx, h⟩; exact ⟨hx, fun ⟨_, hlt⟩ ↦ not_lt_of_ge h hlt⟩
        · rintro ⟨hx, hn'⟩; exact ⟨hx, le_of_not_gt fun hlt ↦ hn' ⟨hx, hlt⟩⟩
      have hsum : volume S₁ + volume S₂ = 1 := by
        rw [← measure_union (by rw [hS₁_eq]; exact disjoint_sdiff_self_left) hS₂_meas,
          hS₁_eq, Set.sdiff_union_of_subset (fun _ hx ↦ hx.1), volume_unitCube]
      have h1_fin : volume S₁ ≠ ⊤ :=
        ((measure_mono (fun _ hx ↦ hx.1)).trans_lt (by rw [volume_unitCube]; simp)).ne
      have h2_fin : volume S₂ ≠ ⊤ :=
        ((measure_mono (fun _ hx ↦ hx.1)).trans_lt (by rw [volume_unitCube]; simp)).ne
      have hsum_r : (volume S₁).toReal + (volume S₂).toReal = 1 := by
        rw [← ENNReal.toReal_add h1_fin h2_fin, hsum, ENNReal.toReal_one]
      have hS₁_r : ε₁ ≤ (volume S₁).toReal := by
        have := ENNReal.toReal_mono h1_fin hS₁; rwa [ENNReal.toReal_ofReal hε₁_pos.le] at this
      rw [volume_unitCube, mul_one, ← ENNReal.ofReal_toReal h2_fin]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hcube : ∀ (k m : ℕ) (idx : Fin n → Fin (2 ^ (m + 1))),
        ENNReal.ofReal (1 - ε₁) * volume (dyadicCube (m + 1) idx) <
          volume ({ x ∈ unitCube n | (M_b * a) * M_b ^ (k + 1) < u x } ∩
            dyadicCube (m + 1) idx) →
        dyadicCube m (dyadicParent idx) ⊆
          { x ∈ unitCube n | (M_b * a) * M_b ^ k < u x } := by
      intro k m idx hgt x₀' hx₀_p
      refine ⟨dyadicCube_subset_unitCube m (dyadicParent idx) hx₀_p, ?_⟩
      by_contra hle'; push Not at hle'
      set ℓ : ℝ := 1 / (2 : ℝ) ^ (m + 1)
      have hℓ : 0 < ℓ := by positivity
      have hℓ_le1 : ℓ ≤ 1 := by
        dsimp [ℓ]; rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      set ak := (M_b * a) * M_b ^ k
      have hak_pos : 0 < ak := by positivity
      have hak_ge : a ≤ ak := by
        dsimp [ak]
        have h1 : 1 ≤ M_b ^ k := one_le_pow₀ (by linarith)
        calc a = (1 * a) * 1 := by ring
          _ ≤ (M_b * a) * M_b ^ k := mul_le_mul
              (mul_le_mul (by linarith) le_rfl ha.le (by linarith)) h1 zero_le_one
              (by positivity)
      have hBm_open : euclBall (dyadicCenter (m + 1) idx) (4 * Real.sqrt (n : ℝ) * ℓ) ⊆ Ω₀ :=
        subset_closure.trans (dyadic_ball_subset_big_ball hn m idx)
      have hBm_sub : closure (euclBall (dyadicCenter (m + 1) idx) (4 * Real.sqrt (n : ℝ) * ℓ)) ⊆
          closure Ω₀ := closure_mono hBm_open
      have hsmall_m : (∫⁻ x in euclBall (dyadicCenter (m + 1) idx) (4 * Real.sqrt (n : ℝ) * ℓ),
          ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
          ak * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
            (8 * (4 * Real.sqrt (n : ℝ) * ℓ))) := by
        calc (∫⁻ x in euclBall (dyadicCenter (m + 1) idx) (4 * Real.sqrt (n : ℝ) * ℓ),
                ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ))
            ≤ F_n := Real.rpow_le_rpow ENNReal.toReal_nonneg
                (ENNReal.toReal_mono hf_fin (lintegral_mono_set hBm_open)) (by positivity)
          _ ≤ a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
                (8 * (4 * Real.sqrt (n : ℝ)))) := hFn_le_a
          _ ≤ ak * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
                (8 * (4 * Real.sqrt (n : ℝ) * ℓ))) :=
              mul_le_mul hak_ge
                (div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by nlinarith [hℓ_le1, hsqn_pos]))
                (by positivity) hak_pos.le
      have hgl_m := core_barrier_growth_translated_scaled_visc hn hlam hll hℓ hak_pos
        (c := dyadicCenter (m + 1) idx) (x₀ := x₀')
        (hcont.mono hBm_sub) (hf_cont.mono hBm_sub)
        (hsuper_sub hBm_open)
        (fun x hx ↦ hu_nn x (hBm_sub hx))
        (dyadicParent_subset_half_ball hn idx hx₀_p) hle' hsmall_m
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
        · rintro ⟨hxQ, hle''⟩; exact ⟨hxQ, fun ⟨⟨_, hlt'⟩, _⟩ ↦ not_lt_of_ge hle'' hlt'⟩
        · rintro ⟨hxQ, hnot⟩
          refine ⟨hxQ, le_of_not_gt fun hlt' ↦ ?_⟩
          exact hnot ⟨⟨dyadicCube_subset_unitCube _ _ hxQ, hlt'⟩, hxQ⟩
      have hsum : volume T₁ + volume T₂ = volume Q := by
        rw [← measure_union (by rw [hT₁_eq]; exact disjoint_sdiff_self_left) hT₂_meas,
          hT₁_eq, Set.sdiff_union_of_subset Set.inter_subset_right]
      have hQ_fin : volume Q < ⊤ := volume_dyadicCube_lt_top (m + 1) idx
      have hT₁_fin : volume T₁ ≠ ⊤ :=
        ((measure_mono (fun _ hx ↦ hx.1)).trans_lt hQ_fin).ne
      have hT₂_fin : volume T₂ ≠ ⊤ :=
        ((measure_mono Set.inter_subset_right).trans_lt hQ_fin).ne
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

set_option maxHeartbeats 600000 in
-- Elaborating the full viscosity proof term needs extra heartbeats.
/-- **Unconditional Interior `C^{0,α}` Hölder Regularity for Viscosity Solutions
(Caffarelli–Cabré Prop. 4.10):**
ZERO `C²` hypothesis, ZERO `hshrink`, ZERO `hcube`, ZERO smoothness on `A`!
Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Proposition 4.10 (Interior C^{0,alpha} estimate for viscosity solutions)"]
theorem krylov_safonov_holder_visc (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {z₀ : Fin n → ℝ} {u f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall z₀ R)))
    (hf_cont : ContinuousOn f (closure (euclBall z₀ R)))
    (hsol : IsPucciViscSol lam Lam (euclBall z₀ R) u f)
    (hu_meas : Measurable u) :
    ∃ (α C_osc : ℝ), 0 < α ∧ α < 1 ∧ 0 < C_osc ∧
      ∀ r ∈ Ioc 0 R,
        sSup (u '' euclBall z₀ r) - sInf (u '' euclBall z₀ r) ≤
          C_osc * ((sSup (u '' euclBall z₀ R) - sInf (u '' euclBall z₀ R)) +
            R * (∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n)).toReal ^ (1 / (n : ℝ))) *
            (r / R) ^ α := by
  have hK : IsCompact (closure (euclBall z₀ R)) :=
    (isCompact_closedBall z₀ R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_euclNorm _).trans (closure_minimal
        (fun z hz ↦ (by simpa [euclBall] using hz : euclNorm (z - z₀) < R).le)
        (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
          continuous_const) hx)
  obtain ⟨M_u, hMu_bd⟩ := hK.exists_bound_of_continuousOn hcont
  have hu_bdd_lo : BddBelow (u '' euclBall z₀ R) :=
    ⟨-M_u, by rintro _ ⟨x, hx, rfl⟩; have := hMu_bd x (subset_closure hx)
              rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).1]⟩
  have hu_bdd_hi : BddAbove (u '' euclBall z₀ R) :=
    ⟨M_u, by rintro _ ⟨x, hx, rfl⟩; have := hMu_bd x (subset_closure hx)
             rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).2]⟩
  obtain ⟨M_f, hMf_bd⟩ := hK.exists_bound_of_continuousOn hf_cont
  have hf_fin : (∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n)) ≠ ⊤ := by
    have h1 : ∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n) ≤
        ∫⁻ _x in euclBall z₀ R, ENNReal.ofReal (max M_f 0 ^ n) :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall z₀ R)).mono fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ n)
        have := hMf_bd x (subset_closure hx); rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _))
    rw [setLIntegral_const] at h1
    have hvol : volume (euclBall z₀ R) < ⊤ := by
      have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) z₀
      have hpre : (fun y ↦ z₀ + y) ⁻¹' euclBall z₀ R = euclBall 0 R := by ext y; simp [euclBall]
      rw [← hmp.measure_preimage_emb (measurableEmbedding_addLeft z₀) _, hpre]
      exact volume_euclBall_lt_top R
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)).ne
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
    have h1 : α * Real.log (σ⁻¹) ≤ -Real.log (1 - θ / 2) :=
      (le_div_iff₀ hlogσ).mp (min_le_right _ _)
    have h2 : Real.log (1 - θ / 2) ≤ α * Real.log σ := by rw [Real.log_inv] at h1; linarith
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
  have hmono : MonotoneOn ω (Ioc 0 R) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have hsub : u '' euclBall z₀ r₁ ⊆ u '' euclBall z₀ r₂ :=
      Set.image_mono fun x hx ↦ (by simpa [euclBall] using hx : euclNorm (x - z₀) < r₁).trans_le hle
    have hne1 : (u '' euclBall z₀ r₁).Nonempty := ⟨u z₀, z₀, mem_euclBall_self hr₁.1, rfl⟩
    have h1 := csSup_le_csSup (hu_bdd_hi.mono (Set.image_mono fun x hx ↦
      (by simpa [euclBall] using hx : euclNorm (x - z₀) < r₂).trans_le hr₂.2)) hne1 hsub
    have h2 := csInf_le_csInf (hu_bdd_lo.mono (Set.image_mono fun x hx ↦
      (by simpa [euclBall] using hx : euclNorm (x - z₀) < r₂).trans_le hr₂.2)) hne1 hsub
    dsimp [ω]; linarith
  have hshrink : ∀ r ∈ Ioc 0 R, ω (σ * r) ≤ (1 - θ) * ω r + C_f * r := by
    intro r hr
    set s_r := r / (8 * Real.sqrt (n : ℝ))
    have hsr : 0 < s_r := div_pos hr.1 (by positivity)
    set m_r := sInf (u '' euclBall z₀ r)
    set M_r := sSup (u '' euclBall z₀ r)
    set m' := sInf (u '' euclBall z₀ (σ * r))
    set M' := sSup (u '' euclBall z₀ (σ * r))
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
    let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ z₀ + s_r • (y - unitCenter n)
    have hΨ_cont : Continuous Ψ :=
      continuous_const.add ((continuous_id.sub continuous_const).const_smul s_r)
    have hΨ_mem : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
        Ψ y ∈ euclBall z₀ r := fun y hy ↦ by
      have hlt : euclNorm (y - unitCenter n) < 8 * Real.sqrt (n : ℝ) := by
        simpa [euclBall] using hy
      change euclNorm (z₀ + s_r • (y - unitCenter n) - z₀) < r
      rw [add_sub_cancel_left, ks_euclNorm_smul, abs_of_pos hsr]
      have : s_r * (8 * Real.sqrt (n : ℝ)) = r := by dsimp [s_r]; field_simp [hsqn_pos.ne']
      nlinarith
    have hΨ_cl : ∀ y ∈ closure (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))),
        Ψ y ∈ closure (euclBall z₀ r) := fun y hy ↦
      closure_mono (fun z hz ↦ hz) <|
        (isClosed_closure.preimage hΨ_cont).closure_subset_iff.mpr
          (fun z hz ↦ subset_closure (hΨ_mem z hz)) hy
    have hΨ_cl_R : ∀ y ∈ closure (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))),
        Ψ y ∈ closure (euclBall z₀ R) := fun y hy ↦
      closure_mono (fun x hx ↦ (by simpa [euclBall] using hx : euclNorm (x - z₀) < r).trans_le hr.2)
        (hΨ_cl y hy)
    -- Bound the `L^p` norm of `v₁ := u ∘ Ψ - m_r` and `v₂ := M_r - u ∘ Ψ` on `unitCube n`.
    let mid := (m_r + M_r) / 2
    set B_half := euclBall z₀ (σ * r)
    set S_lo := { y ∈ unitCube n | u (Ψ y) ≤ mid }
    set S_hi := { y ∈ unitCube n | mid ≤ u (Ψ y) }
    have hΨ_ball : ∀ y ∈ euclBall (unitCenter n) (1 / 2), Ψ y ∈ B_half := fun y hy ↦ by
      have hlt : euclNorm (y - unitCenter n) < 1 / 2 := by simpa [euclBall] using hy
      change euclNorm (z₀ + s_r • (y - unitCenter n) - z₀) < σ * r
      rw [add_sub_cancel_left, ks_euclNorm_smul, abs_of_pos hsr]
      have heq : s_r * (1 / 2) = σ * r := by dsimp [s_r, σ]; field_simp [hsqn_pos.ne']; ring
      nlinarith
    have hball_sub_cube : euclBall (unitCenter n) (1 / 2) ⊆ unitCube n := fun y hy i _ ↦ by
      have hlt : euclNorm (y - unitCenter n) < 1 / 2 := by simpa [euclBall] using hy
      have hci : |y i - 1 / 2| < 1 / 2 :=
        ((norm_le_pi_norm (y - unitCenter n) i).trans (norm_le_euclNorm _)).trans_lt hlt
      exact ⟨by linarith [(abs_lt.mp hci).1], by linarith [(abs_lt.mp hci).2]⟩
    have hS_sum : ENNReal.ofReal (2 * c_vol) ≤ volume S_lo + volume S_hi := by
      have hcov : euclBall (unitCenter n) (1 / 2) ⊆ S_lo ∪ S_hi := fun y hy ↦ by
        by_cases hle : u (Ψ y) ≤ mid
        · exact Or.inl ⟨hball_sub_cube hy, hle⟩
        · exact Or.inr ⟨hball_sub_cube hy, le_of_not_ge hle⟩
      have hvol_eq : volume (euclBall (unitCenter n) (1 / 2)) = ENNReal.ofReal (2 * c_vol) := by
        have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) (unitCenter n)
        have hpre : (fun y ↦ unitCenter n + y) ⁻¹' euclBall (unitCenter n) (1 / 2) =
            euclBall 0 (1 / 2) := by ext y; simp [euclBall]
        rw [← hmp.measure_preimage_emb (measurableEmbedding_addLeft (unitCenter n)) _, hpre,
          ← ENNReal.ofReal_toReal (volume_euclBall_lt_top (1 / 2 : ℝ)).ne,
          volume_euclBall_toReal (by norm_num)]
        congr 1; dsimp [c_vol]; ring
      rw [← hvol_eq]; exact (measure_mono hcov).trans (measure_union_le _ _)
    have hF_scale : ∀ g_sgn : (Fin n → ℝ) → ℝ, (∀ x, |g_sgn x| ≤ |f x|) →
        (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
          ENNReal.ofReal (max (s_r ^ 2 * g_sgn (Ψ y)) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
          s_r * F_all := fun g_sgn hgs ↦ by
      have h1 : ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
          ENNReal.ofReal (max (s_r ^ 2 * g_sgn (Ψ y)) 0 ^ n) ≤
          ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
            ENNReal.ofReal ((s_r ^ 2 * |f (Ψ y)|) ^ n) :=
        lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
          (max_le (by nlinarith [hgs (Ψ y), le_abs_self (g_sgn (Ψ y)), sq_nonneg s_r])
            (by positivity)) n)
      have hjac : ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
          ENNReal.ofReal ((s_r ^ 2 * |f (Ψ y)|) ^ n) =
          ENNReal.ofReal (s_r ^ n) *
            ∫⁻ x in euclBall z₀ r, ENNReal.ofReal (|f x| ^ n) := by
        have hvol_scale : ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
            ENNReal.ofReal (|f (Ψ y)| ^ n) =
            ENNReal.ofReal ((s_r⁻¹) ^ n) *
              ∫⁻ x in euclBall z₀ r, ENNReal.ofReal (|f x| ^ n) := by
          have himg : Ψ '' euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)) = euclBall z₀ r := by
            ext x; constructor
            · rintro ⟨y, hy, rfl⟩; exact hΨ_mem y hy
            · intro hx; refine ⟨unitCenter n + s_r⁻¹ • (x - z₀), ?_, ?_⟩
              · change euclNorm (unitCenter n + s_r⁻¹ • (x - z₀) - unitCenter n) < _
                rw [add_sub_cancel_left, ks_euclNorm_smul, abs_of_pos (inv_pos.mpr hsr)]
                have hlt : euclNorm (x - z₀) < r := by simpa [euclBall] using hx
                have : s_r⁻¹ * r = 8 * Real.sqrt (n : ℝ) := by
                  dsimp [s_r]; field_simp [hr.1.ne', hsqn_pos.ne']
                nlinarith [inv_pos.mpr hsr]
              · change z₀ + s_r • (unitCenter n + s_r⁻¹ • (x - z₀) - unitCenter n) = x
                rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hsr.ne',
                  one_smul, add_sub_cancel]
          have hfd : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
              HasFDerivWithinAt Ψ (s_r • ContinuousLinearMap.id ℝ (Fin n → ℝ))
                (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))) y := fun y _ ↦
            (((hasFDerivAt_const (𝕜 := ℝ) z₀ y).add
              (((hasFDerivAt_id y).sub (hasFDerivAt_const (𝕜 := ℝ) (unitCenter n) y)).const_smul
                s_r)).congr_fderiv (by ext w; simp)).hasFDerivWithinAt
          have hinj : InjOn Ψ (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))) :=
            fun y₁ _ y₂ _ heq ↦ by
              have h1' : s_r • (y₁ - unitCenter n) = s_r • (y₂ - unitCenter n) := by
                exact add_left_cancel heq
              exact sub_left_inj.mp (smul_right_injective _ hsr.ne' h1')
          have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            (measurableSet_euclBall _ _) hfd hinj (fun x ↦ ENNReal.ofReal (|f x| ^ n))
          rw [himg] at hcov
          have hdet : |(s_r • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = s_r ^ n := by
            have : (s_r • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det = s_r ^ n := by
              change LinearMap.det (s_r • LinearMap.id (R := ℝ) (M := Fin n → ℝ)) = s_r ^ n
              rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one]
            rw [this, abs_of_pos (pow_pos hsr n)]
          simp_rw [hdet] at hcov
          rw [hcov, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← mul_pow, inv_mul_cancel₀ hsr.ne', one_pow, ENNReal.ofReal_one, one_mul]
        calc ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
                ENNReal.ofReal ((s_r ^ 2 * |f (Ψ y)|) ^ n)
            = ENNReal.ofReal ((s_r ^ 2) ^ n) *
                ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
                  ENNReal.ofReal (|f (Ψ y)| ^ n) := by
                rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact lintegral_congr fun y ↦ by
                  rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (s_r ^ n) *
                ∫⁻ x in euclBall z₀ r, ENNReal.ofReal (|f x| ^ n) := by
                have hsr_pow : (s_r ^ 2) ^ n * (s_r⁻¹) ^ n = s_r ^ n := by
                  rw [← mul_pow]; congr 1; field_simp [hsr.ne']
                rw [hvol_scale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hsr_pow]
      have hsub_R : euclBall z₀ r ⊆ euclBall z₀ R := fun x hx ↦ lt_of_lt_of_le hx hr.2
      have hle_enn : ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
          ENNReal.ofReal (max (s_r ^ 2 * g_sgn (Ψ y)) 0 ^ n) ≤
          ENNReal.ofReal (s_r ^ n) * ∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n) :=
        (h1.trans_eq hjac).trans (by gcongr)
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin) hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      have hrt :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg htr (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rwa [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        ← Real.rpow_natCast s_r n, ← Real.rpow_mul hsr.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hrt
    have hmap_aff : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
        (z₀ - s_r • unitCenter n) + s_r • y ∈ euclBall z₀ R := fun y hy ↦ by
      have heq : (z₀ - s_r • unitCenter n) + s_r • y = Ψ y := by module
      rw [heq]
      exact (by simpa [euclBall] using hΨ_mem y hy : euclNorm (Ψ y - z₀) < r).trans_le hr.2
    have hcases : ENNReal.ofReal c_vol ≤ volume S_hi ∨ ENNReal.ofReal c_vol ≤ volume S_lo := by
      by_contra hboth; push Not at hboth
      have hsum_lt : volume S_lo + volume S_hi < ENNReal.ofReal c_vol + ENNReal.ofReal c_vol :=
        ENNReal.add_lt_add hboth.2 hboth.1
      rw [← ENNReal.ofReal_add hcvol_pos.le hcvol_pos.le,
        show c_vol + c_vol = 2 * c_vol by ring] at hsum_lt
      exact not_lt_of_ge hS_sum hsum_lt
    rcases hcases with hhi_big | hlo_big
    · have hfor : ∀ δ > 0, m' - m_r + δ ≥ θ * (M_r - m_r) - C_f * r := by
        intro δ hδ
        obtain ⟨x_near, hx_near, hux_lt⟩ : ∃ x ∈ B_half, u x ≤ m' + δ := by
          by_contra hnot; push Not at hnot
          have hge : m' + δ ≤ sInf (u '' B_half) :=
            le_csInf hne_sr (by rintro _ ⟨x, hx, rfl⟩; exact (hnot x hx).le)
          linarith
        let y₀ : Fin n → ℝ := unitCenter n + s_r⁻¹ • (x_near - z₀)
        have hΨy₀ : Ψ y₀ = x_near := by
          dsimp [Ψ, y₀]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hsr.ne',
            one_smul, add_sub_cancel]
        have hy₀_cube : y₀ ∈ unitCube n := fun i _ ↦ by
          have hlt : euclNorm (x_near - z₀) < σ * r := by simpa [B_half, euclBall] using hx_near
          have hci : |s_r⁻¹ * (x_near i - z₀ i)| < 1 / 2 := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hsr)]
            have h1 := ((norm_le_pi_norm (x_near - z₀) i).trans (norm_le_euclNorm _)).trans_lt hlt
            have heq : s_r⁻¹ * (σ * r) = 1 / 2 := by
              dsimp [s_r, σ]; field_simp [hr.1.ne', hsqn_pos.ne']; ring
            have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hsr)
            exact hmul.trans_eq heq
          exact ⟨by dsimp [y₀, unitCenter]; linarith [(abs_lt.mp hci).1],
            by dsimp [y₀, unitCenter]; linarith [(abs_lt.mp hci).2]⟩
        have hsuper_v1 : IsPucciViscSuper lam Lam (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))
            (fun y ↦ u (Ψ y) - m_r) (fun y ↦ s_r ^ 2 * f (Ψ y)) := by
          have h1 := hsol.2.1.comp_affine hll one_pos hsr (c := z₀ - s_r • unitCenter n) hmap_aff
          simpa [show ∀ y, (z₀ - s_r • unitCenter n) + s_r • y = Ψ y from fun y ↦ by
            module] using h1.sub_const m_r
        have hwh := krylov_safonov_weak_harnack_visc hn hlam hll
          (by linarith [hmm'] : 0 ≤ m' - m_r + δ)
          hp hp_lt (u := fun y ↦ u (Ψ y) - m_r) (f := fun y ↦ s_r ^ 2 * f (Ψ y)) (x₀ := y₀)
          ((hcont.comp hΨ_cont.continuousOn hΨ_cl_R).sub continuousOn_const)
          (continuousOn_const.mul (hf_cont.comp hΨ_cont.continuousOn hΨ_cl_R))
          hsuper_v1
          (fun y hy ↦ by
            have : ∀ z ∈ closure (euclBall z₀ r), m_r ≤ u z := fun z hz ↦ by
              by_cases hzr : z ∈ euclBall z₀ r
              · exact hm_le z hzr
              · have hc := hcont.mono (closure_mono fun x hx ↦ lt_of_lt_of_le hx hr.2)
                have hlim : Tendsto (fun j : ℕ ↦ z₀ + (1 - 1 / ((j : ℝ) + 2)) • (z - z₀))
                    atTop (𝓝 z) := by
                  have h1 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
                    tendsto_const_nhds.sub
                      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                        (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                          change 1 / (((j + 1 : ℕ) : ℝ) + 1) = 1 / ((j : ℝ) + 2)
                          push_cast; ring)
                  have h2 := (tendsto_const_nhds (x := z₀)).add (h1.smul_const (z - z₀))
                  simpa [sub_zero, one_smul, add_sub_cancel] using h2
                have hz_le : euclNorm (z - z₀) ≤ r := closure_minimal
                  (fun x hx ↦ le_of_lt hx)
                  (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
                    continuous_const) hz
                have hmem_j : ∀ j : ℕ,
                    z₀ + (1 - 1 / ((j : ℝ) + 2)) • (z - z₀) ∈ euclBall z₀ r := fun j ↦ by
                  change euclNorm (z₀ + (1 - 1 / ((j : ℝ) + 2)) • (z - z₀) - z₀) < r
                  rw [add_sub_cancel_left, ks_euclNorm_smul]
                  have h1 : 0 < 1 / ((j : ℝ) + 2) := by positivity
                  have h2 : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
                  rw [abs_of_pos (by linarith)]
                  by_cases h0 : euclNorm (z - z₀) = 0
                  · rw [h0, mul_zero]; exact hr.1
                  · have := lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm h0); nlinarith
                exact ge_of_tendsto ((hc z hz).tendsto.comp
                  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
                    (Filter.Eventually.of_forall fun j ↦ subset_closure (hmem_j j))))
                  (Filter.Eventually.of_forall fun j ↦ hm_le _ (hmem_j j))
            linarith [this (Ψ y) (hΨ_cl y hy)])
          ((hu_meas.comp hΨ_cont.measurable).sub measurable_const)
          hy₀_cube (by rw [hΨy₀]; linarith)
        have hlo_int : ENNReal.ofReal (((M_r - m_r) / 2) ^ p * c_vol) ≤
            ∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y) - m_r) 0 ^ p) := by
          calc ENNReal.ofReal (((M_r - m_r) / 2) ^ p * c_vol)
              = ENNReal.ofReal (((M_r - m_r) / 2) ^ p) * ENNReal.ofReal c_vol :=
                  ENNReal.ofReal_mul (by positivity)
            _ ≤ ENNReal.ofReal (((M_r - m_r) / 2) ^ p) * volume S_hi :=
                  mul_le_mul_of_nonneg_left hhi_big bot_le
            _ = ∫⁻ _y in S_hi, ENNReal.ofReal (((M_r - m_r) / 2) ^ p) :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ y in S_hi, ENNReal.ofReal (max (u (Ψ y) - m_r) 0 ^ p) :=
                  lintegral_mono_ae ((ae_restrict_mem ((measurableSet_unitCube n).inter
                    ((hu_meas.comp hΨ_cont.measurable) measurableSet_Ici))).mono fun y hy ↦
                      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith)
                        (le_max_of_le_left (by
                          have : mid ≤ u (Ψ y) := hy.2
                          dsimp [mid] at this; linarith)) hp.le))
            _ ≤ ∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y) - m_r) 0 ^ p) :=
                  lintegral_mono_set fun _ hy ↦ hy.1
        have hint_fin : (∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y) - m_r) 0 ^ p)) ≠ ⊤ := by
          have h1 : ∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y) - m_r) 0 ^ p) ≤
              ∫⁻ _y in unitCube n, ENNReal.ofReal ((M_r - m_r) ^ p) :=
            lintegral_mono_ae ((ae_restrict_mem (measurableSet_unitCube n)).mono fun y hy ↦ by
              have hy_ball : y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)) := by
                change euclNorm (y - unitCenter n) < 8 * Real.sqrt (n : ℝ)
                have hsq : euclSq (y - unitCenter n) ≤ (n : ℝ) := by
                  unfold euclSq dotProduct
                  calc ∑ i : Fin n, (y i - unitCenter n i) * (y i - unitCenter n i)
                      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                          have hi := hy i (mem_univ i); dsimp [unitCenter]; nlinarith [hi.1, hi.2]
                    _ = (n : ℝ) := by simp
                have : euclNorm (y - unitCenter n) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
                linarith
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
                (max_le (by linarith [hM_ge (Ψ y) (hΨ_mem y hy_ball)]) (by linarith)) hp.le))
          rw [setLIntegral_const, volume_unitCube, mul_one] at h1
          exact (h1.trans_lt ENNReal.ofReal_lt_top).ne
        have hlo_r : ((M_r - m_r) / 2) * c_vol ^ (1 / p) ≤
            (∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y) - m_r) 0 ^ p)).toReal ^ (1 / p) := by
          have ht := ENNReal.toReal_mono hint_fin hlo_int
          rw [ENNReal.toReal_ofReal (by positivity)] at ht
          have hrt := Real.rpow_le_rpow (by positivity) ht (by positivity : (0 : ℝ) ≤ 1 / p)
          rwa [Real.mul_rpow (by positivity) hcvol_pos.le,
            ← Real.rpow_mul (by linarith), mul_one_div_cancel hp.ne', Real.rpow_one] at hrt
        have hF_bd := hF_scale f (fun _ ↦ le_rfl)
        have hsr_le : s_r ≤ r := by
          dsimp [s_r]; exact div_le_self hr.1.le (by linarith [hsqn_ge1])
        have hcomb :
            (M_r - m_r) / 2 * c_vol ^ (1 / p) ≤ C_h * (m' - m_r + δ + c_f * (r * F_all)) := by
          have h1 := hlo_r.trans hwh.2.2.2
          have h2 : c_f * (s_r * F_all) ≤ c_f * (r * F_all) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr_le hFall_nn) hcf_pos.le
          have h3 := mul_le_mul_of_nonneg_left hF_bd hcf_pos.le
          have hsum : m' - m_r + δ + c_f * (s_r * F_all) ≤
              m' - m_r + δ + c_f * (r * F_all) := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have hdiv : θ * (M_r - m_r) ≤ m' - m_r + δ + c_f * (r * F_all) := by
          have hCh_pos : 0 < C_h := by linarith
          have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hCh_pos.le)
          have hl : C_h⁻¹ * ((M_r - m_r) / 2 * c_vol ^ (1 / p)) = θ * (M_r - m_r) := by
            dsimp [θ]; rw [Real.rpow_neg hcvol_pos.le]
            field_simp [hCh_pos.ne', (Real.rpow_pos_of_pos hcvol_pos (1 / p)).ne']
          have hr : C_h⁻¹ * (C_h * (m' - m_r + δ + c_f * (r * F_all))) =
            m' - m_r + δ + c_f * (r * F_all) :=
            inv_mul_cancel_left₀ hCh_pos.ne' _
          rw [hl, hr] at hmul; exact hmul
        have hCf_eq : c_f * (r * F_all) ≤ C_f * r := by
          have hnn : 0 ≤ c_f * (r * F_all) := mul_nonneg hcf_pos.le (mul_nonneg hr.1.le hFall_nn)
          dsimp [C_f]; linarith
        linarith
      have hm_lb : θ * (M_r - m_r) - C_f * r ≤ m' - m_r := by
        by_contra hlt; push Not at hlt
        set δ := (θ * (M_r - m_r) - ((m' - m_r) + C_f * r)) / 2
        have hstep := hfor δ (by dsimp [δ]; linarith)
        dsimp [δ] at hstep; linarith
      dsimp [ω]; linarith [hM'M]
    · have hfor : ∀ δ > 0, M_r - M' + δ ≥ θ * (M_r - m_r) - C_f * r := by
        intro δ hδ
        obtain ⟨x_near, hx_near, hux_gt⟩ : ∃ x ∈ B_half, M' - δ ≤ u x := by
          by_contra hnot; push Not at hnot
          have hle : sSup (u '' B_half) ≤ M' - δ :=
            csSup_le hne_sr (by rintro _ ⟨x, hx, rfl⟩; exact (hnot x hx).le)
          linarith
        let y₀ : Fin n → ℝ := unitCenter n + s_r⁻¹ • (x_near - z₀)
        have hΨy₀ : Ψ y₀ = x_near := by
          dsimp [Ψ, y₀]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hsr.ne',
            one_smul, add_sub_cancel]
        have hy₀_cube : y₀ ∈ unitCube n := fun i _ ↦ by
          have hlt : euclNorm (x_near - z₀) < σ * r := by simpa [B_half, euclBall] using hx_near
          have hci : |s_r⁻¹ * (x_near i - z₀ i)| < 1 / 2 := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hsr)]
            have h1 := ((norm_le_pi_norm (x_near - z₀) i).trans (norm_le_euclNorm _)).trans_lt hlt
            have heq : s_r⁻¹ * (σ * r) = 1 / 2 := by
              dsimp [s_r, σ]; field_simp [hr.1.ne', hsqn_pos.ne']; ring
            have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hsr)
            exact hmul.trans_eq heq
          exact ⟨by dsimp [y₀, unitCenter]; linarith [(abs_lt.mp hci).1],
            by dsimp [y₀, unitCenter]; linarith [(abs_lt.mp hci).2]⟩
        have hsuper_v2 : IsPucciViscSuper lam Lam (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))
            (fun y ↦ M_r - u (Ψ y)) (fun y ↦ s_r ^ 2 * (-f (Ψ y))) := by
          have hneg := hsol.2.2.neg_super hll
          have h1 := hneg.comp_affine hll one_pos hsr (c := z₀ - s_r • unitCenter n) hmap_aff
          have h2 := h1.sub_const (-M_r)
          have heq_fn : (fun y ↦ 1 * (-u) ((z₀ - s_r • unitCenter n) + s_r • y) - -M_r) =
              fun y ↦ M_r - u (Ψ y) := funext fun y ↦ by
            simp only [one_mul, Pi.neg_apply, sub_neg_eq_add]
            rw [show (z₀ - s_r • unitCenter n) + s_r • y = Ψ y by module]; ring
          have heq_f : (fun y ↦ 1 * s_r ^ 2 * (-f) ((z₀ - s_r • unitCenter n) + s_r • y)) =
              fun y ↦ s_r ^ 2 * (-f (Ψ y)) := funext fun y ↦ by
            simp only [one_mul, Pi.neg_apply]
            rw [show (z₀ - s_r • unitCenter n) + s_r • y = Ψ y by module]
          rwa [heq_fn, heq_f] at h2
        have hwh := krylov_safonov_weak_harnack_visc hn hlam hll
          (by linarith [hM'M] : 0 ≤ M_r - M' + δ)
          hp hp_lt (u := fun y ↦ M_r - u (Ψ y)) (f := fun y ↦ s_r ^ 2 * (-f (Ψ y))) (x₀ := y₀)
          (continuousOn_const.sub (hcont.comp hΨ_cont.continuousOn hΨ_cl_R))
          (continuousOn_const.mul (hf_cont.comp hΨ_cont.continuousOn hΨ_cl_R).neg)
          hsuper_v2
          (fun y hy ↦ by
            have : ∀ z ∈ closure (euclBall z₀ r), u z ≤ M_r := fun z hz ↦ by
              have hc := hcont.mono (closure_mono fun x hx ↦
                lt_of_lt_of_le hx hr.2)
              have hlim : Tendsto (fun j : ℕ ↦ z₀ + (1 - 1 / ((j : ℝ) + 2)) • (z - z₀))
                  atTop (𝓝 z) := by
                have h1 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
                  tendsto_const_nhds.sub
                    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                      (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                        change 1 / (((j + 1 : ℕ) : ℝ) + 1) = 1 / ((j : ℝ) + 2)
                        push_cast; ring)
                have h2 := (tendsto_const_nhds (x := z₀)).add (h1.smul_const (z - z₀))
                simpa [sub_zero, one_smul, add_sub_cancel] using h2
              have hz_le : euclNorm (z - z₀) ≤ r := closure_minimal
                (fun x hx ↦ (by simpa [euclBall] using hx : euclNorm (x - z₀) < r).le)
                (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
                  continuous_const) hz
              have hmem_j : ∀ j : ℕ,
                  z₀ + (1 - 1 / ((j : ℝ) + 2)) • (z - z₀) ∈ euclBall z₀ r := fun j ↦ by
                change euclNorm (z₀ + (1 - 1 / ((j : ℝ) + 2)) • (z - z₀) - z₀) < r
                rw [add_sub_cancel_left, ks_euclNorm_smul]
                have h1 : 0 < 1 / ((j : ℝ) + 2) := by positivity
                have h2 : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
                rw [abs_of_pos (by linarith)]
                by_cases h0 : euclNorm (z - z₀) = 0
                · rw [h0, mul_zero]; exact hr.1
                · have := lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm h0); nlinarith
              exact le_of_tendsto ((hc z hz).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
                  (Filter.Eventually.of_forall fun j ↦ subset_closure (hmem_j j))))
                (Filter.Eventually.of_forall fun j ↦ hM_ge _ (hmem_j j))
            linarith [this (Ψ y) (hΨ_cl y hy)])
          (measurable_const.sub (hu_meas.comp hΨ_cont.measurable))
          hy₀_cube (by rw [hΨy₀]; linarith)
        have hlo_int : ENNReal.ofReal (((M_r - m_r) / 2) ^ p * c_vol) ≤
            ∫⁻ y in unitCube n, ENNReal.ofReal (max (M_r - u (Ψ y)) 0 ^ p) := by
          calc ENNReal.ofReal (((M_r - m_r) / 2) ^ p * c_vol)
              = ENNReal.ofReal (((M_r - m_r) / 2) ^ p) * ENNReal.ofReal c_vol :=
                  ENNReal.ofReal_mul (by positivity)
            _ ≤ ENNReal.ofReal (((M_r - m_r) / 2) ^ p) * volume S_lo :=
                  mul_le_mul_of_nonneg_left hlo_big bot_le
            _ = ∫⁻ _y in S_lo, ENNReal.ofReal (((M_r - m_r) / 2) ^ p) :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ y in S_lo, ENNReal.ofReal (max (M_r - u (Ψ y)) 0 ^ p) :=
                  lintegral_mono_ae ((ae_restrict_mem ((measurableSet_unitCube n).inter
                    ((hu_meas.comp hΨ_cont.measurable) measurableSet_Iic))).mono fun y hy ↦
                      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith)
                        (le_max_of_le_left (by
                          have : u (Ψ y) ≤ mid := hy.2
                          dsimp [mid] at this; linarith)) hp.le))
            _ ≤ ∫⁻ y in unitCube n, ENNReal.ofReal (max (M_r - u (Ψ y)) 0 ^ p) :=
                  lintegral_mono_set fun _ hy ↦ hy.1
        have hint_fin : (∫⁻ y in unitCube n, ENNReal.ofReal (max (M_r - u (Ψ y)) 0 ^ p)) ≠ ⊤ := by
          have h1 : ∫⁻ y in unitCube n, ENNReal.ofReal (max (M_r - u (Ψ y)) 0 ^ p) ≤
              ∫⁻ _y in unitCube n, ENNReal.ofReal ((M_r - m_r) ^ p) :=
            lintegral_mono_ae ((ae_restrict_mem (measurableSet_unitCube n)).mono fun y hy ↦ by
              have hy_ball : y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)) := by
                change euclNorm (y - unitCenter n) < 8 * Real.sqrt (n : ℝ)
                have hsq : euclSq (y - unitCenter n) ≤ (n : ℝ) := by
                  unfold euclSq dotProduct
                  calc ∑ i : Fin n, (y i - unitCenter n i) * (y i - unitCenter n i)
                      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                          have hi := hy i (mem_univ i); dsimp [unitCenter]; nlinarith [hi.1, hi.2]
                    _ = (n : ℝ) := by simp
                have : euclNorm (y - unitCenter n) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
                linarith
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
                (max_le (by linarith [hm_le (Ψ y) (hΨ_mem y hy_ball)]) (by linarith)) hp.le))
          rw [setLIntegral_const, volume_unitCube, mul_one] at h1
          exact (h1.trans_lt ENNReal.ofReal_lt_top).ne
        have hlo_r : ((M_r - m_r) / 2) * c_vol ^ (1 / p) ≤
            (∫⁻ y in unitCube n, ENNReal.ofReal (max (M_r - u (Ψ y)) 0 ^ p)).toReal ^ (1 / p) := by
          have ht := ENNReal.toReal_mono hint_fin hlo_int
          rw [ENNReal.toReal_ofReal (by positivity)] at ht
          have hrt := Real.rpow_le_rpow (by positivity) ht (by positivity : (0 : ℝ) ≤ 1 / p)
          rwa [Real.mul_rpow (by positivity) hcvol_pos.le,
            ← Real.rpow_mul (by linarith), mul_one_div_cancel hp.ne', Real.rpow_one] at hrt
        have hF_bd := hF_scale (fun x ↦ -f x) (fun x ↦ by rw [abs_neg])
        have hsr_le : s_r ≤ r := by dsimp [s_r]; exact div_le_self hr.1.le (by linarith [hsqn_ge1])
        have hcomb :
            (M_r - m_r) / 2 * c_vol ^ (1 / p) ≤ C_h * (M_r - M' + δ + c_f * (r * F_all)) := by
          have h1 := hlo_r.trans hwh.2.2.2
          have h2 : c_f * (s_r * F_all) ≤ c_f * (r * F_all) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr_le hFall_nn) hcf_pos.le
          have h3 := mul_le_mul_of_nonneg_left hF_bd hcf_pos.le
          have hsum : m' - m_r + δ + c_f * (s_r * F_all) ≤
              m' - m_r + δ + c_f * (r * F_all) := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have hdiv : θ * (M_r - m_r) ≤ M_r - M' + δ + c_f * (r * F_all) := by
          have hCh_pos : 0 < C_h := by linarith
          have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hCh_pos.le)
          have hl : C_h⁻¹ * ((M_r - m_r) / 2 * c_vol ^ (1 / p)) = θ * (M_r - m_r) := by
            dsimp [θ]; rw [Real.rpow_neg hcvol_pos.le]
            field_simp [hCh_pos.ne', (Real.rpow_pos_of_pos hcvol_pos (1 / p)).ne']
          have hr : C_h⁻¹ * (C_h * (M_r - M' + δ + c_f * (r * F_all))) =
            M_r - M' + δ + c_f * (r * F_all) :=
            inv_mul_cancel_left₀ hCh_pos.ne' _
          rw [hl, hr] at hmul; exact hmul
        have hCf_eq : c_f * (r * F_all) ≤ C_f * r := by
          have hnn : 0 ≤ c_f * (r * F_all) := mul_nonneg hcf_pos.le (mul_nonneg hr.1.le hFall_nn)
          dsimp [C_f]; linarith
        linarith
      have hM_ub : θ * (M_r - m_r) - C_f * r ≤ M_r - M' := by
        by_contra hlt; push Not at hlt
        set δ := (θ * (M_r - m_r) - ((M_r - M') + C_f * r)) / 2
        have hstep := hfor δ (by dsimp [δ]; linarith)
        dsimp [δ] at hstep; linarith
      dsimp [ω]; linarith [hmm']
  have hdec := holder_osc_geom_decay hσ0 hσ1 hθ0 hθ1 hα0 hα1 hgap hR hCf_nn hmono hshrink
  set K_f := 2 * c_f / (σ ^ α - (1 - θ))
  set C_osc := σ ^ (-α) * max 1 K_f
  have hden : 0 < σ ^ α - (1 - θ) := sub_pos.mpr hgap
  have hCosc_pos : 0 < C_osc := by
    have : 0 < max 1 K_f := lt_of_lt_of_le one_pos (le_max_left _ _); positivity
  refine ⟨α, C_osc, hα0, hα1, hCosc_pos, fun r hr ↦ ?_⟩
  have hωR_nn : 0 ≤ ω R := by
    have h1 : sInf (u '' euclBall z₀ R) ≤ u z₀ := csInf_le hu_bdd_lo ⟨z₀, mem_euclBall_self hR, rfl⟩
    have h2 : u z₀ ≤ sSup (u '' euclBall z₀ R) := le_csSup hu_bdd_hi ⟨z₀, mem_euclBall_self hR, rfl⟩
    dsimp [ω]; linarith
  have hmax_le : max (ω R) (C_f * R / (σ ^ α - (1 - θ))) ≤ max 1 K_f * (ω R + R * F_all) := by
    refine max_le ?_ ?_
    · calc ω R = 1 * ω R := (one_mul _).symm
        _ ≤ max 1 K_f * (ω R + R * F_all) :=
            mul_le_mul (le_max_left _ _) (by linarith [mul_nonneg hR.le hFall_nn])
              hωR_nn (le_trans zero_le_one (le_max_left _ _))
    · calc C_f * R / (σ ^ α - (1 - θ)) = K_f * (R * F_all) := by dsimp [C_f, K_f]; ring
        _ ≤ max 1 K_f * (ω R + R * F_all) :=
            mul_le_mul (le_max_right _ _) (by linarith [hωR_nn])
              (mul_nonneg hR.le hFall_nn) (le_trans zero_le_one (le_max_left _ _))
  calc ω r ≤ (σ ^ (-α) * max (ω R) (C_f * R / (σ ^ α - (1 - θ)))) * (r / R) ^ α := hdec r hr
    _ ≤ (σ ^ (-α) * (max 1 K_f * (ω R + R * F_all))) * (r / R) ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity))
          (Real.rpow_nonneg (div_nonneg hr.1.le hR.le) α)
    _ = C_osc * (ω R + R * F_all) * (r / R) ^ α := by dsimp [C_osc]; ring

end ViscosityWeakHarnackAndHolder

end OptimizationDynamics.PDE.Viscosity
