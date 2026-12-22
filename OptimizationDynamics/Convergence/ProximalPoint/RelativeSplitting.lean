/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.ProximalPoint.HPE
public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Convergence.ProximalPoint.Inexact
import OptimizationDynamics.Dynamics.Splitting.DavisYin
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance

/-!
# Inexact Davis–Yin splitting and relative-error forward–backward splitting

This module completes the operator-splitting weak convergence theory on arbitrary real Hilbert
spaces:

* `inexactDavisYin_weak_convergence`: weak convergence of inexact three-operator Davis–Yin
  splitting ([davis2017]) with summable step perturbations, including asymptotic shadow agreement
  `‖JB (x n) - JA (reflected JB (x n) - γ • C (JB (x n)))‖ → 0`.
* `inexactDavisYin_per_operator_weak_convergence`: weak convergence when the three sub-operations
  `JA`, `JB`, and `C` are each evaluated with separate summable errors.
* `IsRelErrorFBSeq` and `relativeErrorForwardBackward_weak_convergence`: unextrapolated
  relative-error forward–backward splitting with `ε`-enlargement `v k ∈ A^{ε k}(y k)`, relative
  error `‖lam k • (v k + F (x k)) + y k - x k‖ ^ 2 + 2 * lam k * ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2`,
  and stepsizes `0 < c ≤ lam k ≤ b < 2 * β * (1 - σ ^ 2)` (reducing to classical forward–backward
  `lam k < 2 * β` when `σ = 0`).
* `relativeErrorForwardBackwardHPE_weak_convergence_and_rates`: extragradient forward–backward
  HPE reduction inheriting both weak convergence and `O(1 / N)` ergodic / `O(1 / √N)` pointwise
  rates directly from `HPE`.
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section InexactDavisYin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Inexact three-operator Davis–Yin splitting under summable errors.**
For monotone operators `A, B` with total `γ`-resolvents `JA, JB`, a `β`-cocoercive operator `C`,
stepsize `0 < γ < 2 * β`, and nonempty zero set `((A + B) + C).zeros`, any sequence satisfying
`‖x (n + 1) - davisYinStep γ JA JB C (x n)‖ ≤ ε n` with `0 ≤ ε n` and `Summable ε` converges
weakly to a fixed point `p` whose shadow `JB p` is a zero of `A + B + C`, and satisfies asymptotic
shadow agreement `‖JB (x n) - JA (reflected JB (x n) - γ • C (JB (x n)))‖ → 0`.

This statement differs from [davis2017] Theorem 2.1 by taking constant stepsize `0 < γ < 2 * β`
and unrelaxed iterations with explicit summable additive step perturbations. -/
@[main_result, cite davis2017 "Theorem 2.1, inexact three-operator Davis–Yin splitting"
  (relation := adapted),
  convergence (problem := cocoercive) (algorithm := davisYin) (mode := lastIterate)]
theorem inexactDavisYin_weak_convergence
    {A B : SetValuedOperator H} {JA JB C : H → H} {γ β : ℝ}
    (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hC : IsCocoerciveOn β (fun x ↦ innerSL ℝ (C x)) univ)
    (hγ : 0 < γ) (hstep : γ < 2 * β)
    (hzero : ((A.add B).add (SetValuedOperator.ofFunction C)).zeros.Nonempty)
    {x : ℕ → H} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    (hx : ∀ n, ‖x (n + 1) - Splitting.davisYinStep γ JA JB C (x n)‖ ≤ ε n) :
    (∃ p ∈ fixedPoints (Splitting.davisYinStep γ JA JB C),
      JB p ∈ ((A.add B).add (SetValuedOperator.ofFunction C)).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p))) ∧
      Tendsto (fun n ↦ ‖x n - Splitting.davisYinStep γ JA JB C (x n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖JB (x n) - JA (reflected JB (x n) - γ • C (JB (x n)))‖) atTop (𝓝 0) := by
  obtain ⟨p₀, hp₀⟩ := hzero
  obtain ⟨q, hq, _⟩ := Splitting.exists_davisYin_eq_self_of_mem_zeros hA hB hJA hJB hγ hp₀
  have hT := Splitting.isAveraged_davisYin hA hB hJA hJB hC hγ hstep
  obtain ⟨⟨p, hp, hlim⟩, hres⟩ := inexactAveraged_weak_convergence hT ⟨q, hq⟩ hε0 hε hx
  have hshadow_eq (n : ℕ) :
      ‖JB (x n) - JA (reflected JB (x n) - γ • C (JB (x n)))‖ =
        ‖x n - Splitting.davisYinStep γ JA JB C (x n)‖ := by
    rw [show Splitting.davisYinStep γ JA JB C (x n) =
        x n + JA (reflected JB (x n) - γ • C (JB (x n))) - JB (x n) from rfl,
      show x n - (x n + JA (reflected JB (x n) - γ • C (JB (x n))) - JB (x n)) =
        JB (x n) - JA (reflected JB (x n) - γ • C (JB (x n))) by abel]
  have hshadow : Tendsto (fun n ↦ ‖JB (x n) - JA (reflected JB (x n) - γ • C (JB (x n)))‖)
      atTop (𝓝 0) := by
    simpa only [hshadow_eq] using hres
  exact ⟨⟨p, hp, Splitting.davisYin_shadow_mem_zeros hJA hJB hγ (mem_fixedPoints_iff.mp hp), hlim⟩,
    hres, hshadow⟩

/-- **Inexact Davis–Yin splitting with separate per-operator errors ([davis2017]).**
If the three inner evaluations `yB n ≈ JB (x n)`, `wC n ≈ C (yB n)`, and
`yA n ≈ JA (2 yB n - x n - γ wC n)` incur summable errors `δB, δC, δA`, the composite step
`x (n + 1) = x n + yA n - yB n` converges weakly to a Davis–Yin fixed point whose `JB`-shadow
lies in `((A + B) + C).zeros`. -/
@[cite davis2017 "Inexact Davis–Yin with per-operator errors" (relation := generalizes),
  nolint taxonomy]
theorem inexactDavisYin_per_operator_weak_convergence
    {A B : SetValuedOperator H} {JA JB C : H → H} {γ β : ℝ}
    (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hC : IsCocoerciveOn β (fun x ↦ innerSL ℝ (C x)) univ)
    (hγ : 0 < γ) (hstep : γ < 2 * β)
    (hzero : ((A.add B).add (SetValuedOperator.ofFunction C)).zeros.Nonempty)
    {x yB wC yA : ℕ → H} {δA δB δC : ℕ → ℝ}
    (hδA0 : ∀ n, 0 ≤ δA n) (hδB0 : ∀ n, 0 ≤ δB n) (hδC0 : ∀ n, 0 ≤ δC n)
    (hδA : Summable δA) (hδB : Summable δB) (hδC : Summable δC)
    (hyB : ∀ n, ‖yB n - JB (x n)‖ ≤ δB n)
    (hwC : ∀ n, ‖wC n - C (yB n)‖ ≤ δC n)
    (hyA : ∀ n, ‖yA n - JA ((2 : ℝ) • yB n - x n - γ • wC n)‖ ≤ δA n)
    (hupd : ∀ n, x (n + 1) = x n + yA n - yB n) :
    (∃ p ∈ fixedPoints (Splitting.davisYinStep γ JA JB C),
      JB p ∈ ((A.add B).add (SetValuedOperator.ofFunction C)).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p))) ∧
      Tendsto (fun n ↦ ‖JB (x n) - JA (reflected JB (x n) - γ • C (JB (x n)))‖) atTop (𝓝 0) := by
  have hβ : 0 < β := by linarith
  have hC_lip (u w : H) : ‖C u - C w‖ ≤ β⁻¹ * ‖u - w‖ := by
    have hc := isCocoerciveOn_innerSL_iff.mp hC (mem_univ u) (mem_univ w)
    by_cases h0 : ‖C u - C w‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖C u - C w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : β * ‖C u - C w‖ ^ 2 ≤ ‖C u - C w‖ * ‖u - w‖ :=
        hc.trans (real_inner_le_norm _ _)
      have h2 : β * ‖C u - C w‖ ≤ ‖u - w‖ :=
        le_of_mul_le_mul_left (by nlinarith only [h1]) hpos
      exact (le_inv_mul_iff₀ hβ).mpr h2
  have hJA_lip (u w : H) : ‖JA u - JA w‖ ≤ ‖u - w‖ :=
    (hJA.firmlyNonexpansive hA hγ.le).norm_sub_le u w
  let ε : ℕ → ℝ := fun n ↦ δA n + (3 + γ * β⁻¹) * δB n + γ * δC n
  have hε0 : ∀ n, 0 ≤ ε n := fun n ↦ by
    dsimp [ε]
    have := hδA0 n; have := hδB0 n; have := hδC0 n
    positivity
  have hε : Summable ε :=
    (hδA.add (hδB.mul_left (3 + γ * β⁻¹))).add (hδC.mul_left γ)
  have hx (n : ℕ) : ‖x (n + 1) - Splitting.davisYinStep γ JA JB C (x n)‖ ≤ ε n := by
    let u₁ := (2 : ℝ) • yB n - x n - γ • wC n
    let u₂ := reflected JB (x n) - γ • C (JB (x n))
    have hdiff : x (n + 1) - Splitting.davisYinStep γ JA JB C (x n) =
        (yA n - JA u₁) + (JA u₁ - JA u₂) - (yB n - JB (x n)) := by
      rw [hupd n, Splitting.davisYinStep]
      dsimp [u₁, u₂]
      abel
    have harg : u₁ - u₂ = (2 : ℝ) • (yB n - JB (x n)) - γ • ((wC n - C (yB n)) +
        (C (yB n) - C (JB (x n)))) := by
      dsimp [u₁, u₂, reflected]
      module
    have hu_norm : ‖u₁ - u₂‖ ≤ (2 + γ * β⁻¹) * δB n + γ * δC n := by
      rw [harg]
      have h1 := norm_sub_le ((2 : ℝ) • (yB n - JB (x n)))
        (γ • ((wC n - C (yB n)) + (C (yB n) - C (JB (x n)))))
      rw [norm_smul, Real.norm_of_nonneg zero_le_two,
        norm_smul, Real.norm_of_nonneg hγ.le] at h1
      have h2 := norm_add_le (wC n - C (yB n)) (C (yB n) - C (JB (x n)))
      have h3 := (hC_lip (yB n) (JB (x n))).trans
        (mul_le_mul_of_nonneg_left (hyB n) (inv_nonneg.mpr hβ.le))
      have h4 := hyB n
      have h5 := hwC n
      nlinarith [hγ, h2, h3, h4, h5]
    rw [hdiff]
    have htri := (norm_sub_le ((yA n - JA u₁) + (JA u₁ - JA u₂)) (yB n - JB (x n))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    have hJA_bd := (hJA_lip u₁ u₂).trans hu_norm
    dsimp [ε]
    linarith [hyA n, hyB n, htri, hJA_bd]
  obtain ⟨h1, _, h3⟩ := inexactDavisYin_weak_convergence hA hB hJA hJB hC hγ hstep hzero hε0 hε hx
  exact ⟨h1, h3⟩

end InexactDavisYin

section RelativeErrorForwardBackward

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An unextrapolated **relative-error forward–backward splitting** sequence for `A + F` using
the `ε`-enlargement `A^{ε k}(y k)`, relative error criterion
`‖lam k • (v k + F (x k)) + y k - x k‖ ^ 2 + 2 * lam k * ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2`, and
update `x (k + 1) = x k - lam k • (v k + F (x k))`. When `σ = 0` and `ε k = 0`, this reduces to
exact forward–backward splitting `x (k + 1) = J_{lam k A}(x k - lam k • F (x k))`. -/
def IsRelErrorFBSeq (A : SetValuedOperator H) (F : H → H) (σ : ℝ)
    (lam ε : ℕ → ℝ) (x y v : ℕ → H) : Prop :=
  (∀ k, 0 < lam k) ∧
  (∀ k, 0 ≤ ε k) ∧
  (∀ k, v k ∈ A.enlargement (ε k) (y k)) ∧
  (∀ k, ‖lam k • (v k + F (x k)) + y k - x k‖ ^ 2 + 2 * lam k * ε k ≤
    σ ^ 2 * ‖y k - x k‖ ^ 2) ∧
  (∀ k, x (k + 1) = x k - lam k • (v k + F (x k)))

/-- Fundamental one-step Lyapunov inequality for relative-error forward–backward splitting with
parameter `α > 0`:
`‖x (k + 1) - z‖ ^ 2 + (1 - σ ^ 2 - lam k / (2 * α * β)) * ‖y k - x k‖ ^ 2 +`
`2 * lam k * β * (1 - α) * ‖F (x k) - F z‖ ^ 2 ≤ ‖x k - z‖ ^ 2`. -/
@[folklore, nolint taxonomy]
theorem relErrorFB_one_step_le {A : SetValuedOperator H} {F : H → H} {σ β α : ℝ}
    {lam ε : ℕ → ℝ} {x y v : ℕ → H}
    (hF : IsCocoerciveOn β (fun u ↦ innerSL ℝ (F u)) univ) (hβ : 0 < β) (hα : 0 < α)
    (hr : IsRelErrorFBSeq A F σ lam ε x y v)
    {z : H} (hz : z ∈ (A.add (SetValuedOperator.ofFunction F)).zeros) (k : ℕ) :
    ‖x (k + 1) - z‖ ^ 2 +
        (1 - σ ^ 2 - lam k / (2 * α * β)) * ‖y k - x k‖ ^ 2 +
        2 * lam k * β * (1 - α) * ‖F (x k) - F z‖ ^ 2 ≤
      ‖x k - z‖ ^ 2 := by
  have hlam : 0 < lam k := hr.1 k
  obtain ⟨u, hu, w, hw, hzero⟩ := hz
  change w = F z at hw
  subst hw
  have hu_eq : u = -F z := eq_neg_of_add_eq_zero_left hzero
  subst hu_eq
  have hmono : -ε k ≤ ⟪v k + F z, y k - z⟫_ℝ := by
    have h := hr.2.2.1 k hu
    simpa only [sub_neg_eq_add] using h
  have hc : β * ‖F (x k) - F z‖ ^ 2 ≤ ⟪F (x k) - F z, x k - z⟫_ℝ :=
    isCocoerciveOn_innerSL_iff.mp hF (mem_univ (x k)) (mem_univ z)
  have hcross : 2 * ⟪F (x k) - F z, x k - y k⟫_ℝ ≤
      2 * α * β * ‖F (x k) - F z‖ ^ 2 + (1 / (2 * α * β)) * ‖y k - x k‖ ^ 2 := by
    have hcs := real_inner_le_norm (F (x k) - F z) (x k - y k)
    rw [norm_sub_rev (x k) (y k)] at hcs
    have hsq : 0 ≤ (Real.sqrt (2 * α * β) * ‖F (x k) - F z‖ -
        ‖y k - x k‖ / Real.sqrt (2 * α * β)) ^ 2 := sq_nonneg _
    have hpos : 0 < 2 * α * β := by positivity
    have hsq_pos : 0 < Real.sqrt (2 * α * β) := Real.sqrt_pos.mpr hpos
    have hdiv : (‖y k - x k‖ / Real.sqrt (2 * α * β)) ^ 2 =
        (1 / (2 * α * β)) * ‖y k - x k‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hpos.le]; ring
    have hmul : (Real.sqrt (2 * α * β) * ‖F (x k) - F z‖) ^ 2 =
        2 * α * β * ‖F (x k) - F z‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
    have hmid : 2 * (Real.sqrt (2 * α * β) * ‖F (x k) - F z‖) *
        (‖y k - x k‖ / Real.sqrt (2 * α * β)) =
        2 * ‖F (x k) - F z‖ * ‖y k - x k‖ := by
      field_simp [hsq_pos.ne']
    nlinarith [hcs, hsq, hdiv, hmul, hmid]
  set g := v k + F (x k)
  have hrel := hr.2.2.2.1 k
  have hexp1 : ‖x (k + 1) - z‖ ^ 2 =
      ‖x k - z‖ ^ 2 - 2 * lam k * ⟪g, x k - z⟫_ℝ + ‖lam k • g‖ ^ 2 := by
    rw [hr.2.2.2.2 k, show x k - lam k • g - z = (x k - z) - lam k • g by abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x k - z) g]
    ring
  have hsplit1 : ⟪g, x k - z⟫_ℝ = ⟪g, y k - z⟫_ℝ - ⟪g, y k - x k⟫_ℝ := by
    rw [← inner_sub_right, show (y k - z) - (y k - x k) = x k - z by abel]
  have hsplit2 : ⟪g, y k - z⟫_ℝ =
      ⟪v k + F z, y k - z⟫_ℝ + ⟪F (x k) - F z, x k - z⟫_ℝ -
        ⟪F (x k) - F z, x k - y k⟫_ℝ := by
    have h1 : g = (v k + F z) + (F (x k) - F z) := by dsimp [g]; abel
    have h2 : y k - z = (x k - z) - (x k - y k) := by abel
    calc ⟪g, y k - z⟫_ℝ
        = ⟪(v k + F z) + (F (x k) - F z), y k - z⟫_ℝ := by rw [h1]
      _ = ⟪v k + F z, y k - z⟫_ℝ + ⟪F (x k) - F z, y k - z⟫_ℝ := inner_add_left _ _ _
      _ = ⟪v k + F z, y k - z⟫_ℝ + ⟪F (x k) - F z, (x k - z) - (x k - y k)⟫_ℝ := by rw [h2]
      _ = ⟪v k + F z, y k - z⟫_ℝ + (⟪F (x k) - F z, x k - z⟫_ℝ - ⟪F (x k) - F z, x k - y k⟫_ℝ) := by
          rw [inner_sub_right (F (x k) - F z)]
      _ = _ := by ring
  have hexp2 : ‖lam k • g + y k - x k‖ ^ 2 =
      ‖lam k • g‖ ^ 2 + 2 * lam k * ⟪g, y k - x k⟫_ℝ + ‖y k - x k‖ ^ 2 := by
    rw [show lam k • g + y k - x k = lam k • g + (y k - x k) by abel,
      norm_add_sq_real, real_inner_smul_left]
    ring
  have hmono_sc := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * lam k)
  have hc_sc := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * lam k)
  have hcr_sc := mul_le_mul_of_nonneg_left hcross hlam.le
  have hdiv_eq : lam k * ((1 / (2 * α * β)) * ‖y k - x k‖ ^ 2) =
      (lam k / (2 * α * β)) * ‖y k - x k‖ ^ 2 := by ring
  nlinarith [hexp1, hsplit1, hsplit2, hexp2, hrel, hmono_sc, hc_sc, hcr_sc, hdiv_eq]

/-- **Weak convergence of relative-error forward–backward splitting ([combettes2004]).**
For a maximally monotone operator `A`, a `β`-cocoercive operator `F` (`β > 0`), relative error
`σ ∈ [0, 1)`, and stepsizes `0 < c ≤ lam k ≤ b < 2 * β * (1 - σ ^ 2)` (recovering `lam k < 2 * β`
when `σ = 0`), the unextrapolated relative-error forward–backward iterates `(x k)` and proximal
points `(y k)` both converge weakly to a zero of `A + F`, with `‖y k - x k‖ → 0` and `ε k → 0`. -/
@[main_result, cite combettes2004 "Relative-error forward–backward splitting"
  (relation := generalizes),
  convergence (problem := cocoercive) (algorithm := forwardBackward) (mode := lastIterate)]
theorem relativeErrorForwardBackward_weak_convergence [CompleteSpace H]
    {A : SetValuedOperator H} {F : H → H} {β : ℝ}
    (hA : A.IsMaximallyMonotone)
    (hF : IsCocoerciveOn β (fun u ↦ innerSL ℝ (F u)) univ) (hβ : 0 < β)
    {σ c b : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hc : 0 < c) (hb : b < 2 * β * (1 - σ ^ 2))
    {lam ε : ℕ → ℝ} {x y v : ℕ → H}
    (hr : IsRelErrorFBSeq A F σ lam ε x y v)
    (hlam_lo : ∀ k, c ≤ lam k) (hlam_hi : ∀ k, lam k ≤ b)
    (hzero : (A.add (SetValuedOperator.ofFunction F)).zeros.Nonempty) :
    (∃ z ∈ (A.add (SetValuedOperator.ofFunction F)).zeros,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z))) ∧
    Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) ∧
    Tendsto ε atTop (𝓝 0) := by
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hratio_lt : b / (2 * β * (1 - σ ^ 2)) < 1 := (div_lt_one (by positivity)).mpr hb
  let α : ℝ := (1 + max 0 (b / (2 * β * (1 - σ ^ 2)))) / 2
  have hα_pos : 0 < α := by
    dsimp [α]
    have : 0 ≤ max 0 (b / (2 * β * (1 - σ ^ 2))) := le_max_left _ _
    linarith
  have hα_lt1 : α < 1 := by
    dsimp [α]
    have : max 0 (b / (2 * β * (1 - σ ^ 2))) < 1 := max_lt zero_lt_one hratio_lt
    linarith
  have hα_gt : b / (2 * β * (1 - σ ^ 2)) < α := by
    dsimp [α]
    have h1 : b / (2 * β * (1 - σ ^ 2)) ≤ max 0 (b / (2 * β * (1 - σ ^ 2))) := le_max_right _ _
    have h2 : max 0 (b / (2 * β * (1 - σ ^ 2))) < 1 := max_lt zero_lt_one hratio_lt
    linarith
  let κ : ℝ := 1 - σ ^ 2 - b / (2 * α * β)
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    have h1 : b < α * (2 * β * (1 - σ ^ 2)) := (div_lt_iff₀ (by positivity)).mp hα_gt
    have h2 : b / (2 * α * β) < 1 - σ ^ 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  let η : ℝ := 2 * c * β * (1 - α)
  have hη_pos : 0 < η := by positivity
  have hstep_z (z : H) (hz : z ∈ (A.add (SetValuedOperator.ofFunction F)).zeros) (k : ℕ) :
      ‖x (k + 1) - z‖ ^ 2 + κ * ‖y k - x k‖ ^ 2 + η * ‖F (x k) - F z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
    have h1 := relErrorFB_one_step_le hF hβ hα_pos hr hz k
    have hκ_le : κ ≤ 1 - σ ^ 2 - lam k / (2 * α * β) := by
      dsimp [κ]
      have : lam k / (2 * α * β) ≤ b / (2 * α * β) :=
        div_le_div_of_nonneg_right (hlam_hi k) (by positivity)
      linarith
    have hη_le : η ≤ 2 * lam k * β * (1 - α) := by
      dsimp [η]
      have h1m : 0 ≤ 1 - α := by linarith
      nlinarith [hlam_lo k, mul_nonneg hβ.le h1m]
    nlinarith [mul_le_mul_of_nonneg_right hκ_le (sq_nonneg ‖y k - x k‖),
      mul_le_mul_of_nonneg_right hη_le (sq_nonneg ‖F (x k) - F z‖)]
  have hfejer : FejerMonotone x (A.add (SetValuedOperator.ofFunction F)).zeros := fun z hz k ↦ by
    have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
      nlinarith [hstep_z z hz k, mul_nonneg hκ_pos.le (sq_nonneg ‖y k - x k‖),
        mul_nonneg hη_pos.le (sq_nonneg ‖F (x k) - F z‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  obtain ⟨z₀, hz₀⟩ := hzero
  have hsum_both :
      Summable (fun k ↦ ‖y k - x k‖ ^ 2) ∧ Summable (fun k ↦ ‖F (x k) - F z₀‖ ^ 2) := by
    have htel (N : ℕ) :
        κ * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 + η * ∑ k ∈ range N, ‖F (x k) - F z₀‖ ^ 2 ≤
          ‖x 0 - z₀‖ ^ 2 := by
      have hind : ∀ M : ℕ, ‖x M - z₀‖ ^ 2 + κ * ∑ k ∈ range M, ‖y k - x k‖ ^ 2 +
          η * ∑ k ∈ range M, ‖F (x k) - F z₀‖ ^ 2 ≤ ‖x 0 - z₀‖ ^ 2 := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          linarith [hstep_z z₀ hz₀ m]
      linarith [hind N, sq_nonneg ‖x N - z₀‖]
    constructor
    · refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖x 0 - z₀‖ ^ 2 / κ) fun N ↦ ?_
      rw [le_div_iff₀ hκ_pos]
      have hnn : 0 ≤ η * ∑ k ∈ range N, ‖F (x k) - F z₀‖ ^ 2 :=
        mul_nonneg hη_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [htel N]
    · refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖x 0 - z₀‖ ^ 2 / η) fun N ↦ ?_
      rw [le_div_iff₀ hη_pos]
      have hnn : 0 ≤ κ * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 :=
        mul_nonneg hκ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [htel N]
  have hdisp : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    simpa using hsum_both.1.tendsto_atTop_zero.sqrt
  have hF_lim : Tendsto (fun k ↦ F (x k)) atTop (𝓝 (F z₀)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hsum_both.2.tendsto_atTop_zero.sqrt)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ hr.2.1 k) (fun k ↦ ?_)
      (by simpa using hsum_both.1.tendsto_atTop_zero.const_mul (σ ^ 2 / (2 * c)))
    have hrel := hr.2.2.2.1 k
    have h1 : 2 * c * ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2 := by
      have : 2 * c * ε k ≤ 2 * lam k * ε k := by nlinarith [hlam_lo k, hr.2.1 k]
      linarith [sq_nonneg ‖lam k • (v k + F (x k)) + y k - x k‖]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hvF_lim : Tendsto (fun k ↦ ‖v k + F (x k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hdisp.const_mul ((1 + σ) / c))
    have hrel := hr.2.2.2.1 k
    have hres_sq : ‖lam k • (v k + F (x k)) + y k - x k‖ ^ 2 ≤ (σ * ‖y k - x k‖) ^ 2 := by
      rw [mul_pow]; nlinarith [hr.1 k, hr.2.1 k]
    have hres : ‖lam k • (v k + F (x k)) + y k - x k‖ ≤ σ * ‖y k - x k‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ0 (norm_nonneg _))).mp hres_sq
    have htri : lam k * ‖v k + F (x k)‖ ≤
        ‖lam k • (v k + F (x k)) + y k - x k‖ + ‖y k - x k‖ := by
      have heq : lam k • (v k + F (x k)) =
          (lam k • (v k + F (x k)) + y k - x k) - (y k - x k) := by abel
      have hnorm : ‖lam k • (v k + F (x k))‖ ≤
          ‖lam k • (v k + F (x k)) + y k - x k‖ + ‖y k - x k‖ := by
        calc ‖lam k • (v k + F (x k))‖
            = ‖(lam k • (v k + F (x k)) + y k - x k) - (y k - x k)‖ := congrArg norm heq
          _ ≤ ‖lam k • (v k + F (x k)) + y k - x k‖ + ‖y k - x k‖ := norm_sub_le _ _
      rwa [norm_smul, Real.norm_of_nonneg (hr.1 k).le] at hnorm
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [hlam_lo k, norm_nonneg (v k + F (x k))]
  have hv_lim : Tendsto v atTop (𝓝 (-F z₀)) := by
    have h1 : Tendsto (fun k ↦ v k + F (x k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hvF_lim
    simpa only [add_sub_cancel_right, zero_sub] using h1.sub hF_lim
  have hweak_x : ∃ z ∈ (A.add (SetValuedOperator.ofFunction F)).zeros,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    refine hfejer.weak_convergence ⟨z₀, hz₀⟩ fun φ hφ p hp ↦ ?_
    have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (y (φ k))) atTop (𝓝 (toWeakSpace ℝ H p)) := by
      rw [tendsto_toWeakSpace_iff_forall_tendsto_inner]
      intro w
      have hx_in := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hp w
      have hdiff_in : Tendsto (fun k ↦ ⟪y (φ k) - x (φ k), w⟫_ℝ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_)
          (by simpa using (hdisp.comp hφ.tendsto_atTop).mul_const ‖w‖)
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
      simpa only [inner_sub_left, sub_add_cancel, zero_add] using hdiff_in.add hx_in
    have hmem_A : -F z₀ ∈ A p := hA.mem_of_tendsto_enlargement hy_weak
      (hv_lim.comp hφ.tendsto_atTop) (hε_lim.comp hφ.tendsto_atTop) (fun k ↦ hr.2.2.1 (φ k))
    have hFp : F p = F z₀ := by
      have hlim_lhs : Tendsto (fun k ↦ β * ‖F (x (φ k)) - F p‖ ^ 2) atTop
          (𝓝 (β * ‖F z₀ - F p‖ ^ 2)) :=
        (((hF_lim.comp hφ.tendsto_atTop).sub_const (F p)).norm.pow 2).const_mul β
      have hlim_rhs : Tendsto (fun k ↦ ⟪F (x (φ k)) - F p, x (φ k) - p⟫_ℝ) atTop (𝓝 0) := by
        obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto_toWeakSpace hp).subset_closedBall p
        have h1 : Tendsto (fun k ↦ ⟪F (x (φ k)) - F z₀, x (φ k) - p⟫_ℝ) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun k ↦ ?_)
            (by simpa using ((hF_lim.comp hφ.tendsto_atTop).sub_const (F z₀)).norm.mul_const R)
          rw [Real.norm_eq_abs]
          have hbd : ‖x (φ k) - p‖ ≤ R := by
            simpa only [Metric.mem_closedBall, dist_eq_norm] using hR (mem_range_self k)
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hbd (norm_nonneg _))
        have h2 : Tendsto (fun k ↦ ⟪F z₀ - F p, x (φ k) - p⟫_ℝ) atTop (𝓝 0) := by
          have hw := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hp (F z₀ - F p)
          simpa only [inner_sub_left, sub_self, real_inner_comm _ (F z₀ - F p)] using
            hw.sub_const ⟪p, F z₀ - F p⟫_ℝ
        have heq (k : ℕ) : ⟪F (x (φ k)) - F p, x (φ k) - p⟫_ℝ =
            ⟪F (x (φ k)) - F z₀, x (φ k) - p⟫_ℝ + ⟪F z₀ - F p, x (φ k) - p⟫_ℝ := by
          rw [← inner_add_left, sub_add_sub_cancel]
        simp_rw [heq]
        simpa only [zero_add] using h1.add h2
      have hle : β * ‖F z₀ - F p‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Eventually.of_forall fun k ↦
          isCocoerciveOn_innerSL_iff.mp hF (mem_univ (x (φ k))) (mem_univ p))
      have hsq0 : ‖F z₀ - F p‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle hβ) (sq_nonneg _)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
    exact ⟨-F z₀, hmem_A, F p, rfl, by rw [hFp, neg_add_cancel]⟩
  obtain ⟨z, hz, hx_z⟩ := hweak_x
  have hy_z : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    rw [tendsto_toWeakSpace_iff_forall_tendsto_inner]
    intro w
    have hx_in := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hx_z w
    have hdiff_in : Tendsto (fun k ↦ ⟪y k - x k, w⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hdisp.mul_const ‖w‖)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    simpa only [inner_sub_left, sub_add_cancel, zero_add] using hdiff_in.add hx_in
  exact ⟨⟨z, hz, hx_z, hy_z⟩, hdisp, hε_lim⟩

/-- **Extragradient forward–backward HPE reduction ([solodov1999]).**
When `F` is `β`-cocoercive (`L = β⁻¹`), `v k ∈ A^{ε k}(y k)`, and the forward–backward relative
error satisfies
`‖lam k • (v k + F (x k)) + y k - x k‖ ^ 2 + 2 * lam k * ε k ≤ σ₁ ^ 2 * ‖y k - x k‖ ^ 2`
with `lam k ≤ θ * β` and `σ₁ + θ < 1`, the extragradient step
`x (k + 1) = x k - lam k • (v k + F (y k))`
is directly an HPE sequence for `A + F` with constant `σ = σ₁ + θ`, inheriting weak convergence,
`O(1 / √N)` pointwise, and `O(1 / N)` ergodic complexity from `HPE`. -/
@[cite solodov1999 "Extragradient forward–backward reduction to HPE" (relation := generalizes),
  nolint taxonomy]
theorem isHPESeq_forwardBackward_extragradient {A : SetValuedOperator H} {F : H → H} {β : ℝ}
    (hF : IsCocoerciveOn β (fun u ↦ innerSL ℝ (F u)) univ) (hβ : 0 < β)
    {σ₁ θ : ℝ} (hσ₁ : 0 ≤ σ₁) (hθ : 0 ≤ θ)
    {lam ε : ℕ → ℝ} {x y v : ℕ → H}
    (hlam_pos : ∀ k, 0 < lam k) (hlam_hi : ∀ k, lam k ≤ θ * β)
    (hε0 : ∀ k, 0 ≤ ε k) (hv : ∀ k, v k ∈ A.enlargement (ε k) (y k))
    (hrel : ∀ k, ‖lam k • (v k + F (x k)) + y k - x k‖ ^ 2 + 2 * lam k * ε k ≤
      σ₁ ^ 2 * ‖y k - x k‖ ^ 2)
    (hupd : ∀ k, x (k + 1) = x k - lam k • (v k + F (y k))) :
    IsHPESeq (A.add (SetValuedOperator.ofFunction F)) (σ₁ + θ) lam ε x y
      (fun k ↦ v k + F (y k)) := by
  have hF_lip (u w : H) : ‖F u - F w‖ ≤ β⁻¹ * ‖u - w‖ := by
    have hc := isCocoerciveOn_innerSL_iff.mp hF (mem_univ u) (mem_univ w)
    by_cases h0 : ‖F u - F w‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖F u - F w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : β * ‖F u - F w‖ ^ 2 ≤ ‖F u - F w‖ * ‖u - w‖ :=
        hc.trans (real_inner_le_norm _ _)
      have h2 : β * ‖F u - F w‖ ≤ ‖u - w‖ :=
        le_of_mul_le_mul_left (by nlinarith only [h1]) hpos
      exact (le_inv_mul_iff₀ hβ).mpr h2
  refine ⟨hlam_pos, hε0, ?_, ?_, hupd⟩
  · intro k z w hw
    obtain ⟨u, hu, fz, hfz, rfl⟩ := hw
    change fz = F z at hfz
    subst hfz
    have hA_en := hv k hu
    have hF_mono : 0 ≤ ⟪F (y k) - F z, y k - z⟫_ℝ :=
      (mul_nonneg hβ.le (sq_nonneg _)).trans
        (isCocoerciveOn_innerSL_iff.mp hF (mem_univ (y k)) (mem_univ z))
    have hsplit : ⟪v k + F (y k) - (u + F z), y k - z⟫_ℝ =
        ⟪v k - u, y k - z⟫_ℝ + ⟪F (y k) - F z, y k - z⟫_ℝ := by
      rw [show v k + F (y k) - (u + F z) = (v k - u) + (F (y k) - F z) by abel, inner_add_left]
    linarith
  · intro k
    let e := lam k • (v k + F (x k)) + y k - x k
    have he_eq : lam k • (v k + F (y k)) + y k - x k = e + lam k • (F (y k) - F (x k)) := by
      dsimp [e]; module
    have hF_bd : ‖lam k • (F (y k) - F (x k))‖ ≤ θ * ‖y k - x k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
      calc lam k * ‖F (y k) - F (x k)‖
          ≤ (θ * β) * (β⁻¹ * ‖y k - x k‖) :=
            mul_le_mul (hlam_hi k) (hF_lip _ _) (norm_nonneg _) (mul_nonneg hθ hβ.le)
        _ = θ * ‖y k - x k‖ := by field_simp [hβ.ne']
    have htri : ‖e + lam k • (F (y k) - F (x k))‖ ≤ ‖e‖ + θ * ‖y k - x k‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl hF_bd)
    have hsq1 : ‖e + lam k • (F (y k) - F (x k))‖ ^ 2 ≤ (‖e‖ + θ * ‖y k - x k‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    have he_le : ‖e‖ ≤ σ₁ * ‖y k - x k‖ := by
      have h1 : ‖e‖ ^ 2 ≤ (σ₁ * ‖y k - x k‖) ^ 2 := by
        rw [mul_pow]; nlinarith [hrel k, hlam_pos k, hε0 k]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ₁ (norm_nonneg _))).mp h1
    rw [he_eq]
    have hcross : 2 * ‖e‖ * (θ * ‖y k - x k‖) ≤ 2 * σ₁ * θ * ‖y k - x k‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right he_le (mul_nonneg hθ (norm_nonneg (y k - x k)))
      linarith
    have hrel_k : ‖e‖ ^ 2 + 2 * lam k * ε k ≤ σ₁ ^ 2 * ‖y k - x k‖ ^ 2 := hrel k
    nlinarith [hsq1, hcross, hrel_k, sq_nonneg (θ * ‖y k - x k‖)]

end RelativeErrorForwardBackward

end OptimizationDynamics
