/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalAlternating.KL
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual coupled proximal alternating paths

The quadratic has coupled block minima, a noncritical start, a compact initial sublevel,
and an actual power KL inequality. Its first constructed pair checks that the second
block uses the new first coordinate. The convergence theorem supplies its own whole path
and critical limit, with no energy-continuity or trajectory witnesses passed as input.
-/

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace
open OptimizationDynamics OptimizationDynamics.Prox OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.ProximalAlternating

private def Q (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2
private def X (p : ℝ × ℝ) : ℝ →L[ℝ] ℝ := (2 * p.1 - p.2) • ContinuousLinearMap.id ℝ ℝ
private def Y (p : ℝ × ℝ) : ℝ →L[ℝ] ℝ := (2 * p.2 - p.1) • ContinuousLinearMap.id ℝ ℝ
private def D (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (X p).comp (.fst ℝ ℝ ℝ) + (Y p).comp (.snd ℝ ℝ ℝ)

private lemma Q_derivative (p : ℝ × ℝ) : HasFDerivAt Q (D p) p := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  convert! ((hx.pow 2).sub (hx.mul hy)).add (hy.pow 2) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [D, X, Y]
  ring

private lemma Q_continuous : Continuous Q :=
  continuous_iff_continuousAt.mpr fun p ↦ (Q_derivative p).continuousAt

private lemma Q_nonneg (p : ℝ × ℝ) : 0 ≤ Q p := by
  dsimp only [Q]
  nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

private lemma cross_bound (x y₁ y₂ : ℝ) : ‖X (x, y₂) - X (x, y₁)‖ ≤ 1 * ‖y₂ - y₁‖ := by
  rw [X, X, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  simp only [Real.norm_eq_abs, one_mul]
  rw [show (2 * x - y₂) - (2 * x - y₁) = -(y₂ - y₁) by ring, abs_neg]

private lemma critical_Q {p : ℝ × ℝ}
    (hp : (0 : (ℝ × ℝ) →L[ℝ] ℝ) ∈ limitingSubdiff (fun p ↦ (Q p : EReal)) p) : p = 0 := by
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (g := Q) (by unfold Q; fun_prop),
    (Q_derivative p).fderiv, mem_singleton_iff] at hp
  have hx := congrArg (fun ξ : (ℝ × ℝ) →L[ℝ] ℝ ↦ ξ (1, 0)) hp
  have hy := congrArg (fun ξ : (ℝ × ℝ) →L[ℝ] ℝ ↦ ξ (0, 1)) hp
  simp [D, X, Y] at hx hy
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

private lemma Q_power_kl :
    SatisfiesSubdiffKLOn (fun p ↦ (Q p : EReal)) univ 0 1 (lojasiewiczProfile 1 (1 / 2)) := by
  refine ⟨isDesingularizingOn_lojasiewiczProfile one_pos one_pos (by norm_num),
    fun p _ _ _ hp ξ hξ ↦ ?_⟩
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (g := Q) (by unfold Q; fun_prop),
    (Q_derivative p).fderiv, mem_singleton_iff] at hξ
  subst ξ
  have hpos : 0 < Q p := by simpa only [EReal.toReal_coe] using hp.1
  have ha : ‖2 * p.1 - p.2‖ ≤ ‖D p‖ := by
    calc _ = ‖D p (1, 0)‖ := by simp [D, X, Y]
      _ ≤ ‖D p‖ * ‖((1, 0) : ℝ × ℝ)‖ := (D p).le_opNorm _
      _ = ‖D p‖ := by norm_num [Prod.norm_def]
  have hb : ‖2 * p.2 - p.1‖ ≤ ‖D p‖ := by
    calc _ = ‖D p (0, 1)‖ := by simp [D, X, Y]
      _ ≤ ‖D p‖ * ‖((0, 1) : ℝ × ℝ)‖ := (D p).le_opNorm _
      _ = ‖D p‖ := by norm_num [Prod.norm_def]
  have ha₂ : (2 * p.1 - p.2) ^ 2 ≤ ‖D p‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ha
  have hb₂ : (2 * p.2 - p.1) ^ 2 ≤ ‖D p‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb
  have hbound : Q p ≤ ‖D p‖ ^ 2 := by
    dsimp only [Q]
    nlinarith only [ha₂, hb₂, sq_nonneg (p.1 - p.2)]
  have hsqrt : Real.sqrt (Q p) ≤ ‖D p‖ := (Real.sqrt_le_left (norm_nonneg _)).mpr hbound
  simp only [EReal.toReal_coe, sub_zero]
  rw [deriv_lojasiewiczProfile (by norm_num) hpos, one_mul,
    Real.rpow_neg (Q_nonneg p), ← Real.sqrt_eq_rpow, ← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr (by simpa only [one_mul] using hsqrt)

private lemma Q_kl_zero : HasLocalSubdiffKLAt (fun p ↦ (Q p : EReal)) 0 := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, univ, univ_mem,
    1, lojasiewiczProfile 1 (1 / 2), ?_⟩
  simpa only [Q, Prod.fst_zero, Prod.snd_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
    add_zero, EReal.toReal_coe] using Q_power_kl

private lemma compact_Q_sublevel : IsCompact {p : ℝ × ℝ | Q p ≤ 9} := by
  apply (isCompact_closedBall (0 : ℝ × ℝ) 5).of_isClosed_subset
    (isClosed_le Q_continuous continuous_const)
  intro p hp
  change Q p ≤ 9 at hp
  have hx : |p.1| ≤ 5 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    dsimp only [Q] at hp
    nlinarith only [hp, sq_nonneg (p.1 - p.2), sq_nonneg p.2])
  have hy : |p.2| ≤ 5 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    dsimp only [Q] at hp
    nlinarith only [hp, sq_nonneg (p.1 - p.2), sq_nonneg p.1])
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le hx hy

-- Exact first pair of the CONSTRUCTED trajectory, with both blocks changing.
example : ∃ x : ℕ → ℝ × ℝ, x 0 = (3, 0) ∧ x 1 = (1, 1 / 3) ∧
    ∀ n, Splitting.IsProximalAlternatingUpdate (fun p ↦ (Q p : EReal)) 1 1
      (x n) (x (n + 1)) := by
  obtain ⟨x, hx, hd⟩ := proximalAlternating_trajectory_exists
    (φ := fun p ↦ (Q p : EReal)) (α := 1) (β := 1) (3, 0)
    one_pos one_pos (fun p ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (continuous_coe_real_ereal.comp Q_continuous).lowerSemicontinuous
    ⟨0, fun p ↦ by exact_mod_cast Q_nonneg p⟩
  have hu := (hd 0).1
  rw [hx] at hu
  have hmin₁ : IsLocalMin (fun r : ℝ ↦ r ^ 2 + (r - 3) ^ 2 / 2) (x 1).1 := by
    refine Eventually.of_forall fun r ↦ ?_
    have hh := hu.1.2 (show r ∈ {r : ℝ | (Q (r, 0) : EReal) ≠ ⊤} from EReal.coe_ne_top _)
    change proximalObjective 1 (fun r ↦ (Q (r, 0) : EReal).toReal) 3 (x 1).1 ≤
      proximalObjective 1 (fun r ↦ (Q (r, 0) : EReal).toReal) 3 r at hh
    simp only [EReal.toReal_coe] at hh
    simpa [proximalObjective, Q, Real.norm_eq_abs, sq_abs] using hh
  have hd₁ : HasDerivAt (fun r : ℝ ↦ r ^ 2 + (r - 3) ^ 2 / 2) (3 * (x 1).1 - 3) (x 1).1 := by
    convert! ((hasDerivAt_id (x 1).1).pow 2).add
      ((((hasDerivAt_id (x 1).1).sub_const 3).pow 2).div_const 2) using 1
    simp only [id_eq]
    ring
  have hx₁ : (x 1).1 = 1 := by linarith only [hmin₁.hasDerivAt_eq_zero hd₁]
  have hmin₂ : IsLocalMin (fun r : ℝ ↦ 1 - r + r ^ 2 + r ^ 2 / 2) (x 1).2 := by
    refine Eventually.of_forall fun r ↦ ?_
    have hh := hu.2.2
      (show r ∈ {r : ℝ | (Q ((x 1).1, r) : EReal) ≠ ⊤} from EReal.coe_ne_top _)
    change proximalObjective 1 (fun r ↦ (Q ((x 1).1, r) : EReal).toReal) 0 (x 1).2 ≤
      proximalObjective 1 (fun r ↦ (Q ((x 1).1, r) : EReal).toReal) 0 r at hh
    simp only [EReal.toReal_coe] at hh
    simpa [proximalObjective, Q, Real.norm_eq_abs, sq_abs, hx₁] using hh
  have hd₂ : HasDerivAt (fun r : ℝ ↦ 1 - r + r ^ 2 + r ^ 2 / 2)
      (3 * (x 1).2 - 1) (x 1).2 := by
    convert! (((hasDerivAt_const (x 1).2 (1 : ℝ)).sub (hasDerivAt_id (x 1).2)).add
      ((hasDerivAt_id (x 1).2).pow 2)).add
      (((hasDerivAt_id (x 1).2).pow 2).div_const 2) using 1
    simp only [id_eq]
    ring
  have hx₂ : (x 1).2 = 1 / 3 := by linarith only [hmin₂.hasDerivAt_eq_zero hd₂]
  exact ⟨x, hx, Prod.ext hx₁ hx₂, fun n ↦ (hd n).1⟩

-- The full theorem constructs a path and its critical limit from a noncritical start.
example : ∃ x : ℕ → ℝ × ℝ, x 0 = (3, 0) ∧
    (∀ n, Splitting.IsProximalAlternatingUpdate (fun p ↦ (Q p : EReal)) 1 1
      (x n) (x (n + 1))) ∧
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧ Tendsto x atTop (𝓝 0) := by
  have hK : IsCompact {p : ℝ × ℝ | (Q p : EReal) ≤ (Q (3, 0) : EReal)} := by
    simpa only [EReal.coe_le_coe_iff, Q, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero,
      show (3 : ℝ) ^ 2 = 9 by norm_num] using compact_Q_sublevel
  obtain ⟨x, hx, hu, hs, z, _, hlim, hcrit, _⟩ :=
    proximalAlternating_trajectory_tendsto_of_compact_sublevel
      (g := fun _ : ℝ ↦ (0 : EReal)) (f := fun _ : ℝ ↦ (0 : EReal))
      (Q := Q) (X := X) (Y := Y) (α := 1) (β := 1) (L := 1) (3, 0)
      one_pos one_pos zero_le_one (fun _ ↦ EReal.zero_ne_bot) (fun _ ↦ EReal.zero_ne_bot)
      (by simp) lowerSemicontinuous_const lowerSemicontinuous_const
      ⟨0, fun p ↦ by simpa only [zero_add] using EReal.coe_le_coe_iff.mpr (Q_nonneg p)⟩
      Q_derivative cross_bound (by simpa only [zero_add] using hK)
      (fun z hz ↦ by
        simp only [zero_add] at hz ⊢
        simpa only [critical_Q hz] using Q_kl_zero)
  have hz : z = 0 := critical_Q (by simpa only [zero_add] using hcrit)
  exact ⟨x, hx, by simpa only [zero_add] using hu, hs, hz ▸ hlim⟩

private def S : Set ℝ := {0, 1}
private def penalty : ℝ → EReal := Sᶜ.indicator (fun _ ↦ ⊤)
private def R (p : ℝ × ℝ) : ℝ := (p.1 - p.2) ^ 2
private def U (p : ℝ × ℝ) : ℝ →L[ℝ] ℝ := (2 * (p.1 - p.2)) • ContinuousLinearMap.id ℝ ℝ
private def V (p : ℝ × ℝ) : ℝ →L[ℝ] ℝ := (2 * (p.2 - p.1)) • ContinuousLinearMap.id ℝ ℝ
private def discreteEnergy (p : ℝ × ℝ) : EReal := penalty p.1 + penalty p.2 + (R p : EReal)

private lemma penalty_bot (r : ℝ) : penalty r ≠ ⊥ := by
  classical
  by_cases hr : r ∈ S <;> simp [penalty, hr]

private lemma penalty_nonneg (r : ℝ) : 0 ≤ penalty r := by
  classical
  by_cases hr : r ∈ S <;> simp [penalty, hr]

private lemma penalty_lsc : LowerSemicontinuous penalty :=
  (show IsCompact S from isCompact_singleton.insert (0 : ℝ)).isClosed.isOpen_compl
    |>.lowerSemicontinuous_indicator (le_top : (0 : EReal) ≤ ⊤)

private lemma finite_components {p : ℝ × ℝ} (hp : discreteEnergy p ≠ ⊤) : p ∈ S ×ˢ S := by
  have hs : penalty p.1 + penalty p.2 ≠ ⊤ := fun ht ↦ hp (by
    rw [discreteEnergy, ht, EReal.top_add_coe])
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hgt : penalty p.1 = ⊤ := by simp [penalty, hn]
    exact hs (hgt ▸ EReal.top_add_iff_ne_bot.mpr (penalty_bot p.2))
  · by_contra hn
    have hft : penalty p.2 = ⊤ := by simp [penalty, hn]
    exact hs (hft ▸ EReal.add_top_iff_ne_bot.mpr (penalty_bot p.1))

private lemma discrete_values {p : ℝ × ℝ} (hp : discreteEnergy p ≠ ⊤) :
    discreteEnergy p = 0 ∨ discreteEnergy p = 1 := by
  obtain ⟨hx, hy⟩ := finite_components hp
  simp only [S, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    norm_num [discreteEnergy, penalty, S, R, hx, hy]

private lemma discrete_kl {p : ℝ × ℝ} (hp : discreteEnergy p ≠ ⊤) :
    HasLocalSubdiffKLAt discreteEnergy p := by
  refine ⟨EReal.add_ne_bot_iff.mpr
      ⟨EReal.add_ne_bot_iff.mpr ⟨penalty_bot _, penalty_bot _⟩, EReal.coe_ne_bot _⟩,
    hp, univ, univ_mem, 1 / 2, id, isDesingularizingOn_id (by norm_num),
    fun w _ _ hw hval _ _ ↦ ?_⟩
  rcases discrete_values hp with hpval | hpval <;>
    rcases discrete_values hw with hwval | hwval <;> norm_num [hpval, hwval] at hval

private lemma R_derivative (p : ℝ × ℝ) :
    HasFDerivAt R ((U p).comp (.fst ℝ ℝ ℝ) + (V p).comp (.snd ℝ ℝ ℝ)) p := by
  convert! ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub hasFDerivAt_snd).pow 2 using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [U, V]
  ring

private lemma R_cross (x y₁ y₂ : ℝ) : ‖U (x, y₂) - U (x, y₁)‖ ≤ 2 * ‖y₂ - y₁‖ := by
  rw [U, U, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  simp only [Real.norm_eq_abs]
  rw [show 2 * (x - y₂) - 2 * (x - y₁) = -2 * (y₂ - y₁) by ring, abs_mul]
  norm_num

-- This finite effective domain is nonconvex, despite compactness and lower semicontinuity.
example : ¬ Convex ℝ {p : ℝ × ℝ | discreteEnergy p ≠ ⊤} := by
  intro hc
  have hh := hc (show (0, 0) ∈ {p | discreteEnergy p ≠ ⊤} by
      change discreteEnergy (0, 0) ≠ ⊤
      rw [discreteEnergy, show penalty 0 = 0 by norm_num [penalty, S], zero_add, zero_add]
      exact EReal.coe_ne_top _)
    (show (1, 1) ∈ {p | discreteEnergy p ≠ ⊤} by
      change discreteEnergy (1, 1) ≠ ⊤
      rw [discreteEnergy, show penalty 1 = 0 by norm_num [penalty, S], zero_add, zero_add]
      exact EReal.coe_ne_top _)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [discreteEnergy, penalty, S, R] at hh

-- Both nonsmooth terms are infinite off disconnected domains. No energy continuity is supplied.
example : ∃ x : ℕ → ℝ × ℝ, x 0 = (1, 0) ∧
    (∀ n, Splitting.IsProximalAlternatingUpdate discreteEnergy 2 2 (x n) (x (n + 1))) ∧
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
    ∃ z ∈ S ×ˢ S, Tendsto x atTop (𝓝 z) ∧
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) ∈ limitingSubdiff discreteEnergy z := by
  have hinit : discreteEnergy (1, 0) = 1 := by norm_num [discreteEnergy, penalty, S, R]
  have hK_eq : {p | discreteEnergy p ≤ discreteEnergy (1, 0)} = S ×ˢ S := by
    ext p
    constructor
    · intro hp
      change discreteEnergy p ≤ discreteEnergy (1, 0) at hp
      apply finite_components
      intro ht
      rw [ht, hinit] at hp
      exact EReal.coe_ne_top (1 : ℝ) (top_le_iff.mp hp)
    · rintro ⟨hx, hy⟩
      simp only [S, mem_insert_iff, mem_singleton_iff] at hx hy
      change discreteEnergy p ≤ discreteEnergy (1, 0)
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        norm_num [discreteEnergy, penalty, S, R, hx, hy]
  have hK : IsCompact {p | discreteEnergy p ≤ discreteEnergy (1, 0)} := by
    rw [hK_eq]
    exact (isCompact_singleton.insert (0 : ℝ)).prod (isCompact_singleton.insert (0 : ℝ))
  obtain ⟨x, hx, hu, hs, z, hz, hlim, hzero, _⟩ :=
    proximalAlternating_trajectory_tendsto_of_compact_sublevel
      (g := penalty) (f := penalty) (Q := R) (X := U) (Y := V)
      (α := 2) (β := 2) (L := 2) (1, 0)
      (by norm_num) (by norm_num) (by norm_num) penalty_bot penalty_bot
      (by change discreteEnergy (1, 0) ≠ ⊤; rw [hinit]; exact EReal.coe_ne_top (1 : ℝ))
      penalty_lsc penalty_lsc
      ⟨0, fun p ↦ add_nonneg (add_nonneg (penalty_nonneg p.1) (penalty_nonneg p.2))
        (EReal.coe_le_coe_iff.mpr (sq_nonneg (p.1 - p.2)))⟩
      R_derivative R_cross hK (fun _ hc ↦ discrete_kl hc.2.1)
  exact ⟨x, hx, hu, hs, z, hK_eq ▸ hz, hlim, hzero⟩

end OptimizationDynamicsTest.ProximalAlternating
