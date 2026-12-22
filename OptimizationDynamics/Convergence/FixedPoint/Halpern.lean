/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FixedPoint.Halpern
public import OptimizationDynamics.Prox.Projection
import Mathlib.Dynamics.FixedPoints.Topology
import OptimizationDynamics.Dynamics.FixedPoint.Demiclosed
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.RobbinsSiegmund
import OptimizationDynamics.Sequences.Descent

/-!
# Strong convergence of Halpern iteration

For vanishing anchoring weights with divergent sum and summable total variation,
the Hilbert-space iterates converge in norm to the projection of the anchor onto
the fixed-point set.
-/

public section

open Function Filter Set Topology Bornology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}

private theorem tendsto_zero_of_weighted_descent {V a r : ℕ → ℝ}
    (hV : ∀ n, 0 ≤ V n) (ha : ∀ n, 0 ≤ a n) (hasum : ¬ Summable a)
    (hr : ∀ n, 0 ≤ r n) (hrsum : Summable r)
    (hstep : ∀ n, V (n + 1) + a n * V n ≤ V n + r n) :
    Tendsto V atTop (𝓝 0) := by
  have hp n := mul_nonneg (ha n) (hV n)
  obtain ⟨l, hl⟩ := deterministicRobbinsSiegmund_convergence hV hp hr hrsum hstep
  exact tendsto_zero_of_not_summable_of_summable_mul hV ha hasum hl
    (summable_of_add_le_add hV hp hr hrsum hstep)

/-- **Wittmann's strong convergence theorem for Halpern iteration.** If the anchor
weights in `[0,1]` vanish, have divergent sum and have summable successive
differences in absolute value, the iterates converge in norm to the fixed point
nearest the anchor. This is the whole-space case of [wittmann1992]. -/
@[main_result, cite wittmann1992 "Strong convergence theorem" (relation := specializes),
  convergence (problem := general) (algorithm := halpern) (mode := lastIterate)]
theorem halpern_strong_convergence [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc 0 1)
    (hα0 : Tendsto α atTop (𝓝 0)) (hαsum : ¬ Summable α)
    (hαvar : Summable fun n ↦ |α (n + 1) - α n|) (u : H) :
    Tendsto (halpern T α u) atTop (𝓝 (metricProjection (fixedPoints T) u)) := by
  let p := metricProjection (fixedPoints T) u
  have hclosed := isClosed_fixedPoints hT.continuous
  have hP := isMetricProjection_metricProjection hfix hclosed.isComplete
    (convex_fixedPoints_of_nonexpansive hT)
  have hp : T p = p := mem_fixedPoints_iff.mp (hP.mem u)
  let x := halpern T α u
  let C := ‖u - p‖
  let a := fun n ↦ α n
  have ha (n : ℕ) : 0 ≤ a n := (hα n).1
  have h₁ (n : ℕ) : 0 ≤ 1 - a n := sub_nonneg.mpr (hα n).2
  have hTnorm (w : H) : ‖T w - p‖ ≤ ‖w - p‖ := by
    simpa [dist_eq_norm, hp] using hT.dist_le_mul w p
  have hx (n : ℕ) : x (n + 1) - p = a n • (u - p) + (1 - a n) • (T (x n) - p) := by
    change halpern T α u (n + 1) - p = _
    rw [halpern_succ]
    dsimp only [a, x]
    module
  have hb (n : ℕ) : ‖x n - p‖ ≤ C := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hx]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha n), Real.norm_of_nonneg (h₁ n)]
      calc
        a n * C + (1 - a n) * ‖T (x n) - p‖ ≤ a n * C + (1 - a n) * C :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ((hTnorm (x n)).trans ih) (h₁ n))
        _ = C := by ring
  have hu (n : ℕ) : ‖u - T (x n)‖ ≤ 2 * C := by
    have h := (norm_sub_le_norm_sub_add_norm_sub u p (T (x n)))
    rw [norm_sub_rev p] at h
    linarith [(hTnorm (x n)).trans (hb n)]
  let d := fun n ↦ ‖x (n + 1) - x n‖
  have hd : Tendsto d atTop (𝓝 0) := by
    apply tendsto_zero_of_weighted_descent (a := fun n ↦ a (n + 1))
      (r := fun n ↦ 2 * C * |a (n + 1) - a n|) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ha (n + 1)) (fun hs ↦ hαsum ((summable_nat_add_iff 1).mp hs))
      (fun _ ↦ by positivity) (hαvar.mul_left (2 * C))
    intro n
    have he : x (n + 2) - x (n + 1) =
        (a (n + 1) - a n) • (u - T (x n)) + (1 - a (n + 1)) • (T (x (n + 1)) - T (x n)) := by
      calc
        _ = (x (n + 2) - p) - (x (n + 1) - p) := by abel
        _ = _ := by rw [hx (n + 1), hx n]; module
    have h := norm_add_le ((a (n + 1) - a n) • (u - T (x n)))
      ((1 - a (n + 1)) • (T (x (n + 1)) - T (x n)))
    rw [← he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (h₁ (n + 1))] at h
    have hTx : ‖T (x (n + 1)) - T (x n)‖ ≤ d n := by
      simpa [dist_eq_norm, d] using hT.dist_le_mul (x (n + 1)) (x n)
    have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left (hu n) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hTx (h₁ (n + 1))))
    change d (n + 1) ≤ _ at h'
    linarith
  have hr : Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ d n + a n * (2 * C)) atTop (𝓝 0) := by
      simpa only [zero_mul, add_zero] using hd.add (hα0.mul_const (2 * C))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    have he : x (n + 1) - T (x n) = a n • (u - T (x n)) := by
      calc
        _ = (x (n + 1) - p) - (T (x n) - p) := by abel
        _ = _ := by rw [hx]; module
    calc
      ‖x n - T (x n)‖ ≤ ‖x n - x (n + 1)‖ + ‖x (n + 1) - T (x n)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [norm_sub_rev (x n), he, norm_smul, Real.norm_of_nonneg (ha n)]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hu n) (ha n))
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ⟪u - p, x n - p⟫_ℝ ≤ ε := by
    by_contra hn
    have hf : ∃ᶠ n in atTop, ε < ⟪u - p, x n - p⟫_ℝ := by
      simpa only [Filter.Frequently, not_lt] using hn
    obtain ⟨s, hs, hsε⟩ := subseq_forall_of_frequently
      (x := (id : ℕ → ℕ)) (p := fun n ↦ ε < ⟪u - p, x n - p⟫_ℝ) tendsto_id hf
    have hbounded : IsBounded (range fun n ↦ x (s n)) := by
      refine (Metric.isBounded_closedBall (x := p) (r := C)).subset ?_
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hb (s n)
    obtain ⟨q, t, ht, hq⟩ :=
      NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbounded
    have hqfix := mem_fixedPoints_iff.mpr (demiclosednessPrinciple
      hT hq (hr.comp (hs.comp ht.tendsto_atTop)))
    have hqp : ⟪u - p, q - p⟫_ℝ ≤ 0 := hP.inner_sub_apply_le_zero u hqfix
    have hi := (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq (u - p)).sub_const ⟪p, u - p⟫_ℝ
    have hj : Tendsto (fun n ↦ ⟪u - p, x (s (t n)) - p⟫_ℝ) atTop
        (𝓝 ⟪u - p, q - p⟫_ℝ) := by
      simpa only [inner_sub_left, real_inner_comm _ (u - p)] using hi
    exact hε.not_ge ((ge_of_tendsto' hj fun n ↦ (hsε (t n)).le).trans hqp)
  let V := fun n ↦ ‖x n - p‖ ^ 2
  have hstep (n : ℕ) : V (n + 1) ≤ (1 - a n) * V n + 2 * a n * ⟪u - p, x (n + 1) - p⟫_ℝ := by
    let b := (1 - a n) • (T (x n) - p)
    let v := a n • (u - p)
    have hnext : x (n + 1) - p = b + v := (hx n).trans (add_comm _ _)
    have h₀ : ‖x (n + 1) - p‖ ^ 2 ≤ ‖b‖ ^ 2 + 2 * ⟪v, x (n + 1) - p⟫_ℝ := by
      rw [hnext, norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm v b]
      linarith [sq_nonneg ‖v‖]
    have hTb : ‖T (x n) - p‖ ^ 2 ≤ V n :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hTnorm _)
    have hbn : ‖b‖ ^ 2 ≤ (1 - a n) * V n := by
      rw [show ‖b‖ = (1 - a n) * ‖T (x n) - p‖ by
        rw [norm_smul, Real.norm_of_nonneg (h₁ n)], mul_pow]
      exact (mul_le_mul_of_nonneg_left hTb (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (ha n) (h₁ n)]) (sq_nonneg _))
    change _ ≤ (1 - a n) * V n + 2 * a n * _
    rw [show 2 * a n * ⟪u - p, x (n + 1) - p⟫_ℝ = 2 * ⟪v, x (n + 1) - p⟫_ℝ by
      rw [real_inner_smul_left]; ring]
    exact h₀.trans (add_le_add hbn le_rfl)
  have hV : Tendsto V atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear (ε / 4) (by positivity))
    let W := fun n ↦ max (V (n + N) - ε / 2) 0
    have hW : Tendsto W atTop (𝓝 0) := by
      refine tendsto_zero_of_weighted_descent (a := fun n ↦ a (n + N)) (r := fun _ ↦ 0)
        (fun _ ↦ le_max_right _ _) (fun _ ↦ ha _) (fun hs ↦ hαsum ((summable_nat_add_iff N).mp hs))
        (fun _ ↦ le_rfl) summable_zero fun n ↦ ?_
      have h := hstep (n + N)
      have hn := hN (n + N + 1) (by omega)
      have hb := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ha (n + N)))
      have hineq : V (n + N + 1) - ε / 2 ≤ (1 - a (n + N)) * (V (n + N) - ε / 2) := by
        linarith
      have he : n + 1 + N = n + N + 1 := by omega
      have hWstep : W (n + 1) ≤ (1 - a (n + N)) * W n := by
        dsimp only [W]
        rw [he]
        exact max_le (hineq.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (h₁ _)))
          (mul_nonneg (h₁ _) (le_max_right _ _))
      linarith
    apply (eventually_atTop.2 ?_)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hW.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨M + N, fun n hn ↦ ?_⟩
    have h := hM (n - N) (by omega)
    rw [show W (n - N) = max (V n - ε / 2) 0 by dsimp [W]; rw [Nat.sub_add_cancel (by omega)]] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    linarith [le_max_left (V n - ε / 2) 0]
  have hnorm : Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 0) := by
    simpa only [V, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hV.sqrt
  have hlim := (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).add_const p
  simpa only [zero_add, sub_add_cancel] using hlim

alias wittmann_halpern_strongConvergence := halpern_strong_convergence

@[deprecated (since := "2026-12-13")]
alias halpern_tendsto_metricProjection := OptimizationDynamics.halpern_strong_convergence

@[deprecated (since := "2026-12-13")]
alias halpern_strongConvergence := OptimizationDynamics.halpern_strong_convergence

end OptimizationDynamics
