/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinConverse
import OptimizationDynamics.Foundations.Topology.SetValuedCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Regression tests for Eberlein–Šmulian / Krein–Šmulian (`2.08`) and set-valued calculus (`2.02`)

Exercises `WeakSpace.isCompact_of_isSeqCompact`, `WeakSpace.isCompact_iff_isSeqCompact`,
`WeakDual.isClosed_of_isClosed_inter_closedBall`, `upperHemicontinuous_bind`,
`lowerHemicontinuous_bind`, `upperHemicontinuous_constraintPullback`, and `berge_maximum`.
-/

open OptimizationDynamics OptimizationDynamics.Correspondence Filter Set Topology

section EberleinAndKreinTests

/-- Weak compactness and weak sequential compactness coincide on closed bounded subsets of `ℝ²`. -/
example :
    IsCompact (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔
      IsSeqCompact (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  WeakSpace.isCompact_iff_isSeqCompact

/-- Every weak sequentially compact subset of a normed space is weakly compact. -/
example (hseq : IsSeqCompact ({(0 : WeakSpace ℝ ℝ)})) :
    IsCompact ({(0 : WeakSpace ℝ ℝ)}) :=
  WeakSpace.isCompact_of_isSeqCompact hseq

/-- The weak-star half-space `{f : WeakDual ℝ ℝ | 0 ≤ f 1}` is weak-star closed by
Krein–Šmulian (`WeakDual.isClosed_of_isClosed_inter_closedBall`). -/
example : IsClosed ({f : WeakDual ℝ ℝ | 0 ≤ f (1 : ℝ)}) := by
  let C : Set (WeakDual ℝ ℝ) := {f : WeakDual ℝ ℝ | 0 ≤ f (1 : ℝ)}
  have hconv : Convex ℝ C := by
    intro f hf g hg a b ha hb _
    change 0 ≤ a * f (1 : ℝ) + b * g (1 : ℝ)
    exact add_nonneg (mul_nonneg ha hf) (mul_nonneg hb hg)
  refine WeakDual.isClosed_of_isClosed_inter_closedBall hconv fun r ↦ ?_
  have hCclosed : IsClosed C :=
    isClosed_le continuous_const (WeakDual.eval_continuous (𝕜 := ℝ) (E := ℝ) (1 : ℝ))
  have hball_closed :
      IsClosed (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ ℝ) r) := by
    have : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ ℝ) r) =
        ⋂ (x : ℝ) (_ : ‖x‖ ≤ 1), {f : WeakDual ℝ ℝ | |f x| ≤ r} := by
      ext f
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_iInter,
        Set.mem_ofPred_eq]
      constructor
      · intro hf x hx
        have h1 : ‖(WeakDual.toStrongDual f) x‖ ≤ ‖WeakDual.toStrongDual f‖ * ‖x‖ :=
          (WeakDual.toStrongDual f).le_opNorm x
        calc |f x| = ‖(WeakDual.toStrongDual f) x‖ := rfl
          _ ≤ ‖WeakDual.toStrongDual f‖ * ‖x‖ := h1
          _ ≤ r * 1 := mul_le_mul hf hx (norm_nonneg x) (le_trans (norm_nonneg _) hf)
          _ = r := mul_one r
      · intro hf
        refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun x ↦ ?_
        · have h0 := hf 0 (by simp)
          simpa using h0
        · by_cases hx : x = 0
          · simp [hx]
          · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            have hunit : ‖(‖x‖⁻¹) • x‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx_pos.ne']
            have hfx := hf ((‖x‖⁻¹) • x) hunit
            change |(WeakDual.toStrongDual f) ((‖x‖⁻¹) • x)| ≤ r at hfx
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity),
              inv_mul_le_iff₀ hx_pos] at hfx
            simpa [Real.norm_eq_abs, mul_comm] using hfx
    rw [this]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (WeakDual.eval_continuous (𝕜 := ℝ) (E := ℝ) x).abs continuous_const
  exact hCclosed.inter hball_closed

end EberleinAndKreinTests

section SetValuedCalculusAndBergeTests

private def shiftBox (x : ℝ) : Set ℝ := Set.Icc x (x + 1)

private lemma shiftBox_uhc : UpperHemicontinuous shiftBox := by
  intro x U hU
  rcases mem_nhdsSet_iff_exists.mp hU with ⟨V, hVo, hxV, hVU⟩
  have hcov : ∀ z ∈ Set.Icc x (x + 1), ∃ r > 0, Metric.ball z r ⊆ V :=
    fun z hz ↦ Metric.isOpen_iff.mp hVo z (hxV hz)
  choose r hr_pos hr_sub using hcov
  have hopen_cov : Set.Icc x (x + 1) ⊆
      ⋃ z : Set.Icc x (x + 1), Metric.ball z.1 (r z.1 z.2 / 2) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos z hz))⟩
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun z : Set.Icc x (x + 1) ↦ Metric.ball z.1 (r z.1 z.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) hopen_cov
  have ht_ne : t.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hx_mem : x ∈ Set.Icc x (x + 1) := ⟨le_rfl, by linarith⟩
    simpa [hne] using ht_cov hx_mem
  let δ : ℝ := t.inf' ht_ne fun z ↦ r z.1 z.2 / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ half_pos (hr_pos z.1 z.2)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  refine mem_nhdsSet_iff_exists.mpr ⟨V, hVo, fun y hy ↦ ?_, hVU⟩
  rw [dist_eq_norm, Real.norm_eq_abs] at hx'
  have hy_mem : y ∈ Set.Icc x' (x' + 1) := hy
  let z : ℝ := max x (min (x + 1) y)
  have hz_mem : z ∈ Set.Icc x (x + 1) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hyz : dist y z < δ := by
    rw [Real.dist_eq]
    by_cases hle : y ≤ x + 1
    · by_cases hge : x ≤ y
      · have hz_eq : z = y := by dsimp [z]; simp [hle, hge]
        rw [hz_eq, sub_self, abs_zero]
        exact hδ_pos
      · have hz_eq : z = x := by dsimp [z]; simp [hle, le_of_not_ge hge]
        rw [hz_eq, abs_of_nonpos (by linarith [hy_mem.1])]
        linarith [hy_mem.1, (abs_lt.mp hx').1]
    · have hz_eq : z = x + 1 := by dsimp [z]; simp [le_of_not_ge hle]
      rw [hz_eq, abs_of_pos (by linarith)]
      linarith [hy_mem.2, (abs_lt.mp hx').2]
  rcases mem_iUnion₂.mp (ht_cov hz_mem) with ⟨c, hc_mem, hzc⟩
  have hδ_le : δ ≤ r c.1 c.2 / 2 := Finset.inf'_le (fun z ↦ r z.1 z.2 / 2) hc_mem
  have hyc : dist y c.1 < r c.1 c.2 := by
    calc dist y c.1 ≤ dist y z + dist z c.1 := dist_triangle y z c.1
      _ < δ + r c.1 c.2 / 2 := add_lt_add hyz (by simpa [Metric.mem_ball] using hzc)
      _ ≤ r c.1 c.2 / 2 + r c.1 c.2 / 2 := by gcongr
      _ = r c.1 c.2 := by ring
  exact hr_sub c.1 c.2 hyc

private lemma shiftBox_lhc : LowerHemicontinuous shiftBox := by
  rintro x U ⟨hU, y, hyF, hyU⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU y hyU
  refine Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε_pos, fun x' hx' ↦ ?_⟩
  rw [dist_eq_norm, Real.norm_eq_abs] at hx'
  refine ⟨hU, y + (x' - x), ?_, hε_sub ?_⟩
  · constructor <;> linarith [hyF.1, hyF.2]
  · rw [Metric.mem_ball, Real.dist_eq]
    simpa [abs_lt] using hx'.trans (half_lt_self hε_pos)

/-- Berge's maximum theorem on `shiftBox x = [x, x + 1]` and `φ (x, y) = (y - x) ^ 2` guarantees
continuity of the marginal value function and upper hemicontinuity / compactness of argmins. -/
example :
    Continuous (marginalMinValue shiftBox (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2)) ∧
      (∀ x, (marginalArgmin shiftBox (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) x).Nonempty) ∧
      (∀ x, IsCompact (marginalArgmin shiftBox (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) x)) ∧
      UpperHemicontinuous (marginalArgmin shiftBox (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2)) := by
  refine berge_maximum (fun x ↦ ⟨x, le_rfl, by linarith⟩) (fun x ↦ isCompact_Icc)
    shiftBox_uhc shiftBox_lhc ?_
  exact ((continuous_snd.sub continuous_fst).pow 2)

/-- Set-valued composition preserves upper and lower hemicontinuity under UHC/LHC. -/
example :
    UpperHemicontinuous (bind shiftBox shiftBox) ∧
      LowerHemicontinuous (bind shiftBox shiftBox) :=
  ⟨upperHemicontinuous_bind shiftBox_uhc (fun x ↦ shiftBox_uhc x),
    lowerHemicontinuous_bind shiftBox_lhc (fun x ↦ shiftBox_lhc x)⟩

/-- Constraint pullback against a compact closed ambient set `[0, 2]` preserves UHC. -/
example :
    UpperHemicontinuous
      (constraintPullback (Set.Icc (0 : ℝ) 2) (fun p : ℝ × ℝ ↦ p.2 - p.1)
        (fun _ ↦ Set.Icc (-1 : ℝ) 1)) := by
  refine upperHemicontinuous_constraintPullback isCompact_Icc isClosed_Icc
    (continuous_snd.sub continuous_fst) ?_
  exact isClosed_Icc.preimage continuous_snd

end SetValuedCalculusAndBergeTests
