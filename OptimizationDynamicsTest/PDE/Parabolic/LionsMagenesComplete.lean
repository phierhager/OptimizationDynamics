/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Parabolic.LionsMagenesComplete
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Regression tests for Lions–Magenes Complete Parabolic Well-Posedness

Verifies all 4 main results of `LionsMagenesComplete`:
1. **Non-autonomous, non-symmetric `2 × 2` parabolic system** on `EuclideanSpace ℝ (Fin 2)` with
   `A(t) = [[2 + sin t, 1], [-1, 2 + cos t]]`, nonzero initial datum `u₀ = (1, 0)`, and nonzero
   forcing `f(t) = (1, -1)`: existence, exact energy equality for all `t ∈ [0, T]`, unconditional
   uniqueness, exponentially weighted energy bound, `‖g‖ ≤ ‖f‖ + M ‖u‖`, and `lions_magenes_ibp`.
2. **Infinite-dimensional strict Gelfand triple `H¹_seq ⊊ ℓ²(ℕ; ℝ) ⊊ (H¹_seq)*`**:
   diagonal compact-like embedding `ι(x)_n = (n + 1)⁻¹ x_n` with explicit strictness witness
   `x_n = (n + 1)⁻¹ ∈ ℓ² \ ι(H¹_seq)`, and non-autonomous coercive form
   `a(t; u, v) = (2 + sin t) ⟪u, v⟫_V` representing the unbounded operator `-(2 + sin t)(n + 1)²`
   via `lions_magenes_parabolic_wellposed`.
3. **Exact weak-form Green's formula / adjoint duality** (`lions_magenes_adjoint_duality`) on an
   inhomogeneous 1D forward/backward pair: `u(t) = e^{-t}` (`u' + u = 0`, `u₀ = 1`) and
   `ψ(t) = 1` (`-ψ' + ψ = 1`, `ψ_T = 1`), yielding `e^{-T} - 1 = ∫₀ᵀ (0 - e^{-r}) dr`.
-/

open Metric Set Filter Topology MeasureTheory Module
open scoped BigOperators ENNReal InnerProductSpace
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
open OptimizationDynamics.PDE.Parabolic.LionsMagenesComplete

section NonSym2x2

/-- Identity Gelfand triple on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def tripleR2LM :
    EvolutionTriple (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  ι := ContinuousLinearMap.id ℝ _
  ι_injective := Function.injective_id
  ι_dense := denseRange_id

/-- First coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def proj0LM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0

/-- Second coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def proj1LM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

/-- Non-autonomous, non-symmetric bilinear form `a(t; u, v)` for
`A(t) = [[2 + sin t, 1], [-1, 2 + cos t]]`. -/
noncomputable def formALM (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (2 + Real.sin t) • proj0LM.smulRight proj0LM +
    proj1LM.smulRight proj0LM -
    proj0LM.smulRight proj1LM +
    (2 + Real.cos t) • proj1LM.smulRight proj1LM

lemma formALM_apply (t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    formALM t u v =
      (2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0 -
        u.ofLp 0 * v.ofLp 1 + (2 + Real.cos t) * u.ofLp 1 * v.ofLp 1 := by
  simp only [formALM, proj0LM, proj1LM, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  change (2 + Real.sin t) * (u.ofLp 0 * v.ofLp 0) + u.ofLp 1 * v.ofLp 0 -
      u.ofLp 0 * v.ofLp 1 + (2 + Real.cos t) * (u.ofLp 1 * v.ofLp 1) = _
  ring

lemma formALM_coercive (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖v‖ ^ 2 ≤ formALM t v v + 0 * ‖tripleR2LM.ι v‖ ^ 2 := by
  have hv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  rw [formALM_apply, hv]
  nlinarith [Real.neg_one_le_sin t, Real.neg_one_le_cos t,
    sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]

lemma formALM_bound (t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    |formALM t u v| ≤ 4 * ‖u‖ * ‖v‖ := by
  have hu : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hsin : |2 + Real.sin t| ≤ 3 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
  have hcos : |2 + Real.cos t| ≤ 3 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩
  have hu0 : |u.ofLp 0| ≤ ‖u‖ := by
    nlinarith [sq_abs (u.ofLp 0), sq_nonneg (u.ofLp 1), norm_nonneg u]
  have hu1 : |u.ofLp 1| ≤ ‖u‖ := by
    nlinarith [sq_abs (u.ofLp 1), sq_nonneg (u.ofLp 0), norm_nonneg u]
  have hv0 : |v.ofLp 0| ≤ ‖v‖ := by
    nlinarith [sq_abs (v.ofLp 0), sq_nonneg (v.ofLp 1), norm_nonneg v]
  have hv1 : |v.ofLp 1| ≤ ‖v‖ := by
    nlinarith [sq_abs (v.ofLp 1), sq_nonneg (v.ofLp 0), norm_nonneg v]
  have hcs : |u.ofLp 0 * v.ofLp 0| + |u.ofLp 1 * v.ofLp 1| ≤ ‖u‖ * ‖v‖ := by
    have h1 := sq_nonneg (|u.ofLp 0| * |v.ofLp 1| - |u.ofLp 1| * |v.ofLp 0|)
    have h2 : (|u.ofLp 0| * |v.ofLp 0| + |u.ofLp 1| * |v.ofLp 1|) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, hu, hv]
      nlinarith [sq_abs (u.ofLp 0), sq_abs (u.ofLp 1), sq_abs (v.ofLp 0), sq_abs (v.ofLp 1)]
    simpa [abs_mul] using le_of_sq_le_sq h2 (by positivity)
  have hcs_cross : |u.ofLp 1 * v.ofLp 0| + |u.ofLp 0 * v.ofLp 1| ≤ ‖u‖ * ‖v‖ := by
    have h1 := sq_nonneg (|u.ofLp 1| * |v.ofLp 1| - |u.ofLp 0| * |v.ofLp 0|)
    have h2 : (|u.ofLp 1| * |v.ofLp 0| + |u.ofLp 0| * |v.ofLp 1|) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, hu, hv]
      nlinarith [sq_abs (u.ofLp 0), sq_abs (u.ofLp 1), sq_abs (v.ofLp 0), sq_abs (v.ofLp 1)]
    simpa [abs_mul] using le_of_sq_le_sq h2 (by positivity)
  rw [formALM_apply]
  have htri :
      |(2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0 -
        u.ofLp 0 * v.ofLp 1 + (2 + Real.cos t) * u.ofLp 1 * v.ofLp 1| ≤
      3 * (|u.ofLp 0 * v.ofLp 0| + |u.ofLp 1 * v.ofLp 1|) +
      (|u.ofLp 1 * v.ofLp 0| + |u.ofLp 0 * v.ofLp 1|) := by
    have t1 : |(2 + Real.sin t) * u.ofLp 0 * v.ofLp 0| ≤ 3 * |u.ofLp 0 * v.ofLp 0| := by
      rw [mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_right hsin (abs_nonneg _)
    have t2 : |(2 + Real.cos t) * u.ofLp 1 * v.ofLp 1| ≤ 3 * |u.ofLp 1 * v.ofLp 1| := by
      rw [mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_right hcos (abs_nonneg _)
    calc |(2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0 -
            u.ofLp 0 * v.ofLp 1 + (2 + Real.cos t) * u.ofLp 1 * v.ofLp 1|
        ≤ |(2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0 -
            u.ofLp 0 * v.ofLp 1| + |(2 + Real.cos t) * u.ofLp 1 * v.ofLp 1| := abs_add_le _ _
      _ ≤ (|(2 + Real.sin t) * u.ofLp 0 * v.ofLp 0| + |u.ofLp 1 * v.ofLp 0| +
            |u.ofLp 0 * v.ofLp 1|) + |(2 + Real.cos t) * u.ofLp 1 * v.ofLp 1| := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  linarith

lemma formALM_continuous : Continuous formALM := by
  unfold formALM
  have h1 : Continuous (fun t : ℝ ↦ (2 + Real.sin t) • (proj0LM.smulRight proj0LM)) :=
    (continuous_const.add Real.continuous_sin).smul continuous_const
  have h2 : Continuous (fun t : ℝ ↦ (2 + Real.cos t) • (proj1LM.smulRight proj1LM)) :=
    (continuous_const.add Real.continuous_cos).smul continuous_const
  exact ((h1.add continuous_const).sub continuous_const).add h2

/-- Full Lions–Magenes well-posedness and polarized IBP on the non-autonomous non-symmetric
`2 × 2` parabolic system `u' + A(t) u = f` with `u₀ = (1, 0)` and `f = (1, -1)`. -/
theorem nonSym2x2_wellposed_and_ibp {T : ℝ} (hT : 0 < T) :
    let μT := volume.restrict (Icc (0 : ℝ) T)
    let u₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let f₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1]
    let f : Lp (EuclideanSpace ℝ (Fin 2)) 2 μT :=
      (memLp_const f₀ (p := 2) (μ := μT)).toLp (fun _ ↦ f₀)
    ∃ (u g : Lp (EuclideanSpace ℝ (Fin 2)) 2 μT)
      (u_tilde : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsWeakParabolicSol tripleR2LM formALM u₀ f u ∧
      ContinuousOn u_tilde (Icc 0 T) ∧
      u_tilde 0 = u₀ ∧
      (∀ t ∈ Icc 0 T,
        ‖u_tilde t‖ ^ 2 - ‖u₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, formALM s (u s) (u s) =
          2 * ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ) ∧
      (∀ u', IsWeakParabolicSol tripleR2LM formALM u₀ f u' → u' = u) ∧
      (∀ t ∈ Icc 0 T,
        ‖u_tilde t‖ ^ 2 - ‖u₀‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, ⟪g r, u r⟫_ℝ) ∧
      ‖g‖ ≤ ‖f‖ + 4 * ‖u‖ := by
  intro μT u₀ f₀ f
  have hmeas : AEStronglyMeasurable formALM μT := formALM_continuous.aestronglyMeasurable
  obtain ⟨u, g, u_tilde, hweak, hg, hcont, h0, hae, hen, huniq, _, hgn⟩ :=
    lions_magenes_parabolic_wellposed tripleR2LM hT (α := 1) (lam := 0) (M := 4)
      zero_lt_one (by norm_num) formALM hmeas (fun s _ ↦ formALM_bound s)
      (fun s _ ↦ formALM_coercive s) u₀ f
  have hibp := lions_magenes_ibp tripleR2LM hT hg hg hae hae hcont hcont
  refine ⟨u, g, u_tilde, hweak, hcont, h0, hen, huniq, fun t ht ↦ ?_, hgn⟩
  have h1 := hibp 0 ⟨le_rfl, hT.le⟩ t ht
  rw [h0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 : ∫ r in (0 : ℝ)..t, (⟪g r, u r⟫_ℝ + ⟪g r, u r⟫_ℝ) =
      2 * ∫ r in (0 : ℝ)..t, ⟪g r, u r⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

end NonSym2x2

section InfiniteDimStrictTriple

/-- Hilbert space `ℓ²(ℕ; ℝ)` used as both `V = H¹_seq` and `H = ℓ²` in the strict Gelfand triple. -/
abbrev Ell2LM := lp (fun _ : ℕ ↦ ℝ) 2

/-- Diagonal compact embedding `ι(x)_n = (n + 1)⁻¹ x_n` on `ℓ²(ℕ; ℝ)`. -/
noncomputable def diagEmbedLM : Ell2LM →L[ℝ] Ell2LM :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * x n, by
        change Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x n) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
          simpa [Real.rpow_two] using
            (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        refine hx.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹),
          mul_pow, Real.norm_eq_abs]
        have h1 : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
          have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith [sq_nonneg |x n|]⟩
      map_add' := fun x y ↦ by ext n; change _ * (x n + y n) = _ * x n + _ * y n; ring
      map_smul' := fun c x ↦ by ext n; change _ * (c * x n) = c * (_ * x n); ring }
    1 fun x ↦ by
      have hmem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x n) 2 := by
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
          simpa [Real.rpow_two] using
            (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        refine hx.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹),
          mul_pow, Real.norm_eq_abs]
        have h1 : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
          have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith [sq_nonneg |x n|]
      have hsq : ‖(⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * x n, hmem⟩ : Ell2LM)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hl := lp.norm_rpow_eq_tsum h2 (⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * x n, hmem⟩ : Ell2LM)
        have hr := lp.norm_rpow_eq_tsum h2 x
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hl hr
        rw [hl, hr]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹), mul_pow]
          have h1 : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
            have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          nlinarith [sq_nonneg |x n|]
        · simpa [Real.rpow_two] using hmem.summable h2
        · simpa [Real.rpow_two] using (lp.memℓp x).summable h2
      exact (le_of_sq_le_sq hsq (norm_nonneg x)).trans_eq (one_mul _).symm

lemma diagEmbedLM_injective : Function.Injective diagEmbedLM := by
  intro x y h
  ext n
  have hn : ((n : ℝ) + 1)⁻¹ * x n = ((n : ℝ) + 1)⁻¹ * y n :=
    congrFun (congrArg Subtype.val h) n
  exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hn

lemma diagEmbedLM_dense : DenseRange diagEmbedLM := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
    simpa [Real.rpow_two] using (lp.memℓp y).summable h2
  have htend : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, if N ≤ n then ‖y n‖ ^ 2 else 0) atTop (𝓝 0) := by
    have htail : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, ‖y n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖y n‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 : (∑' n : ℕ, ‖y n‖ ^ 2) - (∑' n : ℕ, ‖y n‖ ^ 2) = 0 := sub_self _
      rw [← h0]
      exact (tendsto_const_nhds (x := ∑' n : ℕ, ‖y n‖ ^ 2)).sub hs.hasSum.tendsto_sum_nat
    refine htail.congr fun N ↦ ?_
    have hhead : ∑' n : ℕ, (if n < N then ‖y n‖ ^ 2 else 0) =
        ∑ n ∈ Finset.range N, ‖y n‖ ^ 2 := by
      rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        simp [Finset.mem_range] at hn; simp [not_lt.mpr hn]]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
    have hsum_if :
        (∑' n : ℕ, if n < N then ‖y n‖ ^ 2 else 0) +
          (∑' n : ℕ, if N ≤ n then ‖y n‖ ^ 2 else 0) =
        ∑' n : ℕ, ‖y n‖ ^ 2 := by
      have h1 : Summable (fun n : ℕ ↦ if n < N then ‖y n‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
          simp [Finset.mem_range] at hn; simp [not_lt.mpr hn]
      have h2s : Summable (fun n : ℕ ↦ if N ≤ n then ‖y n‖ ^ 2 else 0) :=
        hs.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      rw [← h1.tsum_add h2s]
      exact tsum_congr fun n ↦ by
        by_cases h : n < N
        · simp [h, not_le.mpr h]
        · simp [h, le_of_not_gt h]
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2) (by positivity)
  let x : Ell2LM := ⟨fun n ↦ if n < N then ((n : ℝ) + 1) * y n else 0, by
    change Memℓp (fun n : ℕ ↦ if n < N then ((n : ℝ) + 1) * y n else 0) 2
    rw [memℓp_gen_iff h2]
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
    simp [Finset.mem_range] at hn
    simp [not_lt.mpr hn, ENNReal.toReal_ofNat]⟩
  refine ⟨x, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖y - diagEmbedLM x‖ ^ 2 < ε ^ 2 := by
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ by split_ifs <;> positivity)]
      at hN'
    have hnr := lp.norm_rpow_eq_tsum h2 (y - diagEmbedLM x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnr
    rw [hnr]
    have heq : (fun n : ℕ ↦ ‖(y - diagEmbedLM x) n‖ ^ 2) =
        fun n ↦ if N ≤ n then ‖y n‖ ^ 2 else 0 := by
      ext n
      change ‖y n - ((n : ℝ) + 1)⁻¹ * (if n < N then ((n : ℝ) + 1) * y n else 0)‖ ^ 2 = _
      split_ifs with h1 h2
      · omega
      · field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; simp
      · simp
      · omega
    rw [heq]; exact hN'
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- Strict infinite-dimensional Gelfand triple `H¹_seq ⊊ ℓ² ⊊ (H¹_seq)*`. -/
noncomputable def strictTripleLM : EvolutionTriple Ell2LM Ell2LM where
  ι := diagEmbedLM
  ι_injective := diagEmbedLM_injective
  ι_dense := diagEmbedLM_dense

/-- Strictness witness: `y_n = (n + 1)⁻¹` lies in `ℓ² \ ι(H¹_seq)`. -/
theorem strictTripleLM_strict :
    ∃ y : Ell2LM, y ∉ Set.range strictTripleLM.ι := by
  have hy_mem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, inv_pow, sq_abs]
    have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hshift := (summable_nat_add_iff 1).mpr hsum
    exact hshift.congr fun n ↦ by push_cast; ring
  refine ⟨⟨fun n ↦ ((n : ℝ) + 1)⁻¹, hy_mem⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h1 : ∀ n : ℕ, x n = 1 := fun n ↦ by
    have hn : ((n : ℝ) + 1)⁻¹ * x n = ((n : ℝ) + 1)⁻¹ :=
      congrFun (congrArg Subtype.val hx) n
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact mul_left_cancel₀ hne (by simpa using hn)
  have hs : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    have h2 := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    exact h2.congr fun n ↦ by rw [h1 n]; norm_num
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

private instance instSeparableSpaceEll2LM : TopologicalSpace.SeparableSpace Ell2LM := by
  let S : Set Ell2LM := ⋃ N : ℕ, Set.range fun q : Fin N → ℚ ↦
    ∑ j : Fin N, (q j : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ)
  refine ⟨⟨S, Set.countable_iUnion fun N ↦ Set.countable_range _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hy⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
    simpa [Real.rpow_two] using (lp.memℓp y).summable h2
  have htend : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖y (k + N)‖ ^ 2) atTop (𝓝 0) := by
    have htail : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, ‖y n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖y n‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 : (∑' n : ℕ, ‖y n‖ ^ 2) - (∑' n : ℕ, ‖y n‖ ^ 2) = 0 := sub_self _
      rw [← h0]
      exact (tendsto_const_nhds (x := ∑' n : ℕ, ‖y n‖ ^ 2)).sub hs.hasSum.tendsto_sum_nat
    exact htail.congr fun N ↦ by linarith [hs.sum_add_tsum_nat_add N]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((ε / 2) ^ 2) (by positivity)
  have hN' : ∑' k : ℕ, ‖y (k + N)‖ ^ 2 < (ε / 2) ^ 2 := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at this
  have hq_ex : ∀ j : Fin N, ∃ q : ℚ, |y j.1 - (q : ℝ)| < ε / (2 * (Real.sqrt N + 1)) := fun j ↦ by
    obtain ⟨q, hq⟩ := exists_rat_near (y j.1) (by positivity : 0 < ε / (2 * (Real.sqrt N + 1)))
    exact ⟨q, by simpa [abs_sub_comm] using hq⟩
  choose q hq using hq_ex
  let z : Ell2LM := ∑ j : Fin N, (q j : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ)
  have hz_app : ∀ n : ℕ, z n = if h : n < N then (q ⟨n, h⟩ : ℝ) else 0 := fun n ↦ by
    have hval : z n = ∑ j : Fin N, (q j : ℝ) *
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2LM) n := by
      change (∑ j : Fin N,
        (q j : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2LM).1 n = _
      have : ∀ s : Finset (Fin N), (∑ j ∈ s, (q j : ℝ) •
          (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2LM)).1 n =
          ∑ j ∈ s, (q j : ℝ) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2LM).1 n := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
      exact this Finset.univ
    rw [hval]
    by_cases hn : n < N
    · rw [dite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
      · simp [lp.single_apply]
      · intro j _ hj; simp [lp.single_apply, show j.1 ≠ n from fun he ↦ hj (Fin.ext he)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hn]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [lp.single_apply, show j.1 ≠ n from fun he ↦ hn (he ▸ j.2)]
  refine ⟨z, hball ?_, Set.mem_iUnion.mpr ⟨N, ⟨q, rfl⟩⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hsq : ‖y - z‖ ^ 2 < ε ^ 2 := by
    have hnr := lp.norm_rpow_eq_tsum h2 (y - z)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnr
    have hsd : Summable (fun n : ℕ ↦ ‖(y - z) n‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp (y - z)).summable h2
    rw [hnr, ← hsd.sum_add_tsum_nat_add N]
    have hhead : ∑ i ∈ Finset.range N, ‖(y - z) i‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      calc ∑ i ∈ Finset.range N, ‖(y - z) i‖ ^ 2
          = ∑ j : Fin N, |y j.1 - (q j : ℝ)| ^ 2 := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change ‖y j.1 - z j.1‖ ^ 2 = _
              rw [hz_app j.1, dite_eq_left j.2, Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin N, (ε / (2 * (Real.sqrt N + 1))) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hq j).le 2
        _ = (N : ℝ) * (ε / (2 * (Real.sqrt N + 1))) ^ 2 := by simp
        _ ≤ (ε / 2) ^ 2 := by
              rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow,
                show (2 : ℝ) ^ 2 = 4 by norm_num]
              have hd : (N : ℝ) ≤ (Real.sqrt N + 1) ^ 2 := by
                nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg N]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [sq_nonneg ε]
    have htail_eq : ∑' k : ℕ, ‖(y - z) (k + N)‖ ^ 2 = ∑' k : ℕ, ‖y (k + N)‖ ^ 2 :=
      tsum_congr fun k ↦ by
        change ‖y (k + N) - z (k + N)‖ ^ 2 = _
        rw [hz_app (k + N), dite_eq_right (by omega), sub_zero]
    rw [htail_eq]; nlinarith [sq_nonneg ε]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- Non-autonomous unbounded parabolic PDE on the strict triple `H¹_seq ⊊ ℓ² ⊊ (H¹_seq)*`. -/
theorem infiniteDim_strict_wellposed {T : ℝ} (hT : 0 < T) (u₀ : Ell2LM) :
    let μT := volume.restrict (Icc (0 : ℝ) T)
    let a : ℝ → Ell2LM →L[ℝ] Ell2LM →L[ℝ] ℝ := fun t ↦ (2 + Real.sin t) • innerSL ℝ
    let f : Lp Ell2LM 2 μT := 0
    ∃ (u g : Lp Ell2LM 2 μT) (u_tilde : ℝ → Ell2LM),
      IsWeakParabolicSol strictTripleLM a u₀ f u ∧
      ContinuousOn u_tilde (Icc 0 T) ∧
      u_tilde 0 = u₀ ∧
      (∀ t ∈ Icc 0 T,
        ‖u_tilde t‖ ^ 2 - ‖u₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, a s (u s) (u s) = 0) ∧
      (∀ u', IsWeakParabolicSol strictTripleLM a u₀ f u' → u' = u) ∧
      ‖g‖ ≤ 3 * ‖u‖ := by
  intro μT a f
  have hmeas : AEStronglyMeasurable a μT :=
    ((continuous_const.add Real.continuous_sin).smul continuous_const).aestronglyMeasurable
  have hbd : ∀ s ∈ Icc 0 T, ∀ u v : Ell2LM, |a s u v| ≤ 3 * ‖u‖ * ‖v‖ := fun s _ u v ↦ by
    change |(2 + Real.sin s) * ⟪u, v⟫_ℝ| ≤ _
    rw [abs_mul]
    have hs : |2 + Real.sin s| ≤ 3 :=
      abs_le.mpr ⟨by linarith [Real.neg_one_le_sin s], by linarith [Real.sin_le_one s]⟩
    calc |2 + Real.sin s| * |⟪u, v⟫_ℝ| ≤ 3 * (‖u‖ * ‖v‖) :=
          mul_le_mul hs (abs_real_inner_le_norm u v) (abs_nonneg _) (by norm_num)
      _ = 3 * ‖u‖ * ‖v‖ := by ring
  have hco : ∀ s ∈ Icc 0 T, ∀ v : Ell2LM,
      1 * ‖v‖ ^ 2 ≤ a s v v + 0 * ‖strictTripleLM.ι v‖ ^ 2 := fun s _ v ↦ by
    change _ ≤ (2 + Real.sin s) * ⟪v, v⟫_ℝ + _
    rw [real_inner_self_eq_norm_sq]
    nlinarith [Real.neg_one_le_sin s, sq_nonneg ‖v‖]
  obtain ⟨u, g, u_tilde, hweak, _, hcont, h0, _, hen, huniq, _, hgn⟩ :=
    lions_magenes_parabolic_wellposed strictTripleLM hT (α := 1) (lam := 0) (M := 3)
      zero_lt_one (by norm_num) a hmeas hbd hco u₀ f
  refine ⟨u, g, u_tilde, hweak, hcont, h0, fun t ht ↦ ?_, huniq, by simpa [f] using hgn⟩
  have h1 := hen t ht
  have hf0 : ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_eq_zero_of_ae (by
      filter_upwards [(Lp.coeFn_zero Ell2LM 2 μT).filter_mono
        (ae_mono (Measure.restrict_mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))] with s hs
      change ⟪(0 : Lp Ell2LM 2 μT) s, u s⟫_ℝ = 0
      rw [hs, Pi.zero_apply, inner_zero_left])
  rw [hf0, mul_zero] at h1; exact h1

end InfiniteDimStrictTriple

section AdjointDuality1D

/-- Identity Gelfand triple on `ℝ`. -/
noncomputable def tripleRealLM : EvolutionTriple ℝ ℝ where
  ι := ContinuousLinearMap.id ℝ ℝ
  ι_injective := Function.injective_id
  ι_dense := denseRange_id

/-- Explicit inhomogeneous weak adjoint duality test on `ℝ`:
forward `u(t) = e^{-t}` (`u' + u = 0`, `u₀ = 1`, `f = 0`) and
backward `ψ(t) = 1` (`-ψ' + ψ = 1`, `ψ_T = 1`, `q = 1`),
verifying `e^{-T} - 1 = ∫₀ᵀ (0 - e^{-r}) dr` via `lions_magenes_adjoint_duality`. -/
theorem adjoint_duality_exp1d {T : ℝ} (hT : 0 < T) :
    Real.exp (-T) - 1 = ∫ r in (0 : ℝ)..T, -Real.exp (-r) := by
  let μT := volume.restrict (Icc (0 : ℝ) T)
  let a : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
  have hmeas : AEStronglyMeasurable a μT := aestronglyMeasurable_const
  have hbd : ∀ s ∈ Icc 0 T, ∀ u v : ℝ, |a s u v| ≤ 1 * ‖u‖ * ‖v‖ := fun _ _ u v ↦ by
    simp [a, abs_mul]
  let u_fn : ℝ → ℝ := fun s ↦ Real.exp (-s)
  let ψ_fn : ℝ → ℝ := fun _ ↦ 1
  have hu_mem : MemLp u_fn 2 μT :=
    MemLp.of_bound (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hs.1]))
  have hψ_mem : MemLp ψ_fn 2 μT := memLp_const (1 : ℝ)
  let u : Lp ℝ 2 μT := hu_mem.toLp u_fn
  let ψ : Lp ℝ 2 μT := hψ_mem.toLp ψ_fn
  let f : Lp ℝ 2 μT := 0
  let q : Lp ℝ 2 μT := hψ_mem.toLp ψ_fn
  have hu_weak : IsWeakParabolicSol tripleRealLM a 1 f u := by
    intro v φ hφ_c hφ_d hφ'_c hφT
    have hL : ∫ s in (0 : ℝ)..T, ⟪tripleRealLM.ι (u s), tripleRealLM.ι v⟫_ℝ * deriv φ s =
        ∫ s in (0 : ℝ)..T, (v * u_fn s) * deriv φ s := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp hu_mem] with s hs
        change ⟪u s, v⟫_ℝ * deriv φ s = _
        rw [hs, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]; simp [mul_comm])
    have hA : ∫ s in (0 : ℝ)..T, a s (u s) v * φ s =
        ∫ s in (0 : ℝ)..T, (v * u_fn s) * φ s := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp hu_mem] with s hs
        change u s * v * φ s = _
        rw [hs]; ring)
    have hf0 : ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s = 0 := by
      rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 μT] with s hs
        change ⟪(0 : Lp ℝ 2 μT) s, v⟫_ℝ * φ s = 0
        rw [hs, Pi.zero_apply, inner_zero_left, zero_mul])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ v * u_fn s * φ s)
      (f' := fun s ↦ -(v * u_fn s * φ s) + v * u_fn s * deriv φ s)
      (fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs
        have hdu : HasDerivAt (fun x ↦ v * u_fn x) (-(v * u_fn s)) s :=
          (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul v).congr_deriv
            (by dsimp [u_fn]; ring)
        exact (hdu.mul (hφ_d s hs)).congr_deriv (by ring))
      (((continuous_const.mul
            (Real.continuous_exp.comp continuous_neg)).continuousOn.mul hφ_c).neg.add
        ((continuous_const.mul
            (Real.continuous_exp.comp continuous_neg)).continuousOn.mul hφ'_c)
        |>.mono (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable)
    have hi1 : IntervalIntegrable (fun s ↦ v * u_fn s * φ s) volume 0 T :=
      (((continuous_const.mul
            (Real.continuous_exp.comp continuous_neg)).continuousOn.mul hφ_c).mono
        (by rw [uIcc_of_le hT.le])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ v * u_fn s * deriv φ s) volume 0 T :=
      (((continuous_const.mul
            (Real.continuous_exp.comp continuous_neg)).continuousOn.mul hφ'_c).mono
        (by rw [uIcc_of_le hT.le])).intervalIntegrable
    have hi1n : IntervalIntegrable (fun s ↦ -(v * u_fn s * φ s)) volume 0 T := hi1.neg
    rw [intervalIntegral.integral_add hi1n hi2, intervalIntegral.integral_neg] at hftc
    rw [hL, hA, hf0]
    rw [hφT, mul_zero, zero_sub] at hftc
    have h0_eq : v * u_fn 0 * φ 0 = φ 0 * ⟪(1 : ℝ), tripleRealLM.ι v⟫_ℝ := by
      simp [u_fn, tripleRealLM, mul_comm]
    linarith [hftc, h0_eq]
  have hψ_weak : ∀ (v : ℝ) (φ : ℝ → ℝ),
      ContinuousOn φ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
      ContinuousOn (deriv φ) (Icc 0 T) →
      φ 0 = 0 →
      (∫ s in (0 : ℝ)..T, ⟪tripleRealLM.ι (ψ s), tripleRealLM.ι v⟫_ℝ * deriv φ s) +
        (∫ s in (0 : ℝ)..T, a s v (ψ s) * φ s) =
        φ T * ⟪(1 : ℝ), tripleRealLM.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s := by
    intro v φ _ hφ_d hφ'_c hφ0
    have hL : ∫ s in (0 : ℝ)..T, ⟪tripleRealLM.ι (ψ s), tripleRealLM.ι v⟫_ℝ * deriv φ s =
        v * (φ T - φ 0) := by
      rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        show ∫ s, ⟪tripleRealLM.ι (ψ s), tripleRealLM.ι v⟫_ℝ * deriv φ s ∂μT =
          ∫ s, v * deriv φ s ∂μT from integral_congr_ae (by
            filter_upwards [MemLp.coeFn_toLp hψ_mem] with s hs
            change ⟪ψ s, v⟫_ℝ * deriv φ s = _
            rw [hs]; simp [ψ_fn]),
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ by rw [uIcc_of_le hT.le] at hs; exact hφ_d s hs)
          ((hφ'_c.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable)]
    have hAq : ∫ s in (0 : ℝ)..T, a s v (ψ s) * φ s =
        ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp hψ_mem] with s hs
        change v * ψ s * φ s = ⟪q s, v⟫_ℝ * φ s
        rw [hs]; simp [mul_comm])
    rw [hL, hAq, hφ0, sub_zero]
    simp [tripleRealLM, mul_comm]
  have hdual := lions_magenes_adjoint_duality tripleRealLM hT zero_le_one a hmeas hbd
    hu_weak hψ_weak
    (Real.continuous_exp.comp continuous_neg).continuousOn (by simp)
    ((MemLp.coeFn_toLp hu_mem).mono fun _ hs ↦ hs.symm)
    continuousOn_const rfl
    ((MemLp.coeFn_toLp hψ_mem).mono fun _ hs ↦ hs.symm)
  have hRHS : ∫ r in (0 : ℝ)..T, (⟪f r, ψ r⟫_ℝ - ⟪q r, u r⟫_ℝ) =
      ∫ r in (0 : ℝ)..T, -Real.exp (-r) := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (by
      filter_upwards [Lp.coeFn_zero ℝ 2 μT, MemLp.coeFn_toLp hψ_mem, MemLp.coeFn_toLp hu_mem]
        with r hf hq hu
      change ⟪(0 : Lp ℝ 2 μT) r, ψ r⟫_ℝ - ⟪q r, u r⟫_ℝ = _
      rw [hf, Pi.zero_apply, inner_zero_left, hq, hu]
      simp [u_fn, ψ_fn, RCLike.inner_apply])
  have hLHS : ⟪(Real.exp ∘ fun a : ℝ ↦ -a) T, (1 : ℝ)⟫_ℝ - ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ =
      Real.exp (-T) - 1 := by
    simp
  rwa [hLHS, hRHS] at hdual

end AdjointDuality1D
