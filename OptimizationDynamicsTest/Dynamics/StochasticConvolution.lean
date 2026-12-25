/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticConvolution
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-! # Tests for Da Prato–Zabczyk Stochastic Convolution and 1D Stochastic Heat Equation

Constructs a genuinely infinite-dimensional **1D Dirichlet stochastic heat equation** on
`H := lp (fun _ : ℕ ↦ ℝ) 2`:
- Heat semigroup `(S_heat(t) x)_k = exp(-((k + 1)² * t)) * x_k` with exact exponential stability
  `S_heat.HasGrowthBound 1 (-1)`.
- Trace-class noise sequence `b_k = (1 / (k + 1)) • e_k` with `∑' k, ‖b_k‖² = ∑' k, 1/(k+1)² < ∞`.
- Instantiates `stochConv_ito_isometry`, `stochConv_uniform_l2_bound_of_expStable`,
  `stochConv_zero`, and `existsUnique_semilinear_spde_mild` with linear damping drift
  `F(t, X) = -α • X`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics
open OptimizationDynamics.Dynamics.StochasticConvolution
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.Dynamics.StochasticConvolution

/-- Canonical sequence Hilbert space `ℓ²(ℕ, ℝ)`. -/
abbrev L2Seq := lp (fun _ : ℕ ↦ ℝ) 2

/-- Standard orthonormal Hilbert basis of `ℓ²(ℕ, ℝ)`. -/
def stdBasis : HilbertBasis ℕ ℝ L2Seq :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ L2Seq)

lemma heat_memℓp (t : ℝ) (x : L2Seq) :
    Memℓp (fun k : ℕ ↦ Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) * x k) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  refine ((lp.memℓp x).summable hp).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (le_max_right t 0)))
  exact mul_le_of_le_one_left (norm_nonneg _) h1

lemma heat_norm_le (t : ℝ) (x : L2Seq) :
    ‖(⟨fun k : ℕ ↦ Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) * x k, heat_memℓp t x⟩ : L2Seq)‖ ≤
      Real.exp (-max t 0) * ‖x‖ := by
  let y : L2Seq := ⟨fun k ↦ Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) * x k, heat_memℓp t x⟩
  have hle : ∀ k : ℕ, ‖y k‖ ≤ Real.exp (-max t 0) * ‖x k‖ := fun k ↦ by
    change ‖Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) * x k‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) ≤ Real.exp (-max t 0) :=
      Real.exp_le_exp.mpr (neg_le_neg (by
        have := mul_le_mul_of_nonneg_right hk1 (le_max_right t 0)
        linarith))
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 : ‖y‖ ^ (2 : ℝ) = ∑' k : ℕ, ‖y k‖ ^ (2 : ℝ) := by
    simpa using lp.norm_rpow_eq_tsum hp y
  have h2 : ‖x‖ ^ (2 : ℝ) = ∑' k : ℕ, ‖x k‖ ^ (2 : ℝ) := by
    simpa using lp.norm_rpow_eq_tsum hp x
  have hs1 : Summable (fun k : ℕ ↦ ‖y k‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp y).summable hp
  have hs2 : Summable (fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp x).summable hp
  have hsq : ‖y‖ ^ 2 ≤ (Real.exp (-max t 0) * ‖x‖) ^ 2 := by
    have ht : (∑' k : ℕ, ‖y k‖ ^ (2 : ℝ)) ≤
        ∑' k : ℕ, (Real.exp (-max t 0)) ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ) :=
      hs1.tsum_le_tsum (fun k ↦ by
        rw [← Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hle k) (by norm_num))
        (hs2.mul_left _)
    rw [tsum_mul_left, ← h1, ← h2] at ht
    simpa [Real.rpow_two, mul_pow] using ht
  nlinarith [norm_nonneg y, mul_nonneg (Real.exp_pos (-max t 0)).le (norm_nonneg x)]

/-- Diagonal Dirichlet heat operator on `ℓ²(ℕ, ℝ)`:
`(heatOp t x)_k = exp(-((k + 1)² * max t 0)) * x_k`. -/
def heatOp (t : ℝ) : L2Seq →L[ℝ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) * x k, heat_memℓp t x⟩
      map_add' := fun x y ↦ by ext k; exact mul_add _ _ _
      map_smul' := fun c x ↦ by
        ext k
        change Real.exp _ * (c * x k) = c * (Real.exp _ * x k)
        ring }
    (Real.exp (-max t 0))
    (heat_norm_le t)

/-- The 1D Dirichlet Laplacian heat semigroup on `ℓ²(ℕ, ℝ)` is a `C₀`-semigroup. -/
def heatSemigroup : C0Semigroup ℝ L2Seq where
  op := heatOp
  op_zero := by
    ext x k
    change Real.exp (-((k + 1 : ℝ) ^ 2 * max (0 : ℝ) 0)) * x k = x k
    simp
  op_add s t hs ht := by
    ext x k
    change Real.exp (-((k + 1 : ℝ) ^ 2 * max (s + t) 0)) * x k =
      Real.exp (-((k + 1 : ℝ) ^ 2 * max s 0)) *
        (Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) * x k)
    rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  strong_continuous x := by
    intro t _
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp x).summable hp
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ‖x k‖ ^ 2) atTop
        (𝓝 (∑' k : ℕ, ‖x k‖ ^ 2)) := hsum.hasSum.tendsto_sum_nat
    have htail_ev : ∀ᶠ N : ℕ in atTop,
        4 * (∑' k : ℕ, ‖x k‖ ^ 2 - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2) < ε ^ 2 / 2 := by
      have h0 : Tendsto (fun N : ℕ ↦
          4 * (∑' k : ℕ, ‖x k‖ ^ 2 - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2)) atTop (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := ∑' k : ℕ, ‖x k‖ ^ 2)).sub htend).const_mul (4 : ℝ)
        rwa [sub_self, mul_zero] at h
      exact h0.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := htail_ev.exists
    have hfin_lim : Tendsto (fun u : ℝ ↦
        ∑ k ∈ Finset.range N, ‖(Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
          Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))) * x k‖ ^ 2) (𝓝 t) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum (Finset.range N) fun k _ ↦ ?_
      have hc : Continuous (fun u : ℝ ↦
          ‖(Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
            Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))) * x k‖ ^ 2) := by
        fun_prop
      simpa using hc.continuousAt.tendsto (x := t)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hfin_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2)))
    refine ⟨δ, hδ, fun u _ hd ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖heatOp u x - heatOp t x‖ ^ 2 =
        ∑' k : ℕ, ‖(Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
          Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))) * x k‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum hp (heatOp u x - heatOp t x)
      have heq : ∀ k : ℕ, (heatOp u x - heatOp t x) k =
          (Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
            Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))) * x k := fun k ↦ by
        change Real.exp _ * x k - Real.exp _ * x k = _; ring
      simpa [heq, Real.rpow_two] using h1
    have hpt : ∀ k : ℕ, ‖(Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
          Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))) * x k‖ ^ 2 ≤ 4 * ‖x k‖ ^ 2 := fun k ↦ by
      have h1 : |Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
          Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))| ≤ 2 := by
        have hu : Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg (sq_nonneg (k + 1 : ℝ)) (le_max_right u 0)))
        have ht' : Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg (sq_nonneg (k + 1 : ℝ)) (le_max_right t 0)))
        exact (abs_sub _ _).trans (by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
      rw [norm_mul, Real.norm_eq_abs, mul_pow]
      have : |Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
          Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))| ^ 2 ≤ 4 := by
        nlinarith [abs_nonneg (Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
          Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0)))]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hs_diff : Summable (fun k : ℕ ↦ ‖(Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
        Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))) * x k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hsum.mul_left 4)
    have hsplit_d := hs_diff.sum_add_tsum_nat_add N
    have hsplit_x := hsum.sum_add_tsum_nat_add N
    have htail_le : (∑' k : ℕ, ‖(Real.exp (-(((k + N : ℕ) + 1 : ℝ) ^ 2 * max u 0)) -
          Real.exp (-(((k + N : ℕ) + 1 : ℝ) ^ 2 * max t 0))) * x (k + N)‖ ^ 2) ≤
        4 * (∑' k : ℕ, ‖x (k + N)‖ ^ 2) := by
      have hs1 := hs_diff.comp_injective (add_left_injective N)
      have hs2 := (hsum.comp_injective (add_left_injective N)).mul_left 4
      exact (hs1.tsum_le_tsum (fun k ↦ hpt (k + N)) hs2).trans_eq tsum_mul_left
    have hfin_lt : (∑ k ∈ Finset.range N, ‖(Real.exp (-((k + 1 : ℝ) ^ 2 * max u 0)) -
        Real.exp (-((k + 1 : ℝ) ^ 2 * max t 0))) * x k‖ ^ 2) < ε ^ 2 / 2 :=
      hball hd
    have hsq_lt : ‖heatOp u x - heatOp t x‖ ^ 2 < ε ^ 2 := by
      rw [hsq, ← hsplit_d]; linarith
    nlinarith [norm_nonneg (heatOp u x - heatOp t x)]

/-- Exponential stability of the 1D Dirichlet heat semigroup: `‖S_heat(t)‖ ≤ 1 * exp(-t)`. -/
theorem heatSemigroup_hasGrowthBound : heatSemigroup.HasGrowthBound 1 (-1) :=
  ⟨by norm_num, fun t ht ↦ by
    have h : ‖heatOp t‖ ≤ Real.exp (-max t 0) :=
      LinearMap.mkContinuous_norm_le _ (Real.exp_pos (-max t 0)).le (heat_norm_le t)
    simpa [heatSemigroup, max_eq_left ht] using h⟩

/-- Trace-class noise directions `b k = (1 / (k + 1)) • e_k` with `∑' k, ‖b k‖² < ∞`. -/
def heatNoise (k : ℕ) : L2Seq := (1 / (k + 1 : ℝ)) • lp.single 2 k (1 : ℝ)

theorem heatNoise_hilbertSchmidt : Summable fun k : ℕ ↦ ‖heatNoise k‖ ^ 2 := by
  have heq : (fun k : ℕ ↦ ‖heatNoise k‖ ^ 2) = fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2) := by
    ext k
    have hpos : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
    have hs : ‖(lp.single 2 k (1 : ℝ) : L2Seq)‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
    rw [heatNoise, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, hs, mul_one, one_div_pow]
  rw [heq]
  have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
  exact h1.congr fun k ↦ by push_cast; rfl

/-- Uniform-in-time `L²` bound for the 1D stochastic heat equation convolution on `ℓ²(ℕ, ℝ)`:
`E[‖W_heat(t)‖²] ≤ (1/2) * ∑' k, ‖b_k‖²` for all `0 ≤ t ≤ T`. -/
theorem stochastic_heat_uniform_l2_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsCountableOrthoBrownian W ℱ μ) (T t : ℝ≥0) (htT : t ≤ T) :
    ‖stochConv heatSemigroup heatSemigroup_hasGrowthBound stdBasis heatNoise hW T t htT‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑' k : ℕ, ‖heatNoise k‖ ^ 2 := by
  have h := stochConv_uniform_l2_bound_of_expStable (by norm_num : (0 : ℝ) < 1)
    heatSemigroup heatSemigroup_hasGrowthBound stdBasis heatNoise heatNoise_hilbertSchmidt
    hW T t htT
  calc ‖stochConv heatSemigroup heatSemigroup_hasGrowthBound stdBasis heatNoise hW T t htT‖ ^ 2
      ≤ (1 ^ 2 / (2 * 1)) * ∑' k : ℕ, ‖heatNoise k‖ ^ 2 := h
    _ = (1 / 2 : ℝ) * ∑' k : ℕ, ‖heatNoise k‖ ^ 2 := by norm_num

/-- Global existence and uniqueness of mild solutions to the damped 1D stochastic heat equation
`dX = (Δ X - α X) dt + B dW` on `ℓ²(ℕ, ℝ)`. -/
theorem stochastic_heat_damped_mild_existsUnique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (T : ℝ≥0) (α : ℝ≥0) (x₀ : Lp L2Seq 2 μ)
    (W_noise : C(Set.Icc (0 : ℝ) (T : ℝ), Lp L2Seq 2 μ)) :
    ∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp L2Seq 2 μ),
      IsSPDEMildSolution heatSemigroup T (fun _ u ↦ (-(α : ℝ)) • u) x₀ W_noise X :=
  (existsUnique_semilinear_spde_mild (L := α) heatSemigroup heatSemigroup_hasGrowthBound T
    (fun _ u ↦ (-(α : ℝ)) • u)
    (fun X ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      have hrew : (Set.Icc (0 : ℝ) (T : ℝ)).domRestrict
          (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then (-(α : ℝ)) • X ⟨s, hs⟩ else 0) =
          fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦ (-(α : ℝ)) • X s := by
        funext s
        change (if hs : s.1 ∈ Set.Icc (0 : ℝ) (T : ℝ) then (-(α : ℝ)) • X ⟨s.1, hs⟩ else 0) = _
        rw [dite_eq_left s.2]
      rw [hrew]
      exact (continuous_const (y := (-(α : ℝ)))).smul X.continuous)
    (fun _ _ x y ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg α.coe_nonneg])
    x₀ W_noise).1

end OptimizationDynamicsTest.Dynamics.StochasticConvolution
