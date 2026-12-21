/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Transport.ContinuousPropagationOfChaos
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Pathwise Picard–Banach solver for multidimensional overdamped Langevin SDEs

Step-by-step Picard–Banach contraction on `C([0, δ], ℝ^d)` (`δ = 1 / (2 max L 0 + 1)`)
constructing the globally defined continuous pathwise solution `globalLangevinSol gradU L x₀ w`
of `X_t = x₀ - ∫₀ᵗ gradU(X_u) du + w(t)` for every `L`-Lipschitz vector field `gradU` on
`EuclideanSpace ℝ (Fin d)` and every continuous driving path `w`, with pathwise uniqueness
(`globalLangevinSol_unique`), semigroup flow (`globalLangevinSol_add`), continuity in `(x₀, w)`
(`continuous_globalLangevinSol_pair`), and causality (`globalLangevinSol_eq_of_eq_on_Iic`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology BigOperators

namespace OptimizationDynamics.Transport

variable {d : ℕ}

/-! ### 2. Pathwise Picard–Banach solver for the multidimensional Langevin SDE -/

lemma continuous_of_lip {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖) : Continuous gradU := by
  have hL : 0 ≤ max L 0 := le_max_right L 0
  refine (LipschitzWith.of_dist_le_mul (K := ⟨max L 0, hL⟩) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact (hlip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))

/-- Clamp a real time parameter `u` into the closed interval `[0, δ]`. -/
def clampIcc' (δ u : ℝ) : ℝ := max 0 (min u δ)

lemma continuous_clampIcc' (δ : ℝ) : Continuous (clampIcc' δ) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clampIcc'_mem_Icc {δ u : ℝ} (hδ : 0 ≤ δ) : clampIcc' δ u ∈ Set.Icc 0 δ :=
  ⟨le_max_left _ _, max_le hδ (min_le_right _ _)⟩

lemma clampIcc'_eq_self {δ u : ℝ} (hu : u ∈ Set.Icc 0 δ) : clampIcc' δ u = u := by
  simp only [clampIcc', min_eq_left hu.2, max_eq_right hu.1]

/-- Step length `δ = 1 / (2 L + 1)` guaranteeing a `(1 / 2)`-contractive Picard operator. -/
def picardStep (L : ℝ) : ℝ≥0 :=
  ⟨1 / (2 * max L 0 + 1), div_nonneg zero_le_one (by linarith [le_max_right L 0])⟩

lemma picardStep_pos (L : ℝ) : 0 < (picardStep L : ℝ) :=
  div_pos zero_lt_one (by linarith [le_max_right L 0])

lemma mul_picardStep_le_half {L : ℝ} (hL : 0 ≤ L) : L * (picardStep L : ℝ) ≤ 1 / 2 := by
  have hstep : (picardStep L : ℝ) = 1 / (2 * L + 1) := by
    change 1 / (2 * max L 0 + 1) = 1 / (2 * L + 1)
    rw [max_eq_left hL]
  rw [hstep]
  have hden : 0 < 2 * L + 1 := by linarith
  rw [mul_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Clamped extension of a continuous path on `[0, δ]` to all of `ℝ`. -/
def clampExtend {δ : ℝ} (hδ : 0 ≤ δ)
    (Y : C(Set.Icc (0 : ℝ) δ, EuclideanSpace ℝ (Fin d))) (u : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  Y ⟨clampIcc' δ u, clampIcc'_mem_Icc hδ⟩

lemma continuous_clampExtend {δ : ℝ} (hδ : 0 ≤ δ)
    (Y : C(Set.Icc (0 : ℝ) δ, EuclideanSpace ℝ (Fin d))) :
    Continuous (clampExtend hδ Y) :=
  Y.continuous.comp ((continuous_clampIcc' δ).subtype_mk fun _ ↦ clampIcc'_mem_Icc hδ)

lemma clampExtend_eq_self {δ : ℝ} (hδ : 0 ≤ δ)
    (Y : C(Set.Icc (0 : ℝ) δ, EuclideanSpace ℝ (Fin d))) {u : ℝ} (hu : u ∈ Set.Icc 0 δ) :
    clampExtend hδ Y u = Y ⟨u, hu⟩ := by
  simp only [clampExtend, clampIcc'_eq_self hu]

/-- One-step Picard operator on `C([0, δ], ℝ^d)` for `Y(t) = x₀ - ∫₀ᵗ gradU(Y(u) + w(u)) du`. -/
def picardOp (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d)))
    (Y : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d))) :
    C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d)) :=
  letI := Classical.propDecidable (∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
  let hδ : 0 ≤ (picardStep L : ℝ) := (picardStep L).2
  if hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖ then
    have hcont : Continuous (fun u : ℝ ↦ gradU (clampExtend hδ Y u + clampExtend hδ w u)) :=
      (continuous_of_lip hlip).comp
        ((continuous_clampExtend hδ Y).add (continuous_clampExtend hδ w))
    ⟨fun t ↦ x₀ - ∫ u in (0 : ℝ)..t.1, gradU (clampExtend hδ Y u + clampExtend hδ w u), by
      refine continuous_const.sub ?_
      exact (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩
  else
    ContinuousMap.const _ x₀

lemma picardOp_apply {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w Y : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc (0 : ℝ) (picardStep L : ℝ)) :
    picardOp gradU L x₀ w Y t =
      x₀ - ∫ u in (0 : ℝ)..t.1,
        gradU (clampExtend (picardStep L).2 Y u + clampExtend (picardStep L).2 w u) := by
  unfold picardOp
  rw [dite_eq_left hlip]
  rfl

lemma picardOp_dist_le {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ x₀' : EuclideanSpace ℝ (Fin d))
    (w w' Y Y' : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d))) :
    dist (picardOp gradU L x₀ w Y) (picardOp gradU L x₀' w' Y') ≤
      dist x₀ x₀' + (1 / 2 : ℝ) * dist w w' + (1 / 2 : ℝ) * dist Y Y' := by
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  rw [picardOp_apply hlip, picardOp_apply hlip, dist_eq_norm]
  have hcont1 : Continuous (fun u : ℝ ↦
      gradU (clampExtend (picardStep L).2 Y u + clampExtend (picardStep L).2 w u)) :=
    (continuous_of_lip hlip).comp
      ((continuous_clampExtend _ Y).add (continuous_clampExtend _ w))
  have hcont2 : Continuous (fun u : ℝ ↦
      gradU (clampExtend (picardStep L).2 Y' u + clampExtend (picardStep L).2 w' u)) :=
    (continuous_of_lip hlip).comp
      ((continuous_clampExtend _ Y').add (continuous_clampExtend _ w'))
  have hdiff : (x₀ - ∫ u in (0 : ℝ)..t.1,
        gradU (clampExtend (picardStep L).2 Y u + clampExtend (picardStep L).2 w u)) -
      (x₀' - ∫ u in (0 : ℝ)..t.1,
        gradU (clampExtend (picardStep L).2 Y' u + clampExtend (picardStep L).2 w' u)) =
      (x₀ - x₀') - ∫ u in (0 : ℝ)..t.1,
        (gradU (clampExtend (picardStep L).2 Y u + clampExtend (picardStep L).2 w u) -
         gradU (clampExtend (picardStep L).2 Y' u + clampExtend (picardStep L).2 w' u)) := by
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    abel
  rw [hdiff]
  have hbd (u : ℝ) :
      ‖gradU (clampExtend (picardStep L).2 Y u + clampExtend (picardStep L).2 w u) -
       gradU (clampExtend (picardStep L).2 Y' u + clampExtend (picardStep L).2 w' u)‖ ≤
      L * (dist Y Y' + dist w w') := by
    refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have hsub : (clampExtend (picardStep L).2 Y u + clampExtend (picardStep L).2 w u) -
        (clampExtend (picardStep L).2 Y' u + clampExtend (picardStep L).2 w' u) =
        (clampExtend (picardStep L).2 Y u - clampExtend (picardStep L).2 Y' u) +
        (clampExtend (picardStep L).2 w u - clampExtend (picardStep L).2 w' u) := by abel
    rw [hsub]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := Y) (g := Y')
        ⟨clampIcc' (picardStep L : ℝ) u, clampIcc'_mem_Icc (picardStep L).2⟩
    · rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := w) (g := w')
        ⟨clampIcc' (picardStep L : ℝ) u, clampIcc'_mem_Icc (picardStep L).2⟩
  have hint : ‖∫ u in (0 : ℝ)..t.1,
      (gradU (clampExtend (picardStep L).2 Y u + clampExtend (picardStep L).2 w u) -
       gradU (clampExtend (picardStep L).2 Y' u + clampExtend (picardStep L).2 w' u))‖ ≤
      (1 / 2 : ℝ) * (dist Y Y' + dist w w') := by
    calc ‖∫ u in (0 : ℝ)..t.1, _‖
        ≤ L * (dist Y Y' + dist w w') * |t.1 - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hbd u
      _ = (L * t.1) * (dist Y Y' + dist w w') := by
          rw [sub_zero, abs_of_nonneg t.2.1]; ring
      _ ≤ (L * (picardStep L : ℝ)) * (dist Y Y' + dist w w') := by gcongr; exact t.2.2
      _ ≤ (1 / 2 : ℝ) * (dist Y Y' + dist w w') := by gcongr; exact mul_picardStep_le_half hL
  calc ‖(x₀ - x₀') - ∫ u in (0 : ℝ)..t.1, _‖
      ≤ ‖x₀ - x₀'‖ + ‖∫ u in (0 : ℝ)..t.1, _‖ := norm_sub_le _ _
    _ ≤ dist x₀ x₀' + (1 / 2 : ℝ) * (dist Y Y' + dist w w') := by
        rw [dist_eq_norm]; exact add_le_add_right hint _
    _ = dist x₀ x₀' + (1 / 2 : ℝ) * dist w w' + (1 / 2 : ℝ) * dist Y Y' := by ring

lemma picardOp_contractingWith {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d))) :
    ContractingWith (1 / 2 : ℝ≥0) (picardOp gradU L x₀ w) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y Y' ↦ ?_⟩
  have h := picardOp_dist_le hL hlip x₀ x₀ w w Y Y'
  simpa using h

/-- Local Picard fixed point on `[0, δ]`. -/
def picardLocalSol (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d))) :
    C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d)) :=
  Filter.limUnder atTop (fun n : ℕ ↦ (picardOp gradU L x₀ w)^[n]
    (ContinuousMap.const _ x₀))

lemma picardLocalSol_eq_fixedPoint {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d))) :
    picardLocalSol gradU L x₀ w =
      (picardOp_contractingWith hL hlip x₀ w).fixedPoint (picardOp gradU L x₀ w) := by
  have ht := (picardOp_contractingWith hL hlip x₀ w).tendsto_iterate_fixedPoint
    (ContinuousMap.const _ x₀)
  exact ht.limUnder_eq

lemma picardLocalSol_integral_eq {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc (0 : ℝ) (picardStep L : ℝ)) :
    picardLocalSol gradU L x₀ w t =
      x₀ - ∫ u in (0 : ℝ)..t.1,
        gradU (clampExtend (picardStep L).2 (picardLocalSol gradU L x₀ w) u +
          clampExtend (picardStep L).2 w u) := by
  have hfp := (picardOp_contractingWith hL hlip x₀ w).fixedPoint_isFixedPt
  rw [← picardLocalSol_eq_fixedPoint hL hlip x₀ w] at hfp
  have := congrArg (fun f ↦ f t) hfp.symm
  rwa [picardOp_apply hlip] at this

lemma picardLocalSol_dist_le {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ x₀' : EuclideanSpace ℝ (Fin d))
    (w w' : C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d))) :
    dist (picardLocalSol gradU L x₀ w) (picardLocalSol gradU L x₀' w') ≤
      2 * dist x₀ x₀' + dist w w' := by
  have h1 : picardOp gradU L x₀ w (picardLocalSol gradU L x₀ w) =
      picardLocalSol gradU L x₀ w := by
    rw [picardLocalSol_eq_fixedPoint hL hlip]
    exact (picardOp_contractingWith hL hlip x₀ w).fixedPoint_isFixedPt
  have h2 : picardOp gradU L x₀' w' (picardLocalSol gradU L x₀' w') =
      picardLocalSol gradU L x₀' w' := by
    rw [picardLocalSol_eq_fixedPoint hL hlip]
    exact (picardOp_contractingWith hL hlip x₀' w').fixedPoint_isFixedPt
  have hd := picardOp_dist_le hL hlip x₀ x₀' w w'
    (picardLocalSol gradU L x₀ w) (picardLocalSol gradU L x₀' w')
  rw [h1, h2] at hd
  linarith

/-- Restriction of the shifted driving path `u ↦ w(k * δ + u) - w(k * δ)` to `[0, δ]`. -/
def blockDrive (L : ℝ) (k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d)) :=
  ⟨fun u ↦ w (k • picardStep L + u.1.toNNReal) - w (k • picardStep L),
    (w.continuous.comp (continuous_const.add
      (continuous_real_toNNReal.comp continuous_subtype_val))).sub continuous_const⟩

/-- Recursive block starting state `x_k = X(k * δ)` of the globally glued pathwise solution. -/
def globalLangevinBlock (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 =>
    let δ := picardStep L
    let xk := globalLangevinBlock gradU L x₀ w k
    let wk := blockDrive L k w
    picardLocalSol gradU L xk wk ⟨δ.1, ⟨δ.2, le_rfl⟩⟩ + wk ⟨δ.1, ⟨δ.2, le_rfl⟩⟩

/-- Solution value on block `k` at local offset `s ∈ [0, δ]`. -/
def globalLangevinAtBlock (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (picardStep L : ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  picardLocalSol gradU L (globalLangevinBlock gradU L x₀ w k) (blockDrive L k w) ⟨s, hs⟩ +
    blockDrive L k w ⟨s, hs⟩

lemma globalLangevinAtBlock_zero {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    globalLangevinAtBlock gradU L x₀ w k 0 ⟨le_rfl, (picardStep L).2⟩ =
      globalLangevinBlock gradU L x₀ w k := by
  dsimp [globalLangevinAtBlock]
  rw [picardLocalSol_integral_eq hL hlip]
  simp [blockDrive]

lemma globalLangevinAtBlock_delta (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    globalLangevinAtBlock gradU L x₀ w k (picardStep L : ℝ) ⟨(picardStep L).2, le_rfl⟩ =
      globalLangevinBlock gradU L x₀ w (k + 1) := rfl

lemma offset_mem_Icc (L : ℝ) (t : ℝ≥0) :
    (t : ℝ) - (⌊(t : ℝ) / (picardStep L : ℝ)⌋₊ : ℝ) * (picardStep L : ℝ) ∈
      Set.Icc (0 : ℝ) (picardStep L : ℝ) := by
  have hδ : 0 < (picardStep L : ℝ) := picardStep_pos L
  constructor
  · have hle : (⌊(t : ℝ) / (picardStep L : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) / (picardStep L : ℝ) :=
      Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ hδ).mp hle]
  · have hlt : (t : ℝ) / (picardStep L : ℝ) < (⌊(t : ℝ) / (picardStep L : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hδ).mp hlt]

/-- Globally defined pathwise solution of `X_t = x₀ - ∫₀ᵗ gradU(X_u) du + w(t)`. -/
def globalLangevinSol (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  let k : ℕ := ⌊(t : ℝ) / (picardStep L : ℝ)⌋₊
  let s : ℝ := (t : ℝ) - (k : ℝ) * (picardStep L : ℝ)
  globalLangevinAtBlock gradU L x₀ w k s (offset_mem_Icc L t)

lemma globalLangevinSol_eq_atBlock {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (picardStep L : ℝ)) :
    globalLangevinSol gradU L x₀ w (k • picardStep L + s.toNNReal) =
      globalLangevinAtBlock gradU L x₀ w k s hs := by
  have hδ : 0 < (picardStep L : ℝ) := picardStep_pos L
  rcases eq_or_lt_of_le hs.2 with rfl | hslt
  · have ht : ((k • picardStep L + (picardStep L : ℝ).toNNReal : ℝ≥0) : ℝ) / (picardStep L : ℝ) =
        (k + 1 : ℕ) := by
      rw [NNReal.coe_add, NNReal.coe_nsmul, Real.coe_toNNReal _ hδ.le, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp [hδ.ne']
    have hfl : ⌊((k • picardStep L + (picardStep L : ℝ).toNNReal : ℝ≥0) : ℝ) /
        (picardStep L : ℝ)⌋₊ = k + 1 := by
      rw [ht, Nat.floor_natCast]
    have hs0 : ((k • picardStep L + (picardStep L : ℝ).toNNReal : ℝ≥0) : ℝ) -
        ((k + 1 : ℕ) : ℝ) * (picardStep L : ℝ) = 0 := by
      rw [NNReal.coe_add, NNReal.coe_nsmul, Real.coe_toNNReal _ hδ.le, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]; ring
    have heq : globalLangevinSol gradU L x₀ w (k • picardStep L + (picardStep L : ℝ).toNNReal) =
        globalLangevinAtBlock gradU L x₀ w (k + 1) 0 ⟨le_rfl, hδ.le⟩ := by
      dsimp only [globalLangevinSol, globalLangevinAtBlock]
      simp only [hfl, hs0]
    rw [heq, globalLangevinAtBlock_zero hL hlip, globalLangevinAtBlock_delta]
  · have ht : ((k • picardStep L + s.toNNReal : ℝ≥0) : ℝ) / (picardStep L : ℝ) =
        (k : ℝ) + s / (picardStep L : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_nsmul, Real.coe_toNNReal _ hs.1, nsmul_eq_mul]
      field_simp [hδ.ne']
    have hfl : ⌊((k • picardStep L + s.toNNReal : ℝ≥0) : ℝ) / (picardStep L : ℝ)⌋₊ = k := by
      rw [ht]
      exact (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg k) (div_nonneg hs.1 hδ.le))).mpr
        ⟨by linarith [div_nonneg hs.1 hδ.le], by linarith [(div_lt_one hδ).mpr hslt]⟩
    have hseq : ((k • picardStep L + s.toNNReal : ℝ≥0) : ℝ) - (k : ℝ) * (picardStep L : ℝ) = s := by
      rw [NNReal.coe_add, NNReal.coe_nsmul, Real.coe_toNNReal _ hs.1, nsmul_eq_mul]; ring
    dsimp only [globalLangevinSol, globalLangevinAtBlock]
    simp only [hfl, hseq]

lemma globalLangevinSol_continuous {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    Continuous (globalLangevinSol gradU L x₀ w) := by
  have hδ : 0 < (picardStep L : ℝ) := picardStep_pos L
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let N : ℕ := ⌊(t : ℝ) / (picardStep L : ℝ)⌋₊ + 1
  have hT_gt : (t : ℝ) < (N : ℝ) * (picardStep L : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((t : ℝ) / (picardStep L : ℝ))
    have := (div_lt_iff₀ hδ).mp hlt
    simpa [N] using this
  have hclosed_cont (M : ℕ) : ContinuousOn (globalLangevinSol gradU L x₀ w)
      (Set.Icc 0 (M • picardStep L)) := by
    induction M with
    | zero =>
      have : Set.Icc (0 : ℝ≥0) ((0 : ℕ) • picardStep L) = {0} := by ext u; simp
      rw [this]; exact continuousOn_singleton _ _
    | succ M ih =>
      have hsub : Set.Icc (0 : ℝ≥0) ((M + 1) • picardStep L) =
          Set.Icc 0 (M • picardStep L) ∪ Set.Icc (M • picardStep L) ((M + 1) • picardStep L) := by
        ext u; simp only [Set.mem_Icc, Set.mem_union, zero_le, true_and]
        constructor
        · intro hu; rcases le_total u (M • picardStep L) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hu⟩
        · rintro (h | ⟨_, h⟩)
          · exact h.trans (by rw [add_nsmul, one_nsmul]; exact le_self_add)
          · exact h
      rw [hsub]
      refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      have hcont_block : Continuous (fun u : ℝ≥0 ↦
          let s : ℝ := (u : ℝ) - (M : ℝ) * (picardStep L : ℝ)
          let sc : ℝ := clampIcc' (picardStep L : ℝ) s
          picardLocalSol gradU L (globalLangevinBlock gradU L x₀ w M) (blockDrive L M w)
            ⟨sc, clampIcc'_mem_Icc hδ.le⟩ +
            blockDrive L M w ⟨sc, clampIcc'_mem_Icc hδ.le⟩) := by
        have hsc : Continuous (fun u : ℝ≥0 ↦
            (⟨clampIcc' (picardStep L : ℝ) ((u : ℝ) - (M : ℝ) * (picardStep L : ℝ)),
              clampIcc'_mem_Icc hδ.le⟩ : Set.Icc (0 : ℝ) (picardStep L : ℝ))) :=
          ((continuous_clampIcc' _).comp
            (NNReal.continuous_coe.sub continuous_const)).subtype_mk _
        exact ((picardLocalSol _ _ _ _).continuous.comp hsc).add
          ((blockDrive L M w).continuous.comp hsc)
      refine hcont_block.continuousOn.congr fun u hu ↦ ?_
      have hs_mem : (u : ℝ) - (M : ℝ) * (picardStep L : ℝ) ∈
          Set.Icc (0 : ℝ) (picardStep L : ℝ) := by
        constructor
        · have h1 : ((M • picardStep L : ℝ≥0) : ℝ) ≤ u := hu.1
          rw [NNReal.coe_nsmul, nsmul_eq_mul] at h1; linarith
        · have h2 : (u : ℝ) ≤ (((M + 1) • picardStep L : ℝ≥0) : ℝ) := hu.2
          rw [NNReal.coe_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h2; linarith
      have hu_eq : u = M • picardStep L + ((u : ℝ) - (M : ℝ) * (picardStep L : ℝ)).toNNReal := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add, NNReal.coe_nsmul, nsmul_eq_mul, Real.coe_toNNReal _ hs_mem.1]; ring
      conv_lhs => rw [hu_eq]
      rw [globalLangevinSol_eq_atBlock hL hlip x₀ w M hs_mem]
      simp [globalLangevinAtBlock, clampIcc'_eq_self hs_mem]
  have hmem : Set.Icc (0 : ℝ≥0) (N • picardStep L) ∈ 𝓝 t := by
    have hlt_nn : t < N • picardStep L := by
      have : (t : ℝ) < ((N • picardStep L : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_nsmul, nsmul_eq_mul]; exact hT_gt
      exact_mod_cast this
    refine Filter.mem_of_superset (Iio_mem_nhds hlt_nn) ?_
    intro u hu; exact ⟨zero_le, hu.le⟩
  exact (hclosed_cont N).continuousAt hmem

lemma globalLangevinSol_integral_eq {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    (hw0 : w 0 = 0) (t : ℝ≥0) :
    globalLangevinSol gradU L x₀ w t =
      x₀ - (∫ u in (0 : ℝ)..(t : ℝ),
        gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) + w t := by
  have hsol_cont : Continuous (fun u : ℝ ↦
      gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) :=
    (continuous_of_lip hlip).comp
      ((globalLangevinSol_continuous hL hlip x₀ w).comp continuous_real_toNNReal)
  have hblock_eq (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (picardStep L : ℝ)) :
      globalLangevinAtBlock gradU L x₀ w k s hs =
        globalLangevinBlock gradU L x₀ w k -
          (∫ u in ((k : ℝ) * (picardStep L : ℝ))..((k : ℝ) * (picardStep L : ℝ) + s),
            gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) +
          (w (k • picardStep L + s.toNNReal) - w (k • picardStep L)) := by
    dsimp [globalLangevinAtBlock]
    rw [picardLocalSol_integral_eq hL hlip]
    have hshift : (∫ v in (0 : ℝ)..s,
        gradU (clampExtend (picardStep L).2
          (picardLocalSol gradU L (globalLangevinBlock gradU L x₀ w k) (blockDrive L k w)) v +
          clampExtend (picardStep L).2 (blockDrive L k w) v)) =
        ∫ u in ((k : ℝ) * (picardStep L : ℝ))..((k : ℝ) * (picardStep L : ℝ) + s),
          gradU (globalLangevinSol gradU L x₀ w u.toNNReal) := by
      have hcongr : (∫ v in (0 : ℝ)..s,
          gradU (clampExtend (picardStep L).2
            (picardLocalSol gradU L (globalLangevinBlock gradU L x₀ w k) (blockDrive L k w)) v +
            clampExtend (picardStep L).2 (blockDrive L k w) v)) =
          ∫ v in (0 : ℝ)..s,
            gradU (globalLangevinSol gradU L x₀ w (k • picardStep L + v.toNNReal)) := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hv
        have hv_mem : v ∈ Set.Icc (0 : ℝ) (picardStep L : ℝ) := ⟨hv.1, hv.2.trans hs.2⟩
        have hc : clampIcc' (picardStep L : ℝ) v = v := clampIcc'_eq_self hv_mem
        simp only [clampExtend, globalLangevinSol_eq_atBlock hL hlip x₀ w k hv_mem,
          globalLangevinAtBlock]
        exact congrArg gradU (congrArg₂ (· + ·)
          (congrArg _ (Subtype.ext hc)) (congrArg _ (Subtype.ext hc)))
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_add_left
        (fun u : ℝ ↦ gradU (globalLangevinSol gradU L x₀ w u.toNNReal))
        ((k : ℝ) * (picardStep L : ℝ)) (a := (0 : ℝ)) (b := s)
      rw [add_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hv
      have : ((k : ℝ) * (picardStep L : ℝ) + v).toNNReal = k • picardStep L + v.toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg (Nat.cast_nonneg k)
          (NNReal.coe_nonneg _)) hv.1),
          NNReal.coe_add, NNReal.coe_nsmul, nsmul_eq_mul, Real.coe_toNNReal _ hv.1]
      rw [this]
    rw [hshift]; rfl
  have hgrid (k : ℕ) :
      globalLangevinBlock gradU L x₀ w k =
        x₀ - (∫ u in (0 : ℝ)..((k : ℝ) * (picardStep L : ℝ)),
          gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) + w (k • picardStep L) := by
    induction k with
    | zero => simp [globalLangevinBlock, hw0]
    | succ k ih =>
      rw [← globalLangevinAtBlock_delta,
        hblock_eq k ⟨NNReal.coe_nonneg _, le_rfl⟩, ih]
      have hadd_eq : ((k + 1 : ℕ) : ℝ) * (picardStep L : ℝ) =
          (k : ℝ) * (picardStep L : ℝ) + (picardStep L : ℝ) := by push_cast; ring
      have hnsmul : (k + 1) • picardStep L =
          k • picardStep L + (picardStep L : ℝ).toNNReal := by
        rw [add_nsmul, one_nsmul, Real.toNNReal_coe]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hsol_cont.intervalIntegrable (μ := volume) (0 : ℝ) ((k : ℝ) * (picardStep L : ℝ)))
        (hsol_cont.intervalIntegrable (μ := volume) ((k : ℝ) * (picardStep L : ℝ))
          ((k : ℝ) * (picardStep L : ℝ) + (picardStep L : ℝ)))
      have : ∫ u in (0 : ℝ)..((k + 1 : ℕ) : ℝ) * (picardStep L : ℝ),
          gradU (globalLangevinSol gradU L x₀ w u.toNNReal) =
          (∫ u in (0 : ℝ)..(k : ℝ) * (picardStep L : ℝ),
            gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) +
          ∫ u in (k : ℝ) * (picardStep L : ℝ)..((k : ℝ) * (picardStep L : ℝ) +
            (picardStep L : ℝ)), gradU (globalLangevinSol gradU L x₀ w u.toNNReal) := by
        rw [hadd_eq]; exact hsplit.symm
      rw [this, hnsmul]
      abel
  let k : ℕ := ⌊(t : ℝ) / (picardStep L : ℝ)⌋₊
  let s : ℝ := (t : ℝ) - (k : ℝ) * (picardStep L : ℝ)
  have hs := offset_mem_Icc L t
  have ht_eq : (k : ℝ) * (picardStep L : ℝ) + s = (t : ℝ) := by dsimp [s]; ring
  have ht_nn : k • picardStep L + s.toNNReal = t := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_nsmul, nsmul_eq_mul, Real.coe_toNNReal _ hs.1, ht_eq]
  change globalLangevinAtBlock gradU L x₀ w k s hs = _
  rw [hblock_eq k hs, hgrid k, ht_eq, ht_nn]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hsol_cont.intervalIntegrable (μ := volume) (0 : ℝ) ((k : ℝ) * (picardStep L : ℝ)))
    (hsol_cont.intervalIntegrable (μ := volume) ((k : ℝ) * (picardStep L : ℝ)) (t : ℝ))
  have hsub : ∫ u in (0 : ℝ)..(t : ℝ), gradU (globalLangevinSol gradU L x₀ w u.toNNReal) =
      (∫ u in (0 : ℝ)..(k : ℝ) * (picardStep L : ℝ),
        gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) +
      ∫ u in (k : ℝ) * (picardStep L : ℝ)..(t : ℝ),
        gradU (globalLangevinSol gradU L x₀ w u.toNNReal) := hsplit.symm
  rw [hsub]
  abel

/-- Pathwise uniqueness via Gronwall's inequality among all continuous solutions of the
multidimensional overdamped Langevin integral equation driven by `w`. -/
lemma globalLangevinSol_unique {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    {Y₁ Y₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hY₁ : Continuous Y₁) (hY₂ : Continuous Y₂)
    (heq₁ : ∀ t : ℝ≥0, Y₁ t = x₀ - (∫ u in (0 : ℝ)..(t : ℝ), gradU (Y₁ u.toNNReal)) + w t)
    (heq₂ : ∀ t : ℝ≥0, Y₂ t = x₀ - (∫ u in (0 : ℝ)..(t : ℝ), gradU (Y₂ u.toNNReal)) + w t)
    (t : ℝ≥0) : Y₁ t = Y₂ t := by
  have hcont₁ : Continuous (fun u : ℝ ↦ gradU (Y₁ u.toNNReal)) :=
    (continuous_of_lip hlip).comp (hY₁.comp continuous_real_toNNReal)
  have hcont₂ : Continuous (fun u : ℝ ↦ gradU (Y₂ u.toNNReal)) :=
    (continuous_of_lip hlip).comp (hY₂.comp continuous_real_toNNReal)
  let φ : ℝ → ℝ := fun u ↦ ‖Y₁ u.toNNReal - Y₂ u.toNNReal‖
  have hφ : ContinuousOn φ (Set.Icc 0 (t : ℝ)) :=
    (((hY₁.comp continuous_real_toNNReal).sub
      (hY₂.comp continuous_real_toNNReal)).norm).continuousOn
  have hgr : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), φ s ≤ 0 + L * ∫ u in (0 : ℝ)..s, φ u := by
    intro s hs
    rw [zero_add]
    have hdiff : Y₁ s.toNNReal - Y₂ s.toNNReal =
        -(∫ u in (0 : ℝ)..s, (gradU (Y₁ u.toNNReal) - gradU (Y₂ u.toNNReal))) := by
      rw [heq₁ s.toNNReal, heq₂ s.toNNReal, Real.coe_toNNReal _ hs.1,
        intervalIntegral.integral_sub (hcont₁.intervalIntegrable _ _)
          (hcont₂.intervalIntegrable _ _)]
      abel
    calc φ s = ‖Y₁ s.toNNReal - Y₂ s.toNNReal‖ := rfl
      _ = ‖∫ u in (0 : ℝ)..s, (gradU (Y₁ u.toNNReal) - gradU (Y₂ u.toNNReal))‖ := by
          rw [hdiff, norm_neg]
      _ ≤ ∫ u in (0 : ℝ)..s, ‖gradU (Y₁ u.toNNReal) - gradU (Y₂ u.toNNReal)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ u in (0 : ℝ)..s, L * φ u :=
          intervalIntegral.integral_mono_on hs.1
            ((hcont₁.sub hcont₂).norm.intervalIntegrable _ _)
            ((continuous_const.mul ((hY₁.comp continuous_real_toNNReal).sub
              (hY₂.comp continuous_real_toNNReal)).norm).intervalIntegrable _ _)
            fun u _ ↦ hlip _ _
      _ = L * ∫ u in (0 : ℝ)..s, φ u := intervalIntegral.integral_const_mul _ _
  have hbd := continuous_gronwall_const_le_exp t.2 hL hφ hgr (t : ℝ) ⟨t.2, le_rfl⟩
  rw [zero_mul] at hbd
  have hzero : ‖Y₁ t - Y₂ t‖ = 0 := by
    have : φ (t : ℝ) = ‖Y₁ t - Y₂ t‖ := by simp [φ]
    rw [this] at hbd
    exact le_antisymm hbd (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Continuity of `globalLangevinSol` in `(x₀, w)` at every fixed time `t : ℝ≥0`. -/
lemma continuous_globalLangevinSol_pair
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (t : ℝ≥0) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      globalLangevinSol gradU L p.1 p.2 t) := by
  have hblock_drive (k : ℕ) :
      Continuous (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ blockDrive L k w) := by
    refine ContinuousMap.continuous_of_continuous_uncurry (fun w ↦ blockDrive L k w) ?_
    change Continuous (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
        Set.Icc (0 : ℝ) (picardStep L : ℝ) ↦
      p.1 (k • picardStep L + p.2.1.toNNReal) - p.1 (k • picardStep L))
    have hev : Continuous (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ p.1 p.2) :=
      continuous_eval
    exact (hev.comp (continuous_fst.prodMk (continuous_const.add
      (continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd))))).sub
      (hev.comp (continuous_fst.prodMk continuous_const))
  have hloc_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      C(Set.Icc (0 : ℝ) (picardStep L : ℝ), EuclideanSpace ℝ (Fin d)) ↦
      picardLocalSol gradU L p.1 p.2) := by
    refine Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε / 3, by positivity, fun q hqp ↦ ?_⟩
    have hd := picardLocalSol_dist_le hL hlip q.1 p.1 q.2 p.2
    have h1 : dist q.1 p.1 < ε / 3 := (le_max_left _ _).trans_lt hqp
    have h2 : dist q.2 p.2 < ε / 3 := (le_max_right _ _).trans_lt hqp
    linarith
  have hblock_cont (k : ℕ) : Continuous (fun p :
      EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      globalLangevinBlock gradU L p.1 p.2 k) := by
    induction k with
    | zero => exact continuous_fst
    | succ k ih =>
      have hd : Continuous (fun p :
          EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ blockDrive L k p.2) :=
        (hblock_drive k).comp continuous_snd
      let tδ : Set.Icc (0 : ℝ) (picardStep L : ℝ) :=
        ⟨(picardStep L).1, ⟨NNReal.coe_nonneg _, le_rfl⟩⟩
      have hsol : Continuous (fun p :
          EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
          picardLocalSol gradU L (globalLangevinBlock gradU L p.1 p.2 k)
            (blockDrive L k p.2) tδ) :=
        continuous_eval.comp ((hloc_cont.comp (ih.prodMk hd)).prodMk continuous_const)
      have heval : Continuous (fun p :
          EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
          blockDrive L k p.2 tδ) :=
        continuous_eval.comp (hd.prodMk continuous_const)
      exact hsol.add heval
  let k : ℕ := ⌊(t : ℝ) / (picardStep L : ℝ)⌋₊
  let s : ℝ := (t : ℝ) - (k : ℝ) * (picardStep L : ℝ)
  have hd : Continuous (fun p :
      EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ blockDrive L k p.2) :=
    (hblock_drive k).comp continuous_snd
  have hsol : Continuous (fun p :
      EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      picardLocalSol gradU L (globalLangevinBlock gradU L p.1 p.2 k)
        (blockDrive L k p.2) ⟨s, offset_mem_Icc L t⟩) :=
    continuous_eval.comp ((hloc_cont.comp ((hblock_cont k).prodMk hd)).prodMk continuous_const)
  have heval : Continuous (fun p :
      EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      blockDrive L k p.2 ⟨s, offset_mem_Icc L t⟩) :=
    continuous_eval.comp (hd.prodMk continuous_const)
  exact hsol.add heval

/-- Pathwise semigroup / flow property of `globalLangevinSol`. -/
lemma globalLangevinSol_add {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    (hw0 : w 0 = 0) (t₁ t₂ : ℝ≥0) :
    globalLangevinSol gradU L x₀ w (t₁ + t₂) =
      globalLangevinSol gradU L (globalLangevinSol gradU L x₀ w t₁)
        ⟨fun u ↦ w (t₁ + u) - w t₁,
          (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩ t₂ := by
  let w' : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun u ↦ w (t₁ + u) - w t₁,
      (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
  have hw'0 : w' 0 = 0 := by simp [w']
  refine globalLangevinSol_unique hL hlip
    ((globalLangevinSol_continuous hL hlip x₀ w).comp (continuous_const.add continuous_id))
    (globalLangevinSol_continuous hL hlip (globalLangevinSol gradU L x₀ w t₁) w')
    (fun s ↦ ?_)
    (fun s ↦ globalLangevinSol_integral_eq hL hlip _ w' hw'0 s) t₂
  change globalLangevinSol gradU L x₀ w (t₁ + s) =
    (globalLangevinSol gradU L x₀ w t₁ -
      ∫ u in (0 : ℝ)..(s : ℝ), gradU (globalLangevinSol gradU L x₀ w (t₁ + u.toNNReal))) + w' s
  rw [globalLangevinSol_integral_eq hL hlip x₀ w hw0 (t₁ + s),
    globalLangevinSol_integral_eq hL hlip x₀ w hw0 t₁]
  have hcont : Continuous (fun u : ℝ ↦ gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) :=
    (continuous_of_lip hlip).comp
      ((globalLangevinSol_continuous hL hlip x₀ w).comp continuous_real_toNNReal)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (t₁ : ℝ))
    (hcont.intervalIntegrable (μ := volume) (t₁ : ℝ) ((t₁ : ℝ) + (s : ℝ)))
  have hshift : (∫ u in (t₁ : ℝ)..((t₁ : ℝ) + (s : ℝ)),
      gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) =
      ∫ v in (0 : ℝ)..(s : ℝ),
        gradU (globalLangevinSol gradU L x₀ w (t₁ + v.toNNReal)) := by
    have h := intervalIntegral.integral_comp_add_left
      (fun u : ℝ ↦ gradU (globalLangevinSol gradU L x₀ w u.toNNReal))
      (t₁ : ℝ) (a := (0 : ℝ)) (b := (s : ℝ))
    rw [add_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg s)] at hv
    have : ((t₁ : ℝ) + v).toNNReal = t₁ + v.toNNReal := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg t₁) hv.1),
        NNReal.coe_add, Real.coe_toNNReal _ hv.1]
    rw [this]
  rw [NNReal.coe_add, ← hsplit, hshift]
  dsimp [w']; abel

/-- Dependence only on the past driving path on `[0, t₀]`. -/
lemma globalLangevinSol_eq_of_eq_on_Iic
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hw₁ : w₁ 0 = 0) (hw₂ : w₂ 0 = 0) {t₀ : ℝ≥0}
    (heq : ∀ u : ℝ≥0, u ≤ t₀ → w₁ u = w₂ u) :
    globalLangevinSol gradU L x₀ w₁ t₀ = globalLangevinSol gradU L x₀ w₂ t₀ := by
  let w_cl (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun u ↦ w (min u t₀), w.continuous.comp (continuous_id.min continuous_const)⟩
  have hcl_eq : w_cl w₁ = w_cl w₂ := by
    ext u i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      (heq (min u t₀) (min_le_right u t₀))
  have hmatch (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (hw0 : w 0 = 0) :
      globalLangevinSol gradU L x₀ w t₀ = globalLangevinSol gradU L x₀ (w_cl w) t₀ := by
    have hcont : Continuous (fun u : ℝ ↦
        gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) :=
      (continuous_of_lip hlip).comp
        ((globalLangevinSol_continuous hL hlip x₀ w).comp continuous_real_toNNReal)
    have hcont_c : Continuous (fun u : ℝ ↦
        gradU (globalLangevinSol gradU L x₀ (w_cl w) u.toNNReal)) :=
      (continuous_of_lip hlip).comp
        ((globalLangevinSol_continuous hL hlip x₀ (w_cl w)).comp continuous_real_toNNReal)
    let φ : ℝ → ℝ := fun u ↦
      ‖globalLangevinSol gradU L x₀ w u.toNNReal -
        globalLangevinSol gradU L x₀ (w_cl w) u.toNNReal‖
    have hφ : ContinuousOn φ (Set.Icc 0 (t₀ : ℝ)) :=
      (((globalLangevinSol_continuous hL hlip x₀ w).comp continuous_real_toNNReal).sub
        ((globalLangevinSol_continuous hL hlip x₀ (w_cl w)).comp
          continuous_real_toNNReal)).norm.continuousOn
    have hgr : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), φ s ≤ 0 + L * ∫ u in (0 : ℝ)..s, φ u := by
      intro s hs
      rw [zero_add]
      have hws : w s.toNNReal = w_cl w s.toNNReal := by
        dsimp [w_cl]
        rw [min_eq_left (by
          have : (s.toNNReal : ℝ) ≤ (t₀ : ℝ) := by rw [Real.coe_toNNReal _ hs.1]; exact hs.2
          exact_mod_cast this)]
      have hdiff : globalLangevinSol gradU L x₀ w s.toNNReal -
          globalLangevinSol gradU L x₀ (w_cl w) s.toNNReal =
          -(∫ u in (0 : ℝ)..s,
            (gradU (globalLangevinSol gradU L x₀ w u.toNNReal) -
             gradU (globalLangevinSol gradU L x₀ (w_cl w) u.toNNReal))) := by
        rw [globalLangevinSol_integral_eq hL hlip x₀ w hw0 s.toNNReal,
          globalLangevinSol_integral_eq hL hlip x₀ (w_cl w) (by simp [w_cl, hw0]) s.toNNReal,
          hws, Real.coe_toNNReal _ hs.1,
          intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
            (hcont_c.intervalIntegrable _ _)]
        abel
      calc φ s = ‖∫ u in (0 : ℝ)..s, _‖ := by dsimp [φ]; rw [hdiff, norm_neg]
        _ ≤ ∫ u in (0 : ℝ)..s, ‖_‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ u in (0 : ℝ)..s, L * φ u :=
            intervalIntegral.integral_mono_on hs.1
              ((hcont.sub hcont_c).norm.intervalIntegrable _ _)
              ((continuous_const.mul (((globalLangevinSol_continuous hL hlip x₀ w).comp
                continuous_real_toNNReal).sub ((globalLangevinSol_continuous hL hlip x₀
                (w_cl w)).comp continuous_real_toNNReal)).norm).intervalIntegrable _ _)
              fun u _ ↦ hlip _ _
        _ = L * ∫ u in (0 : ℝ)..s, φ u := intervalIntegral.integral_const_mul _ _
    have hbd := continuous_gronwall_const_le_exp t₀.2 hL hφ hgr (t₀ : ℝ) ⟨t₀.2, le_rfl⟩
    rw [zero_mul] at hbd
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa [φ] using hbd) (norm_nonneg _)))
  rw [hmatch w₁ hw₁, hmatch w₂ hw₂, hcl_eq]

end OptimizationDynamics.Transport
