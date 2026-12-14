/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Oracle.LinearSpan
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# The quadratic chain for linear-span methods

The quadratic is the energy of successive coordinate differences, with a left
boundary value of one. Its gradient can reveal at most one new coordinate.
The objective at any vector vanishing after the first `n` coordinates is
bounded below by Cauchy–Schwarz on the first `n + 1` differences.
-/

public section

open Finset
open scoped InnerProductSpace

namespace OptimizationDynamics

private noncomputable def chainCoordinate (d k : ℕ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  if h : k < d then ContinuousLinearMap.proj ⟨k, h⟩ else 0

private noncomputable def chainDifference (d : ℕ) : ℕ → (Fin d → ℝ) →L[ℝ] ℝ
  | 0 => chainCoordinate d 0
  | k + 1 => chainCoordinate d (k + 1) - chainCoordinate d k

private def chainBoundary : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

/-- The Dirichlet energy of adjacent coordinate differences with the fixed left endpoint `1`. -/
noncomputable def quadraticChain {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ j ∈ range d, (chainDifference d j x - chainBoundary j) ^ 2) / 2

/-- The quadratic chain is convex on the entire coordinate space. -/
theorem convexOn_quadraticChain (d : ℕ) : ConvexOn ℝ Set.univ (quadraticChain (d := d)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let r := fun j z ↦ chainDifference d j z - chainBoundary j
  have hr (j : ℕ) : r j (a • x + b • y) = a * r j x + b * r j y := by
    simp only [r, map_add, map_smul, smul_eq_mul]
    linear_combination chainBoundary j * hab
  have hs (j : ℕ) : r j (a • x + b • y) ^ 2 ≤ a * r j x ^ 2 + b * r j y ^ 2 := by
    rw [hr]
    have heq : a * r j x ^ 2 + b * r j y ^ 2 - (a * r j x + b * r j y) ^ 2 =
        a * b * (r j x - r j y) ^ 2 := by
      linear_combination -(a * r j x ^ 2 + b * r j y ^ 2) * hab
    linarith only [heq, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r j x - r j y))]
  change (∑ j ∈ range d, r j (a • x + b • y) ^ 2) / 2 ≤
    a * ((∑ j ∈ range d, r j x ^ 2) / 2) + b * ((∑ j ∈ range d, r j y ^ 2) / 2)
  have h := sum_le_sum (s := range d) fun j _ ↦ hs j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith only [h]

/-- The Euclidean coordinate vector of the derivative of the quadratic chain. -/
noncomputable def quadraticChainGradient {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j ∈ range d, (chainDifference d j x - chainBoundary j) * chainDifference d j (Pi.single i 1)

private theorem hasFDerivAt_quadraticChain {d : ℕ} (x : Fin d → ℝ) :
    HasFDerivAt quadraticChain
      (∑ j ∈ range d, (chainDifference d j x - chainBoundary j) • chainDifference d j) x := by
  have h := (HasFDerivAt.fun_sum (u := range d) fun j _ ↦
    (((chainDifference d j).hasFDerivAt (x := x)).sub_const (chainBoundary j)).pow 2).const_mul
      (1 / 2 : ℝ)
  convert h using 1
  · funext y
    unfold quadraticChain
    ring
  · ext v
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

/-- Evaluating the differential on the coordinate vector `eᵢ` yields the oracle's `i`th response. -/
theorem fderiv_quadraticChain_basis {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ quadraticChain x (Pi.single i (1 : ℝ)) = quadraticChainGradient x i := by
  rw [(hasFDerivAt_quadraticChain x).fderiv]
  simp only [quadraticChainGradient, _root_.sum_apply, smul_apply, smul_eq_mul]

private def prefixSubmodule (d n : ℕ) : Submodule ℝ (Fin d → ℝ) where
  carrier := {x | ∀ i : Fin d, n ≤ i.val → x i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {x y} hx hy i hi := by change x i + y i = 0; rw [hx i hi, hy i hi, add_zero]
  smul_mem' c x hx i hi := by change c * x i = 0; rw [hx i hi, mul_zero]

private theorem chainGradient_mem_prefix {d n : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ prefixSubmodule d n) : quadraticChainGradient x ∈ prefixSubmodule d (n + 1) := by
  intro i hi
  have hcoord (k : ℕ) (hk : k ≠ i.val) : chainCoordinate d k (Pi.single i (1 : ℝ)) = 0 := by
    simp only [chainCoordinate]
    split_ifs with h
    · have hne : (⟨k, h⟩ : Fin d) ≠ i := fun e ↦ hk (congrArg Fin.val e)
      simp [hne]
    · rfl
  have hz (k : ℕ) (hk : n ≤ k) : chainCoordinate d k x = 0 := by
    simp only [chainCoordinate]
    split_ifs with h
    · exact hx ⟨k, h⟩ hk
    · rfl
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases hj : n + 1 ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simp [chainDifference, chainBoundary, hz (k + 1) (by omega), hz k (by omega)]
  · cases j with
    | zero => simp [chainDifference, hcoord 0 (by omega)]
    | succ j => simp [chainDifference, hcoord (j + 1) (by omega), hcoord j (by omega)]

/-- The all-ones vector minimizes the quadratic chain with value zero. -/
theorem quadraticChain_const_one (d : ℕ) : quadraticChain (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
  rw [quadraticChain]
  have hsum : ∑ j ∈ range d, (chainDifference d j (fun _ ↦ (1 : ℝ)) - chainBoundary j) ^ 2 = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hjd := mem_range.mp hj
    cases j with
    | zero => simp [chainDifference, chainBoundary, chainCoordinate, hjd]
    | succ j => simp [chainDifference, chainBoundary, chainCoordinate, hjd, show j < d by omega]
  rw [hsum, zero_div]

/-- **Quadratic chain lower bound.** At iteration `n < d`, an origin-started linear-span method
    on the `d`-coordinate chain still has objective gap at least `1 / (2(n+1))`. This differs from
    [nesterov2018] by isolating the exact chain bound before normalizing the Lipschitz and radius
    parameters and fixing the dimension as a function of the iteration budget. -/
@[main_result, cite nesterov2018 "Smooth convex black-box lower bound, quadratic chain"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := linearSpanFirstOrder)
    (mode := lowerBound)
    (rate := "Chain objective gap ≥ 1/(2(n+1)) for n < d")]
theorem quadraticChain_lower_bound_of_linear_span {d n : ℕ} (hn : n < d)
    {x : ℕ → Fin d → ℝ} (hx : IsLinearSpanTrajectory quadraticChainGradient x) :
    1 / (2 * ((n : ℝ) + 1)) ≤ quadraticChain (x n) := by
  have hmem := hx.mem_submodule (S := prefixSubmodule d)
    (fun _ _ hle _ hz i hi ↦ hz i (hle.trans hi)) (fun _ _ hz ↦ chainGradient_mem_prefix hz) n
  let r := fun j ↦ chainDifference d j (x n) - chainBoundary j
  have htel (m : ℕ) : ∑ j ∈ range (m + 1), r j = chainCoordinate d m (x n) - 1 := by
    induction m with
    | zero => simp [r, chainDifference, chainBoundary]
    | succ m ih =>
      rw [sum_range_succ, ih]
      simp [r, chainDifference, chainBoundary]
  have hz : chainCoordinate d n (x n) = 0 := by
    simpa [chainCoordinate, hn] using hmem ⟨n, hn⟩ le_rfl
  have hcs := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun _ ↦ (1 : ℝ)) r
  rw [show (∑ i ∈ range (n + 1), (1 : ℝ) * r i) = -1 by simp [htel, hz]] at hcs
  norm_num [card_range, nsmul_eq_mul] at hcs
  have hle : (∑ j ∈ range (n + 1), r j ^ 2) ≤ ∑ j ∈ range d, r j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hn)) fun j _ _ ↦ sq_nonneg (r j)
  change 1 / (2 * ((n : ℝ) + 1)) ≤ (∑ j ∈ range d, r j ^ 2) / 2
  rw [mul_comm (2 : ℝ), ← div_div,
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  calc
    1 ≤ (∑ j ∈ range (n + 1), r j ^ 2) * ((n : ℝ) + 1) := by simpa [mul_comm] using hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)

private noncomputable def chainCoordinates (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)

private noncomputable def chainDifferenceOperator (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (chainCoordinates d).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
    (fun i : Fin d ↦ (chainDifference d i).comp (chainCoordinates d).toContinuousLinearMap))

private theorem norm_chainDifferenceOperator_le (d : ℕ) :
    ‖chainDifferenceOperator d‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let c : ℕ → ℝ
    | 0 => 0
    | j + 1 => chainCoordinate d j x.ofLp
  have hc : ∑ j ∈ range d, (c (j + 1)) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun j ↦ (c (j + 1)) ^ 2)]
    exact sum_congr rfl fun j _ ↦ by simp [c, chainCoordinate, j.isLt]
  have hc' : (∑ j ∈ range d, c j ^ 2) ≤ ∑ j ∈ range d, c (j + 1) ^ 2 := by
    have hleft := sum_range_succ (fun j ↦ c j ^ 2) d
    have hright := sum_range_succ' (fun j ↦ c j ^ 2) d
    rw [show c 0 ^ 2 = 0 by simp [c], add_zero] at hright
    linarith only [hleft, hright, sq_nonneg (c d)]
  have he (j : ℕ) : chainDifference d j x.ofLp = c (j + 1) - c j := by
    cases j <;> simp [chainDifference, c]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin d, (chainDifference d i x.ofLp) ^ 2) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (chainDifference d j x.ofLp) ^ 2)]
  calc
    ∑ j ∈ range d, (chainDifference d j x.ofLp) ^ 2 ≤
        ∑ j ∈ range d, (2 * c (j + 1) ^ 2 + 2 * c j ^ 2) :=
      sum_le_sum fun j _ ↦ by
        rw [he]
        nlinarith only [sq_nonneg (c (j + 1) + c j)]
    _ ≤ (2 * ‖x‖) ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hc]
      nlinarith only [hc'.trans_eq hc]

/-- For every step budget `n` there is a convex quadratic in dimension `n + 1`
with `L`-Lipschitz gradient and a minimizer at distance `R` from the origin.
Every origin-started linear-span trajectory on this *same* quadratic has
objective gap at least `L R² / (8(n+1)²)` at step `n`. The bound differs from
[nesterov2018] by using one trailing coordinate and the linear-span model. -/
@[main_result, cite nesterov2018 "Smooth convex first-order lower bound via a quadratic chain"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := linearSpanFirstOrder)
    (mode := lowerBound)
    (rate := "Objective gap L R² / (8(n+1)²) in dimension n+1")]
theorem smoothConvex_first_order_lower_bound (n : ℕ)
    {L : NNReal} {R : ℝ} (hL : 0 < (L : ℝ)) (hR : 0 < R) :
    ∃ (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (p : EuclideanSpace ℝ (Fin (n + 1))),
      ConvexOn ℝ Set.univ f ∧ (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      LipschitzWith L g ∧ IsMinOn f Set.univ p ∧ ‖p‖ = R ∧
      ∀ x, IsLinearSpanTrajectory g x →
        (L : ℝ) * R ^ 2 / (8 * ((n : ℝ) + 1) ^ 2) ≤ f (x n) - f p := by
  let d := n + 1
  let E := EuclideanSpace ℝ (Fin d)
  let s := R / √(d : ℝ)
  let c := (L : ℝ) / 4
  let B : E →L[ℝ] (Fin d → ℝ) := s⁻¹ • (chainCoordinates d).toContinuousLinearMap
  let D := chainDifferenceOperator d
  let w : E := WithLp.toLp 2 (fun i : Fin d ↦ s * chainBoundary i)
  let p : E := WithLp.toLp 2 (fun _ : Fin d ↦ s)
  let f (z : E) := c * (‖D z - w‖ ^ 2 / 2)
  let g (z : E) := c • D.adjoint (D z - w)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hs : 0 < s := div_pos hR (Real.sqrt_pos.mpr hd)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : 4 * c = (L : ℝ) := by dsimp [c]; ring
  have hB (z : E) : s • B z = z.ofLp := by
    change s • (s⁻¹ • z.ofLp) = z.ofLp
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hcoord (z : E) (i : Fin d) : (D z - w) i =
      s * (chainDifference d i (B z) - chainBoundary i) := by
    change chainDifference d i z.ofLp - s * chainBoundary i = _
    rw [← hB z, map_smul, smul_eq_mul, mul_sub]
  have hval (z : E) : f z = c * s ^ 2 * quadraticChain (B z) := by
    simp only [f, EuclideanSpace.real_norm_sq_eq, hcoord, mul_pow, ← mul_sum, quadraticChain]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (chainDifference d j (B z) - chainBoundary j) ^ 2)]
    ring
  have hderiv (z : E) : HasFDerivAt f (innerSL ℝ (g z)) z := by
    have hD := ((D.hasFDerivAt (x := z)).sub_const w).norm_sq
    convert (hD.const_mul (c / 2)) using 1
    · funext u
      change c * (‖D u - w‖ ^ 2 / 2) = c / 2 * ‖D u - w‖ ^ 2
      ring
    · ext u
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
      change ⟪c • D.adjoint (D z - w), u⟫_ℝ = c / 2 * (2 * ⟪D z - w, D u⟫_ℝ)
      rw [real_inner_smul_left, D.adjoint_inner_left]
      ring
  have hlip : LipschitzWith L g := by
    have hD := norm_chainDifferenceOperator_le d
    have hDa : ‖D.adjoint‖ = ‖D‖ := ContinuousLinearMap.adjoint.norm_map D
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, g, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg hc]
    calc
      _ ≤ c * (‖D.adjoint‖ * ‖D (x - y)‖) :=
        mul_le_mul_of_nonneg_left (D.adjoint.le_opNorm _) hc
      _ ≤ c * (2 * (2 * ‖x - y‖)) := by
        rw [hDa]
        gcongr
        exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      _ = _ := by
        rw [dist_eq_norm]
        linarith only [congrArg (fun r : ℝ ↦ r * ‖x - y‖) hc']
  have hBg (z : E) : B (g z) = c • quadraticChainGradient (B z) := by
    ext i
    have hbase := hderiv z
    have hchain := ((hasFDerivAt_quadraticChain (B z)).comp z B.hasFDerivAt).const_mul (c * s ^ 2)
    simp only [Function.comp_apply] at hchain
    have hF : f = (fun u ↦ c * s ^ 2 * quadraticChain (B u)) := funext hval
    rw [← hF] at hchain
    have he := congrArg (fun T : E →L[ℝ] ℝ ↦ T (PiLp.single (p := 2) i (1 : ℝ)))
      (hbase.unique hchain)
    have heb : B (PiLp.single (p := 2) i (1 : ℝ)) = s⁻¹ • Pi.single i 1 := rfl
    have hin : ⟪g z, PiLp.single 2 i 1⟫_ℝ = g z i := by
      change ⟪g z, EuclideanSpace.single i 1⟫_ℝ = g z i
      simp [EuclideanSpace.inner_single_right]
    simp only [innerSL_apply_apply, hin, ContinuousLinearMap.comp_apply, smul_apply, heb,
      map_smul, smul_eq_mul, _root_.sum_apply] at he
    change s⁻¹ * g z i = c * quadraticChainGradient (B z) i
    rw [he]
    simp only [quadraticChainGradient]
    field_simp [hs.ne']
  have hBp : B p = fun _ ↦ 1 := by
    ext i
    change s⁻¹ * s = 1
    exact inv_mul_cancel₀ hs.ne'
  have hmin : f p = 0 := by rw [hval, hBp, quadraticChain_const_one, mul_zero]
  have hsq : s ^ 2 = R ^ 2 / (d : ℝ) := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt hd.le]
  have hpn : ‖p‖ = R := by
    apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ _ : Fin d, s ^ 2) = R ^ 2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]
    field_simp
  have hf : ConvexOn ℝ Set.univ f := by
    rw [show f = fun z ↦ (c * s ^ 2) • quadraticChain (B z) from funext hval]
    exact ((convexOn_quadraticChain d).comp_linearMap B.toLinearMap).smul (by positivity)
  refine ⟨f, g, p, hf, hderiv, hlip, ?_, hpn, fun x hx ↦ ?_⟩
  · intro z hz
    rw [hmin]
    dsimp [f]
    positivity
  have htraj : IsLinearSpanTrajectory quadraticChainGradient (fun j ↦ B (x j)) := by
    refine ⟨by change B (x 0) = 0; rw [hx.1, map_zero], fun j ↦ ?_⟩
    let V := Submodule.span ℝ {u | ∃ k ≤ j, u = quadraticChainGradient (B (x k))}
    change x (j + 1) ∈ V.comap B.toLinearMap
    refine (Submodule.span_le.mpr ?_) (hx.2 j)
    rintro _ ⟨k, hk, rfl⟩
    change B (g (x k)) ∈ V
    rw [hBg]
    exact V.smul_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hbound := quadraticChain_lower_bound_of_linear_span (show n < d by omega) htraj
  rw [hval, hmin, sub_zero]
  calc
    _ = c * s ^ 2 * (1 / (2 * ((n : ℝ) + 1))) := by
      rw [hsq]
      simp only [d, Nat.cast_add, Nat.cast_one, c]
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

alias nesterovQuadraticChain_lowerBound :=
  quadraticChain_lower_bound_of_linear_span

@[deprecated (since := "2026-12-13")]
alias exists_smoothConvex_lowerBound_of_linearSpan :=
  smoothConvex_first_order_lower_bound

@[deprecated (since := "2026-12-13")]
alias quadraticChain_lowerBound_of_linearSpan :=
  OptimizationDynamics.quadraticChain_lower_bound_of_linear_span

@[deprecated (since := "2026-12-13")]
alias smoothConvex_firstOrderLowerBound := OptimizationDynamics.smoothConvex_first_order_lower_bound

end OptimizationDynamics
