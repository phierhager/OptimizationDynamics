/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Variational
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Dynamics.MonotoneFlow.Semigroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Dynamics.MonotoneFlow.ImplicitEuler
import Mathlib.Algebra.Order.Ring.Star
import OptimizationDynamics.Dynamics.MonotoneFlow.Integral

/-!
# Constructed parabolic variational evolutions and backward adjoints

A bounded coercive bilinear form `a` on a real Hilbert space `V`, together with a
continuous dense embedding `ι : V →L[ℝ] H` into a real Hilbert pivot space `H`,
generates a maximal monotone operator on `H` via Lax–Milgram and Minty's theorem.
The implicit-Euler semigroup `semigroup` is constructed as a linear `C₀`-contraction
semigroup on `H`, without symmetry of `a`.

The transposed form `a.flip` generates the exact Hilbert adjoint semigroup
`adjointSemigroup`. Duhamel integration constructs unique continuous weak
solutions on `[0, T]` for `L²(0, T; H)` forcing and backward parabolic adjoint
solutions satisfying exact space-time state–adjoint duality.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.SetValuedOperator
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Parabolic

section OperatorAndSemigroup

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)

/-- The unbounded monotone graph on the pivot space `H` associated with `(ι, a)`:
`w ∈ parabolicOperator ι a y` means `y = ι yV` for some `yV : V` with
`a yV v = ⟪w, ι v⟫_H` for every test vector `v : V`. -/
def parabolicOperator : SetValuedOperator H :=
  fun y ↦ {w : H | ∃ yV : V, ι yV = y ∧ ∀ v : V, a yV v = ⟪w, ι v⟫_ℝ}

omit [CompleteSpace V] [CompleteSpace H] in
/-- Positive coercivity of `a` makes `parabolicOperator ι a` monotone on `H`. -/
theorem parabolicOperator_isMonotone (ha : IsCoercive a) :
    (parabolicOperator ι a).IsMonotone := by
  rintro y₁ y₂ w₁ w₂ ⟨u₁, rfl, hu₁⟩ ⟨u₂, rfl, hu₂⟩
  obtain ⟨c, hc, hco⟩ := ha
  have hdiff : inner ℝ (w₁ - w₂) (ι u₁ - ι u₂) = a (u₁ - u₂) (u₁ - u₂) := by
    rw [← map_sub ι, inner_sub_left, ← hu₁ (u₁ - u₂), ← hu₂ (u₁ - u₂),
      ← sub_apply (a u₁) (a u₂) (u₁ - u₂), ← map_sub a u₁ u₂]
  rw [hdiff]
  exact (mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).trans (hco (u₁ - u₂))

omit [CompleteSpace V] [CompleteSpace H] in
/-- The shifted variational form `⟪ι u, ι v⟫_H + γ * a u v` used for implicit-Euler steps. -/
def shiftedForm (γ : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ inner ℝ (ι u) (ι v) + γ * a u v
          map_add' := fun v₁ v₂ ↦ by
            simp only [map_add, inner_add_right, mul_add]; ring
          map_smul' := fun c v ↦ by
            simp only [map_smul, real_inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          add_apply, inner_add_left, mul_add]
        ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          smul_apply, real_inner_smul_left, smul_eq_mul, RingHom.id_apply]
        ring }
    (‖ι‖ ^ 2 + |γ| * ‖a‖)
    (fun u v ↦ by
      have h1 : |inner ℝ (ι u) (ι v)| ≤ ‖ι‖ ^ 2 * ‖u‖ * ‖v‖ := by
        calc |inner ℝ (ι u) (ι v)|
          _ ≤ ‖ι u‖ * ‖ι v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖ι‖ * ‖u‖) * (‖ι‖ * ‖v‖) :=
            mul_le_mul (ι.le_opNorm u) (ι.le_opNorm v) (norm_nonneg _) (by positivity)
          _ = ‖ι‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      have h2 : |γ * a u v| ≤ (|γ| * ‖a‖) * ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        calc |γ| * |a u v|
          _ ≤ |γ| * (‖a‖ * ‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (a.le_opNorm₂ u v) (abs_nonneg γ)
          _ = (|γ| * ‖a‖) * ‖u‖ * ‖v‖ := by ring
      calc ‖inner ℝ (ι u) (ι v) + γ * a u v‖
        _ = |inner ℝ (ι u) (ι v) + γ * a u v| := Real.norm_eq_abs _
        _ ≤ |inner ℝ (ι u) (ι v)| + |γ * a u v| := abs_add_le _ _
        _ ≤ ‖ι‖ ^ 2 * ‖u‖ * ‖v‖ + (|γ| * ‖a‖) * ‖u‖ * ‖v‖ := add_le_add h1 h2
        _ = (‖ι‖ ^ 2 + |γ| * ‖a‖) * ‖u‖ * ‖v‖ := by ring)

omit [CompleteSpace V] [CompleteSpace H] in
@[simp]
theorem shiftedForm_apply (γ : ℝ) (u v : V) :
    shiftedForm ι a γ u v = ⟪ι u, ι v⟫_ℝ + γ * a u v := rfl

omit [CompleteSpace V] [CompleteSpace H] in
/-- For every positive step `γ`, the shifted variational form is coercive on `V`. -/
theorem isCoercive_shiftedForm (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ) :
    IsCoercive (shiftedForm ι a γ) := by
  obtain ⟨c, hc, hco⟩ := ha
  refine ⟨γ * c, mul_pos hγ hc, fun v ↦ ?_⟩
  rw [shiftedForm_apply]
  have h1 : 0 ≤ ⟪ι v, ι v⟫_ℝ := real_inner_self_nonneg
  have h2 : γ * c * ‖v‖ * ‖v‖ ≤ γ * a v v := by
    have := mul_le_mul_of_nonneg_left (hco v) hγ.le
    linarith only [this]
  linarith only [h1, h2]

/-- The `V`-valued resolvent solving `⟪ι u, ι v⟫_H + γ * a u v = ⟪z, ι v⟫_H`. -/
def resolventV (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ) : H →L[ℝ] V :=
  (solutionOperator (shiftedForm ι a γ) (isCoercive_shiftedForm ι a ha hγ)).comp
    (((ContinuousLinearMap.compL ℝ V H ℝ).flip ι).comp (innerSL ℝ))

omit [CompleteSpace H] in
theorem resolventV_spec (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ) (z : H) (v : V) :
    ⟪ι (resolventV ι a ha hγ z), ι v⟫_ℝ + γ * a (resolventV ι a ha hγ z) v = ⟪z, ι v⟫_ℝ :=
  (solutionOperator_spec (shiftedForm ι a γ) (isCoercive_shiftedForm ι a ha hγ) _ v).trans rfl

/-- The constructed linear resolvent on `H`: `resolventH ι a ha hγ = ι ∘ resolventV ι a ha hγ`. -/
def resolventH (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ) : H →L[ℝ] H :=
  ι.comp (resolventV ι a ha hγ)

omit [CompleteSpace H] in
theorem resolventH_isResolvent (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ) :
    (parabolicOperator ι a).IsResolvent γ (resolventH ι a ha hγ) := by
  intro z
  refine ⟨γ⁻¹ • (z - resolventH ι a ha hγ z), ?_, ?_⟩
  · refine ⟨resolventV ι a ha hγ z, rfl, fun v ↦ ?_⟩
    have hsp := resolventV_spec ι a ha hγ z v
    change ⟪resolventH ι a ha hγ z, ι v⟫_ℝ + γ * a (resolventV ι a ha hγ z) v = ⟪z, ι v⟫_ℝ at hsp
    have hsub : ⟪z, ι v⟫_ℝ - ⟪resolventH ι a ha hγ z, ι v⟫_ℝ =
        γ * a (resolventV ι a ha hγ z) v := by linarith only [hsp]
    rw [real_inner_smul_left, inner_sub_left, hsub, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  · simp [smul_smul, mul_inv_cancel₀ hγ.ne']

/-- **Maximal monotonicity of the parabolic variational operator.** Constructed from
Lax–Milgram on the shifted form and Minty's surjectivity characterization, without symmetry. -/
@[main_result, folklore]
theorem parabolicOperator_isMaximallyMonotone (ha : IsCoercive a) :
    (parabolicOperator ι a).IsMaximallyMonotone := by
  refine (isMaximallyMonotone_iff_iUnion_idAdd_eq_univ
    (parabolicOperator_isMonotone ι a ha) one_pos).mpr ?_
  refine eq_univ_of_forall fun z ↦ mem_iUnion.mpr ?_
  exact ⟨resolventH ι a ha one_pos z, resolventH_isResolvent ι a ha one_pos z⟩

theorem eulerStep_eq_resolventH (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ) (z : H) :
    (parabolicOperator_isMaximallyMonotone ι a ha).eulerStep γ z =
      resolventH ι a ha hγ z :=
  (parabolicOperator_isMonotone ι a ha).eq_of_mem_resolvent hγ.le
    ((parabolicOperator_isMaximallyMonotone ι a ha).isResolvent_eulerStep hγ z)
    (resolventH_isResolvent ι a ha hγ z)

theorem iterate_eulerStep_eq_resolventH (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ)
    (n : ℕ) (z : H) :
    ((parabolicOperator_isMaximallyMonotone ι a ha).eulerStep γ)^[n] z =
      ((resolventH ι a ha hγ : H → H)^[n]) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      eulerStep_eq_resolventH ι a ha hγ]

omit [CompleteSpace H] in
theorem mem_closure_domain_of_mem_range (ha : IsCoercive a) (u₀ : V) :
    ι u₀ ∈ closure (parabolicOperator ι a).domain := by
  have ⟨c, hc, hco⟩ := ha
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let K : ℝ := (‖a‖ / c) * ‖a‖ * ‖u₀‖ ^ 2
  have hK : 0 ≤ K := by positivity
  let γ : ℝ := min 1 (ε ^ 2 / (2 * (K + 1)))
  have hγ : 0 < γ := lt_min one_pos (by positivity)
  let u := resolventV ι a ha hγ (ι u₀)
  have hmem : ι u ∈ (parabolicOperator ι a).domain := by
    obtain ⟨w, hw, _⟩ := resolventH_isResolvent ι a ha hγ (ι u₀)
    exact ⟨w, hw⟩
  refine ⟨ι u, hmem, ?_⟩
  have hdiff : ∀ v : V, ⟪ι (u - u₀), ι v⟫_ℝ + γ * a (u - u₀) v = -γ * a u₀ v := by
    intro v
    have hsp := resolventV_spec ι a ha hγ (ι u₀) v
    rw [map_sub ι, map_sub a, sub_apply, inner_sub_left]
    linarith only [hsp]
  have htest := hdiff (u - u₀)
  have hVbound : c * ‖u - u₀‖ * ‖u - u₀‖ ≤ ‖a‖ * ‖u₀‖ * ‖u - u₀‖ := by
    have h1 : γ * (c * ‖u - u₀‖ * ‖u - u₀‖) ≤ γ * a (u - u₀) (u - u₀) :=
      mul_le_mul_of_nonneg_left (hco (u - u₀)) hγ.le
    have h2 : 0 ≤ ⟪ι (u - u₀), ι (u - u₀)⟫_ℝ := real_inner_self_nonneg
    have h3 : -γ * a u₀ (u - u₀) ≤ γ * (‖a‖ * ‖u₀‖ * ‖u - u₀‖) := by
      have ha_le : -a u₀ (u - u₀) ≤ ‖a‖ * ‖u₀‖ * ‖u - u₀‖ :=
        (neg_le_abs _).trans (a.le_opNorm₂ u₀ (u - u₀))
      nlinarith only [mul_le_mul_of_nonneg_left ha_le hγ.le]
    have hmul : γ * (c * ‖u - u₀‖ * ‖u - u₀‖) ≤ γ * (‖a‖ * ‖u₀‖ * ‖u - u₀‖) := by
      linarith only [htest, h1, h2, h3]
    exact le_of_mul_le_mul_left hmul hγ
  have hVnorm : ‖u - u₀‖ ≤ (‖a‖ / c) * ‖u₀‖ := by
    by_cases hu : u - u₀ = 0
    · simp only [hu, norm_zero]
      positivity
    · have hn : 0 < ‖u - u₀‖ := norm_pos_iff.mpr hu
      have hdiv : c * ‖u - u₀‖ ≤ ‖a‖ * ‖u₀‖ := by nlinarith only [hVbound, hn]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith only [hdiv]
  have hHsq : ‖ι u₀ - ι u‖ ^ 2 ≤ γ * K := by
    have hca : 0 ≤ γ * a (u - u₀) (u - u₀) :=
      mul_nonneg hγ.le ((mul_nonneg (mul_nonneg hc.le (norm_nonneg _))
        (norm_nonneg _)).trans (hco (u - u₀)))
    have ha_le : -a u₀ (u - u₀) ≤ ‖a‖ * ‖u₀‖ * ‖u - u₀‖ :=
      (neg_le_abs _).trans (a.le_opNorm₂ u₀ (u - u₀))
    have h1 : ⟪ι (u - u₀), ι (u - u₀)⟫_ℝ ≤ γ * (‖a‖ * ‖u₀‖ * ‖u - u₀‖) := by
      have h2 := mul_le_mul_of_nonneg_left ha_le hγ.le
      linarith only [htest, hca, h2]
    have h2 : γ * (‖a‖ * ‖u₀‖ * ‖u - u₀‖) ≤ γ * K := by
      apply mul_le_mul_of_nonneg_left _ hγ.le
      calc ‖a‖ * ‖u₀‖ * ‖u - u₀‖
        _ ≤ ‖a‖ * ‖u₀‖ * ((‖a‖ / c) * ‖u₀‖) :=
          mul_le_mul_of_nonneg_left hVnorm (by positivity)
        _ = K := by dsimp [K]; ring
    rw [real_inner_self_eq_norm_sq, map_sub, norm_sub_rev] at h1
    exact h1.trans h2
  have hlt : γ * K < ε ^ 2 := by
    have hle1 : γ ≤ ε ^ 2 / (2 * (K + 1)) := min_le_right _ _
    have hle2 : γ * K ≤ (ε ^ 2 / (2 * (K + 1))) * K :=
      mul_le_mul_of_nonneg_right hle1 hK
    have hlt3 : (ε ^ 2 / (2 * (K + 1))) * K < ε ^ 2 := by
      have hpos : 0 < K + 1 := by linarith only [hK]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith only [sq_pos_of_pos hε, hK]
    exact hle2.trans_lt hlt3
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
  exact hHsq.trans_lt hlt

omit [CompleteSpace H] in
/-- When `ι` has dense range in `H`, the domain of `parabolicOperator ι a` is dense in `H`. -/
theorem parabolicOperator_closure_domain (hι_dense : DenseRange ι) (ha : IsCoercive a) :
    closure (parabolicOperator ι a).domain = univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  have hz : z ∈ closure (range ι) := hι_dense.closure_range.symm ▸ mem_univ z
  refine isClosed_closure.closure_subset_iff.mpr ?_ hz
  rintro _ ⟨u₀, rfl⟩
  exact mem_closure_domain_of_mem_range ι a ha u₀

section Helpers

omit [CompleteSpace V] [CompleteSpace H] in
private theorem iterate_linear_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (n : ℕ) (x y : E) :
    (L : E → E)^[n] (x + y) = (L : E → E)^[n] x + (L : E → E)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem iterate_linear_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (n : ℕ) (c : ℝ) (x : E) :
    (L : E → E)^[n] (c • x) = c • (L : E → E)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem iterate_linear_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (n : ℕ) (x y : E) :
    (L : E → E)^[n] (x - y) = (L : E → E)^[n] x - (L : E → E)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

end Helpers

theorem mildEvolution_add_of_nonneg (hι_dense : DenseRange ι) (ha : IsCoercive a)
    {t : ℝ} (ht : 0 ≤ t) (x y : H) :
    (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t (x + y) =
      (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t x +
        (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t y := by
  have hA := parabolicOperator_isMaximallyMonotone ι a ha
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  have hx := hA.nonlinearExponentialFormula (hcl.symm ▸ mem_univ x) t
  have hy := hA.nonlinearExponentialFormula (hcl.symm ▸ mem_univ y) t
  have hxy := hA.nonlinearExponentialFormula (hcl.symm ▸ mem_univ (x + y)) t
  rcases ht.eq_or_lt with rfl | hpos
  · simp only [hA.mildEvolution_zero (hcl.symm ▸ mem_univ _)]
  · have hstep : ∀ n : ℕ,
        (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] (x + y) =
          (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] x +
            (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] y := by
      intro n
      have htn : 0 < t / ((n : ℝ) + 1) := div_pos hpos (by positivity)
      simp only [iterate_eulerStep_eq_resolventH ι a ha htn]
      exact iterate_linear_add (resolventH ι a ha htn) (n + 1) x y
    have hsum := hx.add hy
    simp_rw [← hstep] at hsum
    exact tendsto_nhds_unique hxy hsum

theorem mildEvolution_smul_of_nonneg (hι_dense : DenseRange ι) (ha : IsCoercive a)
    {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (x : H) :
    (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t (c • x) =
      c • (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t x := by
  have hA := parabolicOperator_isMaximallyMonotone ι a ha
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  have hx := hA.nonlinearExponentialFormula (hcl.symm ▸ mem_univ x) t
  have hcx := hA.nonlinearExponentialFormula (hcl.symm ▸ mem_univ (c • x)) t
  rcases ht.eq_or_lt with rfl | hpos
  · simp only [hA.mildEvolution_zero (hcl.symm ▸ mem_univ _)]
  · have hstep : ∀ n : ℕ,
        (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] (c • x) =
          c • (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] x := by
      intro n
      have htn : 0 < t / ((n : ℝ) + 1) := div_pos hpos (by positivity)
      simp only [iterate_eulerStep_eq_resolventH ι a ha htn]
      exact iterate_linear_smul (resolventH ι a ha htn) (n + 1) c x
    have hsm := hx.const_smul c
    simp_rw [← hstep] at hsm
    exact tendsto_nhds_unique hcx hsm

private theorem mildEvolution_zero_vec (hι_dense : DenseRange ι) (ha : IsCoercive a)
    {t : ℝ} (ht : 0 ≤ t) :
    (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t 0 = 0 := by
  simpa only [zero_smul] using mildEvolution_smul_of_nonneg ι a hι_dense ha ht 0 0

/-- The constructed linear `C₀`-contraction semigroup on `H` generated by `(ι, a)`,
extended by the identity for nonpositive times. -/
def semigroup (hι_dense : DenseRange ι) (ha : IsCoercive a) (t : ℝ) : H →L[ℝ] H :=
  if ht : 0 ≤ t then
    { toFun := (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t
      map_add' := mildEvolution_add_of_nonneg ι a hι_dense ha ht
      map_smul' := mildEvolution_smul_of_nonneg ι a hι_dense ha ht
      cont := by
        have hA := parabolicOperator_isMaximallyMonotone ι a ha
        have hcl := parabolicOperator_closure_domain ι a hι_dense ha
        exact (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
          simpa only [NNReal.coe_one, one_mul] using
            hA.dist_mildEvolution_le (hcl.symm ▸ mem_univ x) (hcl.symm ▸ mem_univ y) t).continuous }
  else
    ContinuousLinearMap.id ℝ H

theorem semigroup_apply_of_nonneg (hι_dense : DenseRange ι) (ha : IsCoercive a)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    semigroup ι a hι_dense ha t x =
      (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution t x := by
  simp [semigroup, ht]

theorem semigroup_zero (hι_dense : DenseRange ι) (ha : IsCoercive a) :
    semigroup ι a hι_dense ha 0 = ContinuousLinearMap.id ℝ H := by
  ext x
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  rw [semigroup_apply_of_nonneg ι a hι_dense ha le_rfl,
    (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution_zero (hcl.symm ▸ mem_univ x)]
  rfl

theorem semigroup_add (hι_dense : DenseRange ι) (ha : IsCoercive a)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    semigroup ι a hι_dense ha (s + t) x =
      semigroup ι a hι_dense ha s (semigroup ι a hι_dense ha t x) := by
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  rw [semigroup_apply_of_nonneg ι a hι_dense ha (add_nonneg hs ht),
    semigroup_apply_of_nonneg ι a hι_dense ha hs,
    semigroup_apply_of_nonneg ι a hι_dense ha ht]
  exact (parabolicOperator_isMaximallyMonotone ι a ha).mildEvolution_add
    (hcl.symm ▸ mem_univ x) hs ht

theorem semigroup_norm_le (hι_dense : DenseRange ι) (ha : IsCoercive a)
    (t : ℝ) (x : H) :
    ‖semigroup ι a hι_dense ha t x‖ ≤ ‖x‖ := by
  by_cases ht : 0 ≤ t
  · have hcl := parabolicOperator_closure_domain ι a hι_dense ha
    have hA := parabolicOperator_isMaximallyMonotone ι a ha
    rw [semigroup_apply_of_nonneg ι a hι_dense ha ht]
    have hd := hA.dist_mildEvolution_le (hcl.symm ▸ mem_univ x) (hcl.symm ▸ mem_univ 0) t
    rwa [mildEvolution_zero_vec ι a hι_dense ha ht, dist_zero_right, dist_zero_right] at hd
  · simp [semigroup, ht]

theorem semigroup_opNorm_le_one (hι_dense : DenseRange ι) (ha : IsCoercive a) (t : ℝ) :
    ‖semigroup ι a hι_dense ha t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using semigroup_norm_le ι a hι_dense ha t x

theorem continuousOn_semigroup_apply (hι_dense : DenseRange ι) (ha : IsCoercive a) (x : H) :
    ContinuousOn (fun t ↦ semigroup ι a hι_dense ha t x) (Ici 0) := by
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  have hc := (parabolicOperator_isMaximallyMonotone ι a ha).continuousOn_mildEvolution
    (hcl.symm ▸ mem_univ x)
  exact hc.congr fun t ht ↦ semigroup_apply_of_nonneg ι a hι_dense ha ht x

theorem continuous_semigroup_joint (hι_dense : DenseRange ι) (ha : IsCoercive a) :
    Continuous (fun p : NNReal × H ↦ semigroup ι a hι_dense ha (p.1 : ℝ) p.2) := by
  have hA := parabolicOperator_isMaximallyMonotone ι a ha
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  let e : NNReal × H → NNReal × closure (parabolicOperator ι a).domain :=
    fun p ↦ (p.1, ⟨p.2, hcl.symm ▸ mem_univ p.2⟩)
  have he : Continuous e :=
    continuous_fst.prodMk (continuous_snd.subtype_mk _)
  have hjoint := hA.continuous_mildEvolution_joint.comp he
  refine hjoint.congr fun p ↦ ?_
  exact (semigroup_apply_of_nonneg ι a hι_dense ha p.1.2 p.2).symm

/-- The adjoint semigroup generated by the transposed coercive form `a.flip`. -/
def adjointSemigroup (hι_dense : DenseRange ι) (ha : IsCoercive a) (t : ℝ) : H →L[ℝ] H :=
  semigroup ι a.flip hι_dense (isCoercive_flip a ha) t

omit [CompleteSpace H] in
theorem resolventH_adjoint (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ) (x y : H) :
    ⟪resolventH ι a ha hγ x, y⟫_ℝ =
      ⟪x, resolventH ι a.flip (isCoercive_flip a ha) hγ y⟫_ℝ := by
  set ux := resolventV ι a ha hγ x
  set vy := resolventV ι a.flip (isCoercive_flip a ha) hγ y
  have hx := resolventV_spec ι a ha hγ x vy
  have hy := resolventV_spec ι a.flip (isCoercive_flip a ha) hγ y ux
  have hflip : a.flip vy ux = a ux vy := rfl
  have hinn : ⟪ι ux, ι vy⟫_ℝ = ⟪ι vy, ι ux⟫_ℝ := (real_inner_comm (ι ux) (ι vy)).symm
  change ⟪ι ux, y⟫_ℝ = ⟪x, ι vy⟫_ℝ
  rw [real_inner_comm y (ι ux)]
  dsimp only [ux, vy] at hx hy hinn hflip ⊢
  rw [hflip] at hy
  linarith only [hx, hy, hinn]

omit [CompleteSpace H] in
theorem iterate_resolventH_adjoint (ha : IsCoercive a) {γ : ℝ} (hγ : 0 < γ)
    (n : ℕ) (x y : H) :
    ⟪((resolventH ι a ha hγ : H → H)^[n]) x, y⟫_ℝ =
      ⟪x, ((resolventH ι a.flip (isCoercive_flip a ha) hγ : H → H)^[n]) y⟫_ℝ := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      resolventH_adjoint ι a ha hγ, ih]

/-- **Semigroup adjoint duality.** The semigroup generated by the transposed form `a.flip`
is the exact Hilbert adjoint of `semigroup ι a hι_dense ha t`, for non-symmetric `a`. -/
@[main_result, folklore]
theorem semigroup_adjoint (hι_dense : DenseRange ι) (ha : IsCoercive a) (t : ℝ) :
    (semigroup ι a hι_dense ha t).adjoint = adjointSemigroup ι a hι_dense ha t := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  by_cases ht : 0 ≤ t
  · rcases ht.eq_or_lt with rfl | hpos
    · simp [semigroup_zero, adjointSemigroup]
    · have hA := parabolicOperator_isMaximallyMonotone ι a ha
      have hAs := parabolicOperator_isMaximallyMonotone ι a.flip (isCoercive_flip a ha)
      have hcl := parabolicOperator_closure_domain ι a hι_dense ha
      have hcls := parabolicOperator_closure_domain ι a.flip hι_dense (isCoercive_flip a ha)
      have h1 := hA.nonlinearExponentialFormula (hcl.symm ▸ mem_univ x) t
      have h2 := hAs.nonlinearExponentialFormula (hcls.symm ▸ mem_univ y) t
      have hl : Tendsto (fun n : ℕ ↦
          ⟪(hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] x, y⟫_ℝ)
          atTop (𝓝 ⟪semigroup ι a hι_dense ha t x, y⟫_ℝ) := by
        simpa only [semigroup_apply_of_nonneg ι a hι_dense ha ht] using h1.inner tendsto_const_nhds
      have hr : Tendsto (fun n : ℕ ↦
          ⟪x, (hAs.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] y⟫_ℝ)
          atTop (𝓝 ⟪x, adjointSemigroup ι a hι_dense ha t y⟫_ℝ) := by
        simpa only [adjointSemigroup,
          semigroup_apply_of_nonneg ι a.flip hι_dense (isCoercive_flip a ha) ht] using
          tendsto_const_nhds.inner h2
      have heq : ∀ n : ℕ,
          ⟪(hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] x, y⟫_ℝ =
            ⟪x, (hAs.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] y⟫_ℝ := by
        intro n
        have htn : 0 < t / ((n : ℝ) + 1) := div_pos hpos (by positivity)
        rw [iterate_eulerStep_eq_resolventH ι a ha htn,
          iterate_eulerStep_eq_resolventH ι a.flip (isCoercive_flip a ha) htn,
          iterate_resolventH_adjoint ι a ha htn]
      simp_rw [heq] at hl
      exact tendsto_nhds_unique hl hr
  · simp [semigroup, adjointSemigroup, ht]

end OperatorAndSemigroup

section StrongAndWeakEquations

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
  (hι_dense : DenseRange ι) (ha : IsCoercive a)

omit [CompleteSpace H] in
private theorem resolvent_telescope (γ : ℝ) (hγ : 0 < γ)
    {v₀ w₀ : H} (hw : w₀ ∈ parabolicOperator ι a v₀) (n : ℕ) :
    v₀ - ((resolventH ι a ha hγ : H → H)^[n]) v₀ =
      γ • ∑ k ∈ Finset.range n, ((resolventH ι a ha hγ : H → H)^[k + 1]) w₀ := by
  have hmem : v₀ = resolventH ι a ha hγ (v₀ + γ • w₀) :=
    (parabolicOperator_isMonotone ι a ha).eq_of_mem_resolvent hγ.le
      ⟨w₀, hw, rfl⟩ (resolventH_isResolvent ι a ha hγ (v₀ + γ • w₀))
  have hstep1 : v₀ - resolventH ι a ha hγ v₀ = γ • resolventH ι a ha hγ w₀ := by
    have hlin : resolventH ι a ha hγ (v₀ + γ • w₀) =
        resolventH ι a ha hγ v₀ + γ • resolventH ι a ha hγ w₀ := by
      rw [map_add, map_smul]
    rw [sub_eq_iff_eq_add, add_comm, ← hlin, ← hmem]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, smul_add, ← ih]
    have hdiff := congrArg ((resolventH ι a ha hγ : H → H)^[n]) hstep1
    rw [iterate_linear_sub, iterate_linear_smul, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply] at hdiff
    rw [← hdiff]
    abel

/-- Every trajectory of `semigroup` starting in the operator domain satisfies the
exact Bochner integral evolution equation `S(t) v₀ = v₀ - ∫ s in 0..t, S(s) w₀`. -/
theorem semigroup_integral_eq_of_mem {v₀ w₀ : H} (hw : w₀ ∈ parabolicOperator ι a v₀)
    {t : ℝ} (ht : 0 ≤ t) :
    semigroup ι a hι_dense ha t v₀ =
      v₀ - ∫ s in (0 : ℝ)..t, semigroup ι a hι_dense ha s w₀ := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [semigroup_zero]
  have hA := parabolicOperator_isMaximallyMonotone ι a ha
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  have hw_cl : w₀ ∈ closure (parabolicOperator ι a).domain := hcl.symm ▸ mem_univ w₀
  have hv_cl : v₀ ∈ closure (parabolicOperator ι a).domain := hcl.symm ▸ mem_univ v₀
  have hcont : ContinuousOn (fun s ↦ semigroup ι a hι_dense ha s w₀) (Icc 0 t) :=
    (continuousOn_semigroup_apply ι a hι_dense ha w₀).mono (fun _ hs ↦ hs.1)
  have hint_full : IntervalIntegrable (fun s ↦ semigroup ι a hι_dense ha s w₀) volume 0 t :=
    hcont.intervalIntegrable_of_Icc ht
  have hL : Tendsto (fun n : ℕ ↦
      v₀ - ((resolventH ι a ha (div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) :
        H → H)^[n + 1]) v₀)
      atTop (𝓝 (v₀ - semigroup ι a hι_dense ha t v₀)) := by
    have hlim := hA.nonlinearExponentialFormula hv_cl t
    rw [← semigroup_apply_of_nonneg ι a hι_dense ha ht v₀] at hlim
    have hlim' : Tendsto (fun n : ℕ ↦
        ((resolventH ι a ha (div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) :
          H → H)^[n + 1]) v₀)
        atTop (𝓝 (semigroup ι a hι_dense ha t v₀)) := by
      refine hlim.congr fun n ↦ ?_
      have htn : 0 < t / ((n : ℝ) + 1) := div_pos hpos (by positivity)
      rw [iterate_eulerStep_eq_resolventH ι a ha htn]
    exact tendsto_const_nhds.sub hlim'
  have hR : Tendsto (fun n : ℕ ↦
      (t / ((n : ℝ) + 1)) • ∑ k ∈ Finset.range (n + 1),
        ((resolventH ι a ha (div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) :
          H → H)^[k + 1]) w₀)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, semigroup ι a hι_dense ha s w₀)) := by
    have hu_cont : UniformContinuousOn (fun s ↦ semigroup ι a hι_dense ha s w₀) (Icc 0 t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont
    have hstep_lim : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
    have hunif := hA.implicit_euler_uniform_convergence hw_cl
      (fun n ↦ div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hstep_lim t
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hη : 0 < ε / (3 * t) := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu_cont (ε / (3 * t)) hη
    have hu_ev := Metric.tendstoUniformlyOn_iff.mp hunif (ε / (3 * t)) hη
    filter_upwards [hu_ev, hstep_lim.eventually (gt_mem_nhds hδ)] with n hn hstep_lt
    let h := t / ((n : ℝ) + 1)
    have hh : 0 < h := div_pos hpos (by positivity)
    have hmesh : ((n : ℝ) + 1) * h = t := by dsimp [h]; field_simp
    have hsum_int :
        ∑ k ∈ Finset.range (n + 1), ∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
          semigroup ι a hι_dense ha s w₀ =
          ∫ s in (0 : ℝ)..t, semigroup ι a hι_dense ha s w₀ := by
      have hpart := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n + 1)
        (a := fun k ↦ (k : ℝ) * h)
        (f := fun s ↦ semigroup ι a hι_dense ha s w₀) (fun k hk ↦ ?_)
      · simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one, hmesh] at hpart
        exact hpart
      · have hk1 : (k : ℝ) * h ∈ Icc 0 t := ⟨by positivity, by
          nlinarith only [show (k : ℝ) ≤ (n : ℝ) + 1 by exact_mod_cast hk.le,
            hmesh, hh.le]⟩
        have hk2 : ((k + 1 : ℕ) : ℝ) * h ∈ Icc 0 t := ⟨by positivity, by
          rw [Nat.cast_add, Nat.cast_one, ← hmesh]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hh.le⟩
        exact (hcont.mono (Icc_subset_Icc hk1.1 hk2.2)).intervalIntegrable_of_Icc
          (by rw [Nat.cast_add, Nat.cast_one]; nlinarith only [hh.le])
    have hsum_const :
        h • ∑ k ∈ Finset.range (n + 1), ((resolventH ι a ha hh : H → H)^[k + 1]) w₀ =
          ∑ k ∈ Finset.range (n + 1), ∫ _ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            ((resolventH ι a ha hh : H → H)^[k + 1]) w₀ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring]
    rw [dist_eq_norm, hsum_const, ← hsum_int, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have hcell : ∀ k ∈ Finset.range (n + 1),
        ‖(∫ _ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            ((resolventH ι a ha hh : H → H)^[k + 1]) w₀) -
          ∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            semigroup ι a hι_dense ha s w₀‖ ≤
          h * (ε / (3 * t) + ε / (3 * t)) := by
      intro k hk
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hk_le : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h := by nlinarith only [hh.le]
      have hk1_mem : ((k : ℝ) + 1) * h ∈ Icc 0 t := ⟨by positivity, by
        rw [← hmesh]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk_lt) hh.le⟩
      have hfloor : ⌊(((k : ℝ) + 1) * h) / h⌋₊ = k + 1 := by
        rw [mul_div_cancel_right₀ _ hh.ne']
        exact_mod_cast Nat.floor_natCast (k + 1)
      have hunif_k : dist (semigroup ι a hι_dense ha (((k : ℝ) + 1) * h) w₀)
          (((resolventH ι a ha hh : H → H)^[k + 1]) w₀) < ε / (3 * t) := by
        have h' := hn (((k : ℝ) + 1) * h) hk1_mem
        rw [hfloor, iterate_eulerStep_eq_resolventH ι a ha hh,
          ← semigroup_apply_of_nonneg ι a hι_dense ha hk1_mem.1] at h'
        exact h'
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        ((hcont.mono (Icc_subset_Icc (by positivity) hk1_mem.2)).intervalIntegrable_of_Icc hk_le)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε / (3 * t) + ε / (3 * t)) (fun s hs ↦ ?_)).trans ?_
      · have hs' : s ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) :=
          ⟨(uIoc_of_le hk_le ▸ hs).1.le, (uIoc_of_le hk_le ▸ hs).2⟩
        have hs_mem : s ∈ Icc 0 t :=
          ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) * h).trans hs'.1, hs'.2.trans hk1_mem.2⟩
        have hdist_s : dist (((k : ℝ) + 1) * h) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'.2)]
          have : ((k : ℝ) + 1) * h - s ≤ h := by linarith only [hs'.1]
          exact this.trans_lt hstep_lt
        have hmod_s := hmod _ hk1_mem _ hs_mem hdist_s
        rw [dist_comm] at hunif_k
        have htri := (dist_triangle (((resolventH ι a ha hh : H → H)^[k + 1]) w₀)
          (semigroup ι a hι_dense ha (((k : ℝ) + 1) * h) w₀)
          (semigroup ι a hι_dense ha s w₀)).trans_lt (add_lt_add hunif_k hmod_s)
        rw [dist_eq_norm] at htri
        exact htri.le
      · rw [abs_of_nonneg (by ring_nf; positivity : 0 ≤ ((k : ℝ) + 1) * h - (k : ℝ) * h),
          show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, mul_comm]
    calc ∑ k ∈ Finset.range (n + 1),
        ‖(∫ _ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            ((resolventH ι a ha hh : H → H)^[k + 1]) w₀) -
          ∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            semigroup ι a hι_dense ha s w₀‖
      _ ≤ ∑ _ ∈ Finset.range (n + 1), h * (ε / (3 * t) + ε / (3 * t)) :=
        Finset.sum_le_sum hcell
      _ = t * (ε / (3 * t) + ε / (3 * t)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          Nat.cast_add, Nat.cast_one, hmesh]
      _ = (2 / 3 : ℝ) * ε := by field_simp; ring
      _ < ε := by linarith only [hε]
  have heq : ∀ n : ℕ,
      v₀ - ((resolventH ι a ha (div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) :
        H → H)^[n + 1]) v₀ =
      (t / ((n : ℝ) + 1)) • ∑ k ∈ Finset.range (n + 1),
        ((resolventH ι a ha (div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) :
          H → H)^[k + 1]) w₀ := by
    intro n
    exact resolvent_telescope ι a ha _ (div_pos hpos (by positivity)) hw (n + 1)
  simp_rw [heq] at hL
  have hfin := tendsto_nhds_unique hL hR
  rw [← hfin]
  abel

/-- A domain trajectory is continuously differentiable on `(0, ∞)` and stays in the
operator domain with `d/dt (S t v₀) = - S t w₀ ∈ - parabolicOperator ι a (S t v₀)`. -/
theorem hasDerivAt_semigroup_of_mem {v₀ w₀ : H} (hw : w₀ ∈ parabolicOperator ι a v₀)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ semigroup ι a hι_dense ha s v₀)
      (-semigroup ι a hι_dense ha t w₀) t ∧
      semigroup ι a hι_dense ha t w₀ ∈
        parabolicOperator ι a (semigroup ι a hι_dense ha t v₀) := by
  have hcont : ContinuousOn (fun s ↦ semigroup ι a hι_dense ha s w₀) (Ici 0) :=
    continuousOn_semigroup_apply ι a hι_dense ha w₀
  have hi : HasDerivAt (fun s ↦ v₀ - ∫ r in (0 : ℝ)..s, semigroup ι a hι_dense ha r w₀)
      (-semigroup ι a hι_dense ha t w₀) t := by
    have hcont_Ioi : ContinuousOn (fun s ↦ semigroup ι a hι_dense ha s w₀) (Ioi 0) :=
      hcont.mono Ioi_subset_Ici_self
    have h1 := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
      ((hcont.mono (fun _ hs ↦ hs.1)).intervalIntegrable_of_Icc ht.le)
      (hcont_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      ((hcont_Ioi t ht).continuousAt (Ioi_mem_nhds ht))
    have hsub := (hasDerivAt_const t v₀).sub h1
    rw [zero_sub] at hsub
    exact hsub
  have hd : HasDerivAt (fun s ↦ semigroup ι a hι_dense ha s v₀)
      (-semigroup ι a hι_dense ha t w₀) t :=
    hi.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact semigroup_integral_eq_of_mem ι a hι_dense ha hw hs.le)
  have hA := parabolicOperator_isMaximallyMonotone ι a ha
  have hcl := parabolicOperator_closure_domain ι a hι_dense ha
  have hint := hA.mildEvolution_isIntegralSolution (hcl.symm ▸ mem_univ v₀)
  have hd_mild : HasDerivAt (fun s ↦ hA.mildEvolution s v₀)
      (-semigroup ι a hι_dense ha t w₀) t :=
    hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (semigroup_apply_of_nonneg ι a hι_dense ha hs.le v₀).symm)
  have hmem := hint.neg_mem_of_hasDerivAt hA ht hd_mild
  rw [neg_neg, ← semigroup_apply_of_nonneg ι a hι_dense ha ht.le v₀] at hmem
  exact ⟨hd, hmem⟩

/-- Continuous `V`-valued lifting of a domain semigroup trajectory via the unit-step
resolvent: `ι (semigroupLift t) = semigroup t v₀` and `a (semigroupLift t) v = ⟪S t w₀, ι v⟫_ℝ`. -/
def semigroupLift (v₀ w₀ : H) (t : ℝ) : V :=
  resolventV ι a ha one_pos (semigroup ι a hι_dense ha t v₀ + semigroup ι a hι_dense ha t w₀)

theorem continuousOn_semigroupLift (v₀ w₀ : H) :
    ContinuousOn (semigroupLift ι a hι_dense ha v₀ w₀) (Ici 0) :=
  (resolventV ι a ha one_pos).continuous.comp_continuousOn
    ((continuousOn_semigroup_apply ι a hι_dense ha v₀).add
      (continuousOn_semigroup_apply ι a hι_dense ha w₀))

theorem semigroupLift_spec {v₀ w₀ : H} (hw : w₀ ∈ parabolicOperator ι a v₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ι (semigroupLift ι a hι_dense ha v₀ w₀ t) = semigroup ι a hι_dense ha t v₀ ∧
      ∀ v : V, a (semigroupLift ι a hι_dense ha v₀ w₀ t) v =
        ⟪semigroup ι a hι_dense ha t w₀, ι v⟫_ℝ := by
  have hmem : semigroup ι a hι_dense ha t w₀ ∈
      parabolicOperator ι a (semigroup ι a hι_dense ha t v₀) := by
    rcases ht.eq_or_lt with rfl | hpos
    · simpa only [semigroup_zero, ContinuousLinearMap.id_apply] using hw
    · exact (hasDerivAt_semigroup_of_mem ι a hι_dense ha hw hpos).2
  have heq : semigroup ι a hι_dense ha t v₀ =
      resolventH ι a ha one_pos
        (semigroup ι a hι_dense ha t v₀ + semigroup ι a hι_dense ha t w₀) :=
    (parabolicOperator_isMonotone ι a ha).eq_of_mem_resolvent zero_le_one
      ⟨semigroup ι a hι_dense ha t w₀, hmem, by rw [one_smul]⟩
      (resolventH_isResolvent ι a ha one_pos _)
  refine ⟨heq.symm, fun v ↦ ?_⟩
  have hsp := resolventV_spec ι a ha one_pos
    (semigroup ι a hι_dense ha t v₀ + semigroup ι a hι_dense ha t w₀) v
  change ⟪ι (semigroupLift ι a hι_dense ha v₀ w₀ t), ι v⟫_ℝ +
      1 * a (semigroupLift ι a hι_dense ha v₀ w₀ t) v =
    ⟪semigroup ι a hι_dense ha t v₀ + semigroup ι a hι_dense ha t w₀, ι v⟫_ℝ at hsp
  change semigroup ι a hι_dense ha t v₀ = ι (semigroupLift ι a hι_dense ha v₀ w₀ t) at heq
  rw [← heq, one_mul, inner_add_left] at hsp
  linarith only [hsp]

/-- **Energy dissipation identity in `L²(0, T; V) ∩ C([0, T], H)`.** Every domain
trajectory has continuous `V`-values satisfying the exact energy balance. -/
@[main_result, folklore]
theorem semigroup_energy_identity {v₀ w₀ : H} (hw : w₀ ∈ parabolicOperator ι a v₀)
    {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * ‖semigroup ι a hι_dense ha T v₀‖ ^ 2 +
      ∫ t in (0 : ℝ)..T, a (semigroupLift ι a hι_dense ha v₀ w₀ t)
        (semigroupLift ι a hι_dense ha v₀ w₀ t) =
      (1 / 2 : ℝ) * ‖v₀‖ ^ 2 := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [semigroup_zero]
  let y (t : ℝ) := semigroup ι a hι_dense ha t v₀
  let u (t : ℝ) := semigroupLift ι a hι_dense ha v₀ w₀ t
  have hcont_y : ContinuousOn y (Icc 0 T) :=
    (continuousOn_semigroup_apply ι a hι_dense ha v₀).mono fun _ hs ↦ hs.1
  have hcont_w : ContinuousOn (fun t ↦ semigroup ι a hι_dense ha t w₀) (Icc 0 T) :=
    (continuousOn_semigroup_apply ι a hι_dense ha w₀).mono fun _ hs ↦ hs.1
  have hcont_e : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖y t‖ ^ 2) (Icc 0 T) :=
    continuousOn_const.mul (hcont_y.norm.pow 2)
  have hcont_g : ContinuousOn (fun t ↦ -⟪semigroup ι a hι_dense ha t w₀, y t⟫_ℝ) (Icc 0 T) :=
    (hcont_w.inner hcont_y).neg
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖y s‖ ^ 2)
        (-⟪semigroup ι a hι_dense ha t w₀, y t⟫_ℝ) t := by
    intro t ht
    have hd := (hasDerivAt_semigroup_of_mem ι a hι_dense ha hw ht.1).1
    have hsq := (hd.inner ℝ hd).const_mul (1 / 2 : ℝ)
    convert hsq using 1
    · ext s
      rw [real_inner_self_eq_norm_sq]
    · simp only [y, inner_neg_left, inner_neg_right, real_inner_comm]
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT_pos hderiv
    (hcont_g.intervalIntegrable_of_Icc hT)
    ((hcont_e 0 (left_mem_Icc.mpr hT)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hT_pos)))
    ((hcont_e T (right_mem_Icc.mpr hT)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hT_pos)))
  have h0 : y 0 = v₀ := by simp [y, semigroup_zero]
  have heq_int : ∫ t in (0 : ℝ)..T, (-⟪semigroup ι a hι_dense ha t w₀, y t⟫_ℝ) =
      -∫ t in (0 : ℝ)..T, a (u t) (u t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (uIcc_of_le hT ▸ ht).1
    have hsp := semigroupLift_spec ι a hι_dense ha hw ht0
    dsimp only [y, u]
    rw [← hsp.1, hsp.2 (semigroupLift ι a hι_dense ha v₀ w₀ t)]
  dsimp only [y, u] at hftc heq_int h0
  rw [heq_int, h0] at hftc
  linarith only [hftc]

end StrongAndWeakEquations

end OptimizationDynamics.PDE.Parabolic
