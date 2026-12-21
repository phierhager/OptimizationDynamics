/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.ProjectedFlow.Hypomonotone
import OptimizationDynamics.Meta.Provenance

/-!
# Hypomonotone and Cohypomonotone Operator Theory and Resolvents (`7.17`)

Develops set-valued `ρ`-hypomonotone and `ρ`-cohypomonotone (`ρ`-comonotone) operator theory on
arbitrary real Hilbert spaces `H`, extending `OptimizationDynamics.Operator.Basic` and
`OptimizationDynamics.Operator.Resolvent` (`[bauschke2017]`, `[rockafellar1976]`):

## Main definitions
* `SetValuedOperator.IsHypomonotone A ρ`: `-ρ ‖x - y‖² ≤ ⟪u - v, x - y⟫_ℝ` on the graph of `A`.
* `SetValuedOperator.IsCohypomonotone A ρ`: `-ρ ‖u - v‖² ≤ ⟪u - v, x - y⟫_ℝ` on the graph of `A`.
* `SetValuedOperator.inv A`: the inverse graph `fun u ↦ {x | u ∈ A x}`.

## Main results
* `cohypomonotone_iff_inv_hypomonotone`: exact inverse duality
  `A.IsCohypomonotone ρ ↔ A.inv.IsHypomonotone ρ`, zero-weakness recovery of monotonicity, shift
  reduction `A + ρ Id` monotone, and exact bridges to `IsCohypomonotoneOn` / `IsHypomonotoneOn`.
* `cohypomonotone_resolvent_averaged`: exact cocoercivity, single-valuedness, `1`-Lipschitz
  nonexpansiveness for `γ ≥ 2 ρ`, literal `γ / (2 (γ - ρ))`-averagedness for `γ > 2 ρ`, and
  proximal point Fejér descent / summable step differences for `ρ`-cohypomonotone operators.
* `hypomonotone_resolvent_lipschitz`: single-valuedness, sharp `(1 - γ ρ)⁻¹`-Lipschitz
  continuity, and fixed-point zero equivalence for `ρ`-hypomonotone resolvents with `γ ρ < 1`.
* `cohypomonotone_sharp_nonexpansive_witness`: exact sharpness certificate showing `A x = {-μ x}`
  is `μ⁻¹`-cohypomonotone, its resolvent at `γ = 2 / μ` is `-Id` (nonexpansive, not averaged with
  any `α < 1`), and for `1 / μ < γ < 2 / μ` its Lipschitz constant strictly exceeds `1`.
-/

@[expose] public section

open Set Filter
open scoped Topology InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inverse graph `A⁻¹` of a set-valued operator `A : SetValuedOperator H`. -/
def inv (A : SetValuedOperator H) : SetValuedOperator H := fun u ↦ {x | u ∈ A x}

/-- Set-valued `ρ`-hypomonotonicity: `-ρ ‖x - y‖² ≤ ⟪u - v, x - y⟫_ℝ` for all `(x, u), (y, v)` in
the graph of `A`. -/
def IsHypomonotone (A : SetValuedOperator H) (ρ : ℝ) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ A x → v ∈ A y → -ρ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ

/-- Set-valued `ρ`-cohypomonotonicity (`ρ`-comonotonicity): `-ρ ‖u - v‖² ≤ ⟪u - v, x - y⟫_ℝ` for
all `(x, u), (y, v)` in the graph of `A`. -/
def IsCohypomonotone (A : SetValuedOperator H) (ρ : ℝ) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ A x → v ∈ A y → -ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ

/-- **Inverse duality between hypomonotone and cohypomonotone operators (`7.17`,
`[bauschke2017]`).** On any real inner product space `H`:
1. `A.IsCohypomonotone ρ ↔ A.inv.IsHypomonotone ρ`;
2. at `ρ = 0`, both reduce identically to `A.IsMonotone`;
3. `A.IsHypomonotone ρ ↔ (A + ρ Id).IsMonotone`;
4. exact single-valued compatibility with `IsCohypomonotoneOn` and `IsHypomonotoneOn`.

This formalization differs from `[bauschke2017]` by unifying set-valued graph duality with the
existing `IsCohypomonotoneOn` and `IsHypomonotoneOn` APIs. -/
@[main_result, cite bauschke2017 "Monotone and comonotone operator duality"
  (relation := adapted)]
theorem cohypomonotone_iff_inv_hypomonotone (A : SetValuedOperator H) (ρ : ℝ) :
    (A.IsCohypomonotone ρ ↔ A.inv.IsHypomonotone ρ) ∧
    (A.IsHypomonotone 0 ↔ A.IsMonotone) ∧
    (A.IsCohypomonotone 0 ↔ A.IsMonotone) ∧
    (A.IsHypomonotone ρ ↔ (A.add (ofFunction fun x ↦ ρ • x)).IsMonotone) ∧
    (∀ T : H → H, (ofFunction T).IsCohypomonotone ρ ↔
      IsCohypomonotoneOn ρ (fun x ↦ innerSL ℝ (T x)) univ) ∧
    (∀ T : H → H, (ofFunction T).IsHypomonotone ρ ↔
      IsHypomonotoneOn univ ρ T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h u v x y hx hy
      rw [real_inner_comm]
      exact h hx hy
    · intro h x y u v hu hv
      rw [real_inner_comm]
      exact h hu hv
  · simp [IsHypomonotone, IsMonotone]
  · simp [IsCohypomonotone, IsMonotone]
  · constructor
    · rintro h x y _ _ ⟨a, ha, _, rfl, rfl⟩ ⟨b, hb, _, rfl, rfl⟩
      have hvec : (a + ρ • x) - (b + ρ • y) = (a - b) + ρ • (x - y) := by
        rw [smul_sub]; abel
      rw [hvec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [h ha hb]
    · intro h x y u v hu hv
      have hm := h ⟨u, hu, ρ • x, rfl, rfl⟩ ⟨v, hv, ρ • y, rfl, rfl⟩
      have hvec : (u + ρ • x) - (v + ρ • y) = (u - v) + ρ • (x - y) := by
        rw [smul_sub]; abel
      rw [hvec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hm
      linarith
  · intro T
    rw [isCohypomonotoneOn_innerSL_iff]
    constructor
    · intro h x _ y _
      exact h (mem_singleton (T x)) (mem_singleton (T y))
    · intro h x y u v hu hv
      rw [show u = T x from hu, show v = T y from hv]
      exact h (mem_univ x) (mem_univ y)
  · intro T
    constructor
    · intro h x _ y _
      exact h (mem_singleton (T x)) (mem_singleton (T y))
    · intro h x y u v hu hv
      rw [show u = T x from hu, show v = T y from hv]
      exact h x (mem_univ x) y (mem_univ y)

/-- **Conical nonexpansiveness, averagedness, and proximal-point convergence of cohypomonotone
resolvents (`7.17`, `[bauschke2017]`).** For any `ρ`-cohypomonotone set-valued operator `A` on a
real inner product space `H` with `0 ≤ ρ` and step size `γ > ρ`:
1. every pair `u ∈ A.resolvent γ x`, `v ∈ A.resolvent γ y` satisfies the exact Bauschke–Moursi–Wang
   conically nonexpansive inequality
   `‖u - v‖² - ⟪u - v, x - y⟫_ℝ ≤ (ρ / γ) * ‖(x - y) - (u - v)‖²`
   (hence `A.resolvent γ` is at most single-valued everywhere);
2. for any global resolvent `J` (`A.IsResolvent γ J`) with `γ > 2 * ρ`:
   - `IsAveraged (γ / (2 * (γ - ρ))) J` holds (with `α ∈ (1/2, 1)` when `ρ > 0`, and `α = 1/2`
     when `ρ = 0`, recovering `FirmlyNonexpansive J`),
   - `J` is globally `1`-Lipschitz (nonexpansive), and
   - `J x = x ↔ x ∈ A.zeros`;
3. for the proximal point iteration `x (k + 1) = J (x k)` with `γ > 2 * ρ` and `z ∈ A.zeros`,
   exact Fejér descent `‖x (k + 1) - z‖² + ((γ - 2 * ρ) / γ) * ‖x (k + 1) - x k‖² ≤ ‖x k - z‖²`
   holds for every `k`, so `∑' k, ‖x (k + 1) - x k‖² < ∞` and `‖x (k + 1) - x k‖ → 0`.

This formalization differs from `[bauschke2017]` by giving explicit `γ > 2 ρ` averagedness and
summable-step Fejér descent directly on `SetValuedOperator.resolvent`. -/
@[main_result, cite bauschke2017 "Comonotone resolvent averagedness"
  (relation := adapted)]
theorem cohypomonotone_resolvent_averaged {A : SetValuedOperator H} {ρ γ : ℝ}
    (hA : A.IsCohypomonotone ρ) (hρ : 0 ≤ ρ) (hγ : ρ < γ) :
    (∀ x y u v, u ∈ A.resolvent γ x → v ∈ A.resolvent γ y →
      ‖u - v‖ ^ 2 - ⟪u - v, x - y⟫_ℝ ≤ (ρ / γ) * ‖(x - y) - (u - v)‖ ^ 2) ∧
    (∀ x, (A.resolvent γ x).Subsingleton) ∧
    (∀ J : H → H, A.IsResolvent γ J → 2 * ρ < γ →
      IsAveraged (γ / (2 * (γ - ρ))) J ∧
      LipschitzWith 1 J ∧
      (∀ x, J x = x ↔ x ∈ A.zeros) ∧
      (∀ (z : H), z ∈ A.zeros → ∀ (x : ℕ → H), (∀ k, x (k + 1) = J (x k)) →
        (∀ k, ‖x (k + 1) - z‖ ^ 2 + ((γ - 2 * ρ) / γ) * ‖x (k + 1) - x k‖ ^ 2 ≤
          ‖x k - z‖ ^ 2) ∧
        Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
        Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))) := by
  have hγpos : 0 < γ := lt_of_le_of_lt hρ hγ
  have hconic : ∀ x y u v, u ∈ A.resolvent γ x → v ∈ A.resolvent γ y →
      ‖u - v‖ ^ 2 - ⟪u - v, x - y⟫_ℝ ≤ (ρ / γ) * ‖(x - y) - (u - v)‖ ^ 2 := by
    intro x y u v hu hv
    have hu' : γ⁻¹ • (x - u) ∈ A u := (mem_resolvent_iff hγpos.ne').mp hu
    have hv' : γ⁻¹ • (y - v) ∈ A v := (mem_resolvent_iff hγpos.ne').mp hv
    have hc := hA hu' hv'
    have hsub : γ⁻¹ • (x - u) - γ⁻¹ • (y - v) = γ⁻¹ • ((x - y) - (u - v)) := by
      simp only [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγpos.le),
      real_inner_smul_left, inner_sub_left, real_inner_comm (u - v) (x - y),
      real_inner_self_eq_norm_sq] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hγpos.le
    have hsimp : γ * (-ρ * (γ⁻¹ * ‖(x - y) - (u - v)‖) ^ 2) =
        -(ρ / γ) * ‖(x - y) - (u - v)‖ ^ 2 := by field_simp [hγpos.ne']
    have hsimp2 : γ * (γ⁻¹ * (⟪u - v, x - y⟫_ℝ - ‖u - v‖ ^ 2)) =
        ⟪u - v, x - y⟫_ℝ - ‖u - v‖ ^ 2 := by field_simp [hγpos.ne']
    rw [hsimp, hsimp2] at hmul
    linarith
  have hsingle : ∀ x, (A.resolvent γ x).Subsingleton := by
    intro x u hu v hv
    have h := hconic x x u v hu hv
    simp only [sub_self, inner_zero_right, zero_sub, norm_neg] at h
    have hcoef : 0 < 1 - ρ / γ := sub_pos.mpr ((div_lt_one hγpos).mpr hγ)
    have hz : ‖u - v‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖u - v‖]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  refine ⟨hconic, hsingle, fun J hJ h2ρ ↦ ?_⟩
  set α : ℝ := γ / (2 * (γ - ρ))
  have hgr : 0 < γ - ρ := sub_pos.mpr hγ
  have hα0 : 0 < α := div_pos hγpos (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let R : H → H := fun x ↦ (α⁻¹) • J x - (α⁻¹ - 1) • x
  have hrepr : ∀ x, J x = (1 - α) • x + α • R x := fun x ↦ by
    dsimp only [R]
    have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0.ne'
    have h2 : α * (α⁻¹ - 1) = 1 - α := by rw [mul_sub, mul_one, h1]
    rw [smul_sub, smul_smul, smul_smul, h1, h2]
    module
  have hRlip : LipschitzWith 1 R := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hd : R x - R y = (2 - 2 * ρ / γ) • (J x - J y) - (1 - 2 * ρ / γ) • (x - y) := by
      dsimp only [R]
      have ha : α⁻¹ = 2 - 2 * ρ / γ := by
        dsimp only [α]
        rw [inv_div]
        field_simp [hγpos.ne']
      rw [ha]; module
    rw [hd, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (by
        have hlt : ρ / γ < 1 := (div_lt_one hγpos).mpr hγ
        rw [mul_div_assoc]; linarith),
      Real.norm_of_nonneg (by
        have hlt : 2 * ρ / γ < 1 := (div_lt_one hγpos).mpr h2ρ
        linarith),
      real_inner_smul_left, real_inner_smul_right]
    have hc := hconic x y (J x) (J y) (hJ x) (hJ y)
    have hsq_diff : ‖(x - y) - (J x - J y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * ⟪J x - J y, x - y⟫_ℝ + ‖J x - J y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm (x - y) (J x - J y)]
    rw [hsq_diff] at hc
    have hcoef_pos : 0 < 1 - ρ / γ := sub_pos.mpr ((div_lt_one hγpos).mpr hγ)
    have hexp :
        ((2 - 2 * ρ / γ) * ‖J x - J y‖) ^ 2 -
          2 * ((2 - 2 * ρ / γ) * ((1 - 2 * ρ / γ) * ⟪J x - J y, x - y⟫_ℝ)) +
          ((1 - 2 * ρ / γ) * ‖x - y‖) ^ 2 - ‖x - y‖ ^ 2 =
        4 * (1 - ρ / γ) *
          (‖J x - J y‖ ^ 2 - ⟪J x - J y, x - y⟫_ℝ -
            (ρ / γ) * (‖x - y‖ ^ 2 - 2 * ⟪J x - J y, x - y⟫_ℝ + ‖J x - J y‖ ^ 2)) := by
      ring
    nlinarith [hc, hcoef_pos, hexp]
  have havg : IsAveraged α J := ⟨hα0, hα1, R, hRlip, hrepr⟩
  have hlip : LipschitzWith 1 J := havg.lipschitzWith_one
  have hfix : ∀ x, J x = x ↔ x ∈ A.zeros := fun x ↦ by
    constructor
    · intro hx
      have hmem := hJ.yosida_mem hγpos.ne' x
      simp only [yosida, hx, sub_self, smul_zero] at hmem
      exact hmem
    · intro hx
      have hmem : x ∈ A.resolvent γ x := (mem_resolvent_iff hγpos.ne').mpr
        (by simp only [sub_self, smul_zero]; exact hx)
      exact hsingle x (hJ x) hmem
  refine ⟨havg, hlip, hfix, fun z hz x hx ↦ ?_⟩
  have hfejer : ∀ k, ‖x (k + 1) - z‖ ^ 2 + ((γ - 2 * ρ) / γ) * ‖x (k + 1) - x k‖ ^ 2 ≤
      ‖x k - z‖ ^ 2 := by
    intro k
    have hzres : z ∈ A.resolvent γ z := (mem_resolvent_iff hγpos.ne').mpr
      (by simp only [sub_self, smul_zero]; exact hz)
    have hxres : x (k + 1) ∈ A.resolvent γ (x k) := by rw [hx k]; exact hJ (x k)
    have hc := hconic (x k) z (x (k + 1)) z hxres hzres
    have hsq1 : 2 * ⟪x (k + 1) - z, x k - z⟫_ℝ =
        ‖x (k + 1) - z‖ ^ 2 + ‖x k - z‖ ^ 2 - ‖(x k - z) - (x (k + 1) - z)‖ ^ 2 := by
      rw [norm_sub_sq_real (x k - z) (x (k + 1) - z),
        real_inner_comm (x k - z) (x (k + 1) - z)]; ring
    have heq : (x k - z) - (x (k + 1) - z) = x k - x (k + 1) := by abel
    rw [heq] at hsq1 hc
    rw [norm_sub_rev (x (k + 1)) (x k)]
    have hdiv : (γ - 2 * ρ) / γ = 1 - 2 * (ρ / γ) := by field_simp [hγpos.ne']
    rw [hdiv]
    linarith [hc, hsq1]
  have hcoef : 0 < (γ - 2 * ρ) / γ := div_pos (by linarith) hγpos
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖x 0 - z‖ ^ 2 / ((γ - 2 * ρ) / γ))
      (fun k ↦ sq_nonneg _) fun N ↦ ?_
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((γ - 2 * ρ) / γ) * ‖x (k + 1) - x k‖ ^ 2 ≤
        ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; linarith [ih, hfejer n]
    have hN := htele N
    rw [← Finset.mul_sum] at hN
    exact (le_div_iff₀' hcoef).mpr (by linarith [sq_nonneg ‖x N - z‖])
  have htend : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hsq := hsum.tendsto_atTop_zero
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
  exact ⟨hfejer, hsum, htend⟩

/-- **Sharp Lipschitz continuity and single-valuedness of hypomonotone resolvents (`7.17`,
`[rockafellar1976]`).** For any `ρ`-hypomonotone set-valued operator `A` on a real inner product
space `H` and step size `γ > 0` satisfying `γ * ρ < 1`:
1. every pair `u ∈ A.resolvent γ x`, `v ∈ A.resolvent γ y` satisfies
   `(1 - γ * ρ) * ‖u - v‖² ≤ ⟪u - v, x - y⟫_ℝ`;
2. `A.resolvent γ` is single-valued everywhere and `(1 - γ * ρ)⁻¹`-Lipschitz on its domain;
3. `x ∈ A.resolvent γ x ↔ x ∈ A.zeros`.

This formalization differs from `[rockafellar1976]` by removing global monotonicity via the sharp
`γ ρ < 1` proximal-regularization threshold. -/
@[main_result, cite rockafellar1976 "Proximal point algorithm for monotone operators"
  (relation := adapted)]
theorem hypomonotone_resolvent_lipschitz {A : SetValuedOperator H} {ρ γ : ℝ}
    (hA : A.IsHypomonotone ρ) (hγ : 0 < γ) (hγρ : γ * ρ < 1) :
    (∀ x y u v, u ∈ A.resolvent γ x → v ∈ A.resolvent γ y →
      (1 - γ * ρ) * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) ∧
    (∀ x y u v, u ∈ A.resolvent γ x → v ∈ A.resolvent γ y →
      ‖u - v‖ ≤ (1 - γ * ρ)⁻¹ * ‖x - y‖) ∧
    (∀ x, (A.resolvent γ x).Subsingleton) ∧
    (∀ x, x ∈ A.resolvent γ x ↔ x ∈ A.zeros) := by
  have hpos : 0 < 1 - γ * ρ := sub_pos.mpr hγρ
  have hstrong : ∀ x y u v, u ∈ A.resolvent γ x → v ∈ A.resolvent γ y →
      (1 - γ * ρ) * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ := by
    intro x y u v hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    have hvec : (u + γ • a) - (v + γ • b) = (u - v) + γ • (a - b) := by
      simp only [smul_sub]; abel
    rw [hvec, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (a - b) (u - v)]
    have hm := mul_le_mul_of_nonneg_left (hA ha hb) hγ.le
    linarith
  have hlip : ∀ x y u v, u ∈ A.resolvent γ x → v ∈ A.resolvent γ y →
      ‖u - v‖ ≤ (1 - γ * ρ)⁻¹ * ‖x - y‖ := by
    intro x y u v hu hv
    have h := (hstrong x y u v hu hv).trans (real_inner_le_norm (u - v) (x - y))
    have hmul : (1 - γ * ρ) * ‖u - v‖ ≤ ‖x - y‖ := by
      by_cases h0 : ‖u - v‖ = 0
      · rw [h0, mul_zero]; exact norm_nonneg _
      · have hnp : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    exact (le_inv_mul_iff₀ hpos).mpr hmul
  refine ⟨hstrong, hlip, ?_, ?_⟩
  · intro x u hu v hv
    have h := hlip x x u v hu hv
    simp only [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · intro x
    rw [mem_resolvent_iff hγ.ne', sub_self, smul_zero, zeros]; rfl

/-- **Sharpness witness for the `2 ρ` cohypomonotone nonexpansiveness threshold (`7.17`,
`[bauschke2017]`).** On any nontrivial real inner product space `H` and any `μ > 0`, the negative
linear operator `A := ofFunction (fun x ↦ (-μ) • x)`:
1. is `μ⁻¹`-cohypomonotone and NOT monotone;
2. at `γ = 2 / μ`, has global resolvent `J x = -x`, which is `1`-Lipschitz (nonexpansive) yet
   NOT `α`-averaged for any `α < 1` (and NOT firmly nonexpansive);
3. for every `γ` with `1 / μ < γ < 2 / μ`, its global resolvent `J x = (1 - γ μ)⁻¹ • x` is
   strictly NOT `1`-Lipschitz.

This formalization differs from `[bauschke2017]` by proving sharpness of the `γ ≥ 2 ρ` threshold
on every nontrivial real inner product space `H`. -/
@[main_result, cite bauschke2017 "Sharpness of comonotone resolvent averagedness"
  (relation := adapted)]
theorem cohypomonotone_sharp_nonexpansive_witness [Nontrivial H] {μ : ℝ} (hμ : 0 < μ) :
    let A : SetValuedOperator H := ofFunction (fun x ↦ (-μ) • x)
    A.IsCohypomonotone μ⁻¹ ∧
    ¬ A.IsMonotone ∧
    (A.IsResolvent (2 / μ) (fun x ↦ -x) ∧
      LipschitzWith 1 (fun x : H ↦ -x) ∧
      ∀ α, α < 1 → ¬ IsAveraged α (fun x : H ↦ -x)) ∧
    (∀ γ, 1 / μ < γ → γ < 2 / μ →
      A.IsResolvent γ (fun x ↦ (1 - γ * μ)⁻¹ • x) ∧
      ¬ LipschitzWith 1 (fun x : H ↦ (1 - γ * μ)⁻¹ • x)) := by
  intro A
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have hne_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hco : A.IsCohypomonotone μ⁻¹ := by
    intro x y u v hu hv
    rw [show u = (-μ) • x from hu, show v = (-μ) • y from hv,
      show (-μ) • x - (-μ) • y = (-μ) • (x - y) by rw [smul_sub],
      norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      abs_neg, abs_of_pos hμ]
    field_simp [hμ.ne']
    nlinarith [sq_nonneg ‖x - y‖]
  have hnotmono : ¬ A.IsMonotone := by
    intro hm
    have h := hm (show (-μ) • e ∈ A e from rfl) (show (-μ) • (0 : H) ∈ A 0 from rfl)
    simp only [smul_zero, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    nlinarith [sq_pos_of_pos hne_pos]
  have hres2 : A.IsResolvent (2 / μ) (fun x ↦ -x) := by
    intro z
    refine ⟨(-μ) • (-z), rfl, ?_⟩
    simp only [smul_neg, neg_smul, neg_neg, smul_smul]
    have h2 : (2 / μ) * μ = 2 := by field_simp [hμ.ne']
    rw [h2]; module
  have hlip2 : LipschitzWith 1 (fun x : H ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [dist_eq_norm, show -x - -y = -(x - y) by abel, norm_sub_rev]
  have hnotavg : ∀ α, α < 1 → ¬ IsAveraged α (fun x : H ↦ -x) := by
    rintro α hα1 ⟨hα0, _, R, hR, hrepr⟩
    have heq : R e = (-(1 + (1 - α)) / α) • e := by
      have h : -e = (1 - α) • e + α • R e := hrepr e
      have : α • R e = -(1 + (1 - α)) • e := by
        calc α • R e = -e - (1 - α) • e := by rw [h]; abel
          _ = -(1 + (1 - α)) • e := by module
      have hsm := congrArg (fun v : H ↦ α⁻¹ • v) this
      simpa only [smul_smul, inv_mul_cancel₀ hα0.ne', one_smul, div_eq_inv_mul] using hsm
    have h0 : R 0 = 0 := by
      have h := hrepr 0
      simp only [neg_zero, smul_zero, zero_add] at h
      have hsm := congrArg (fun v : H ↦ α⁻¹ • v) h.symm
      simpa only [smul_smul, inv_mul_cancel₀ hα0.ne', one_smul, smul_zero] using hsm
    have hdist := hR.dist_le_mul e 0
    simp only [NNReal.coe_one, one_mul, dist_zero_right, h0, heq, norm_smul, Real.norm_eq_abs]
      at hdist
    have hratio : |-(1 + (1 - α)) / α| > 1 := by
      have hnum : 0 < 2 - α := by linarith
      rw [show -(1 + (1 - α)) / α = -((2 - α) / α) by ring, abs_neg,
        abs_of_pos (div_pos hnum hα0)]
      exact (one_lt_div hα0).mpr (by linarith)
    nlinarith
  refine ⟨hco, hnotmono, ⟨hres2, hlip2, hnotavg⟩, fun γ hγ1 hγ2 ↦ ?_⟩
  have hlt : 1 < γ * μ := (div_lt_iff₀ hμ).mp hγ1
  have hlt2 : γ * μ < 2 := (lt_div_iff₀ hμ).mp hγ2
  have hne : 1 - γ * μ ≠ 0 := by linarith
  have hres : A.IsResolvent γ (fun x ↦ (1 - γ * μ)⁻¹ • x) := by
    intro z
    refine ⟨(-μ) • ((1 - γ * μ)⁻¹ • z), rfl, ?_⟩
    simp only [smul_smul]
    have hcoeff : (1 - γ * μ)⁻¹ + γ * (-μ * (1 - γ * μ)⁻¹) = 1 := by
      field_simp [hne]; ring
    rw [← add_smul, hcoeff, one_smul]
  have hnotlip : ¬ LipschitzWith 1 (fun x : H ↦ (1 - γ * μ)⁻¹ • x) := by
    intro hL
    have hd := hL.dist_le_mul e 0
    simp only [NNReal.coe_one, one_mul, dist_zero_right, smul_zero, norm_smul,
      Real.norm_eq_abs] at hd
    have hgt : 1 < |(1 - γ * μ)⁻¹| := by
      rw [abs_inv, one_lt_inv₀ (abs_pos.mpr hne)]
      rw [abs_of_neg (by linarith)]; linarith
    nlinarith
  exact ⟨hres, hnotlip⟩

end OptimizationDynamics.SetValuedOperator
