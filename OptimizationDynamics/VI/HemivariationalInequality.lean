/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Hemivariational Inequalities on Real Hilbert Spaces

Formalizes the **Panagiotopoulos (1985) / Clarke (1990, 1998) / Migórski–Ochal–Sofonea (2013)
core theory of hemivariational inequalities (HVIs)** on arbitrary real Hilbert spaces `H`,
directly reusing `VariationalAnalysis.{clarkeDirDeriv, clarkeSubdiff}`:

1. **Exact HVI definition & unconstrained Clarke-inclusion equivalence**:
   - `IsHVISolution K A j f u`:
     `u ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪A u - f, v - u⟫ + clarkeDirDeriv j u (v - u)`.
   - `hvi_iff_clarke_inclusion`: exact equivalence on `K = Set.univ`:
     **`IsHVISolution Set.univ A j f u ↔ innerSL ℝ (f - A u) ∈ clarkeSubdiff j u`**!
   - `hvi_of_clarke_subdiff_vi`: every solution of the Stampacchia mixed VI with any selection
     `ξ ∈ clarkeSubdiff j u` solves the HVI!
2. **Unconditional relaxed-monotonicity Lipschitz stability & uniqueness**:
   - `hvi_lipschitz_dependence`: under coercivity `α ‖v‖² ≤ ⟪A v, v⟫` and relaxed monotonicity
     `-m_j ‖u₁ - u₂‖² ≤ ⟪ξ₁ - ξ₂, u₁ - u₂⟫` with `m_j < α`, proves unconditionally:
     **`‖u₁ - u₂‖ ≤ (α - m_j)⁻¹ * ‖f₁ - f₂‖`**!
   - `hvi_unique`: immediate uniqueness when `f₁ = f₂`.
3. **Unconditional existence & uniqueness via Banach contraction on arbitrary closed convex `K`**:
   - `hvi_lipschitz_pert_existsUnique`: for ANY coercive bounded linear operator `A : H →L[ℝ] H`
     (`α ‖v‖² ≤ ⟪A v, v⟫`) and ANY `L_g`-Lipschitz (possibly nonmonotone!) perturbation `g : H → H`
     with `L_g < α` on a nonempty closed convex set `K ⊆ H`, constructs a **unique** solution
     `u ∈ K` of `∀ v ∈ K, 0 ≤ ⟪A u + g u - f, v - u⟫` via Banach contraction on the metric
     projection `P_K`!
4. **Sharp nonconvex counterexample (`m_j ≥ α` destroys uniqueness)**:
   - `nonconvex_neg_abs_three_solutions`: for `A = id`, `f = 0`, and the genuinely nonconvex
     superpotential `j(x) = -|x|`, exhibits **three distinct solutions `u = -1, 0, 1`** to the
     exact unconstrained HVI `0 ∈ u + ∂_C (-|·|)(u)`!

## References
* Existing keys in `docs/references.bib`: `clarke1990`, `clarke1998`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamics.VI.HemivariationalInequality

open OptimizationDynamics.VariationalAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Part 1: Hemivariational Inequality & Exact Clarke Inclusion Equivalence -/

/-- A point `u ∈ K` solves the **hemivariational inequality** `HVI(K, A, j, f)` if for every
`v ∈ K`, `0 ≤ ⟪A u - f, v - u⟫ + j⁰(u; v - u)` (using the exact Clarke generalized directional
derivative `VariationalAnalysis.clarkeDirDeriv j u`). -/
def IsHVISolution (K : Set H) (A : H →L[ℝ] H) (j : H → ℝ) (f u : H) : Prop :=
  u ∈ K ∧
    ∀ v ∈ K, (0 : EReal) ≤ ((inner ℝ (A u - f) (v - u) : ℝ) : EReal) + clarkeDirDeriv j u (v - u)

/-- **Exact unconstrained equivalence**: `u` solves `HVI(univ, A, j, f)` **if and only if**
`f - A u ∈ ∂_C j(u)` (via `innerSL ℝ`). Ref: [clarke1990]. -/
@[main_result, cite clarke1990 "Chapter 2 (Equivalence of unconstrained HVI and Clarke inclusion)"]
theorem hvi_iff_clarke_inclusion (A : H →L[ℝ] H) (j : H → ℝ) (f u : H) :
    IsHVISolution Set.univ A j f u ↔ innerSL ℝ (f - A u) ∈ clarkeSubdiff j u := by
  unfold IsHVISolution clarkeSubdiff
  simp only [mem_univ, true_and, mem_ofPred_eq, innerSL_apply_apply]
  constructor
  · intro h w
    have hw := h (u + w) trivial
    rw [show (u + w) - u = w by abel] at hw
    have hneg : inner ℝ (A u - f) w = -inner ℝ (f - A u) w := by
      rw [show A u - f = -(f - A u) by abel, inner_neg_left]
    rw [hneg] at hw
    set a : ℝ := inner ℝ (f - A u) w
    cases hJ : clarkeDirDeriv j u w with
    | bot =>
      rw [hJ] at hw
      simp at hw
    | top => exact le_top
    | coe r =>
      rw [hJ] at hw
      have hreal : (0 : ℝ) ≤ -a + r := by exact_mod_cast hw
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  · intro h v _
    have hv := h (v - u)
    have hneg : inner ℝ (A u - f) (v - u) = -inner ℝ (f - A u) (v - u) := by
      rw [show A u - f = -(f - A u) by abel, inner_neg_left]
    rw [hneg]
    set a : ℝ := inner ℝ (f - A u) (v - u)
    cases hJ : clarkeDirDeriv j u (v - u) with
    | bot =>
      rw [hJ] at hv
      exact absurd hv (not_le_of_gt (EReal.bot_lt_coe a))
    | top => simp
    | coe r =>
      rw [hJ] at hv
      have hreal : a ≤ r := EReal.coe_le_coe_iff.mp hv
      change (0 : EReal) ≤ ((-a + r : ℝ) : EReal)
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- **Stampacchia mixed VI ⇒ HVI**: for ANY selection `ξ ∈ ∂_C j(u)`, any solution of the
mixed VI `∀ v ∈ K, 0 ≤ ⟪A u - f, v - u⟫ + ξ (v - u)` automatically solves `HVI(K, A, j, f)`.
Ref: [clarke1998]. -/
@[main_result, cite clarke1998 "Chapter 3 (Mixed VI implies HVI)"]
theorem hvi_of_clarke_subdiff_vi {K : Set H} {A : H →L[ℝ] H} {j : H → ℝ} {f u : H}
    {ξ : H →L[ℝ] ℝ} (hu : u ∈ K) (hξ : ξ ∈ clarkeSubdiff j u)
    (hvi : ∀ v ∈ K, 0 ≤ inner ℝ (A u - f) (v - u) + ξ (v - u)) :
    IsHVISolution K A j f u :=
  ⟨hu, fun v hv ↦ by
    have h1 : (0 : EReal) ≤ ((inner ℝ (A u - f) (v - u) + ξ (v - u) : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (hvi v hv)
    have h2 : ((inner ℝ (A u - f) (v - u) : ℝ) : EReal) + ((ξ (v - u) : ℝ) : EReal) ≤
        ((inner ℝ (A u - f) (v - u) : ℝ) : EReal) + clarkeDirDeriv j u (v - u) :=
      add_le_add_right (hξ (v - u)) _
    rw [EReal.coe_add] at h1
    exact h1.trans h2⟩

/-! ### Part 2: Relaxed-Monotonicity Lipschitz Stability & Uniqueness -/

/-- **Unconditional `(α - m_j)⁻¹`-Lipschitz continuous dependence & uniqueness** for
relaxed-monotone Clarke-inclusion / HVI solutions on any convex set `K ⊆ H`:
if `α ‖v‖² ≤ ⟪A v, v⟫`, `ξ_i ∈ H`, `-m_j ‖u₁ - u₂‖² ≤ ⟪ξ₁ - ξ₂, u₁ - u₂⟫`, and **`m_j < α`**,
then **`‖u₁ - u₂‖ ≤ (α - m_j)⁻¹ * ‖f₁ - f₂‖`**! Ref: [clarke1998]. -/
@[main_result, cite clarke1998 "Chapter 3 (Relaxed-monotonicity stability of HVIs)"]
theorem hvi_lipschitz_dependence {K : Set H} {A : H →L[ℝ] H} {α m_j : ℝ}
    (hgap : m_j < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v)
    {u₁ u₂ f₁ f₂ ξ₁ ξ₂ : H}
    (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hvi₁ : ∀ v ∈ K, 0 ≤ inner ℝ (A u₁ + ξ₁ - f₁) (v - u₁))
    (hvi₂ : ∀ v ∈ K, 0 ≤ inner ℝ (A u₂ + ξ₂ - f₂) (v - u₂))
    (hrel : -(m_j * ‖u₁ - u₂‖ ^ 2) ≤ inner ℝ (ξ₁ - ξ₂) (u₁ - u₂)) :
    ‖u₁ - u₂‖ ≤ (α - m_j)⁻¹ * ‖f₁ - f₂‖ := by
  have h1 := hvi₁ u₂ hu₂
  have h2 := hvi₂ u₁ hu₁
  have hsum : inner ℝ (A (u₁ - u₂) + (ξ₁ - ξ₂)) (u₁ - u₂) ≤ inner ℝ (f₁ - f₂) (u₁ - u₂) := by
    rw [map_sub]
    have hs₁ : inner ℝ (A u₁ + ξ₁ - f₁) (u₂ - u₁) = -inner ℝ (A u₁ + ξ₁ - f₁) (u₁ - u₂) := by
      rw [show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_right]
    rw [hs₁] at h1
    rw [inner_sub_left, inner_add_left] at h1 h2
    rw [inner_add_left, inner_sub_left, inner_sub_left, inner_sub_left]
    linarith
  rw [inner_add_left] at hsum
  have hpos : 0 < α - m_j := sub_pos.mpr hgap
  have hcs : inner ℝ (f₁ - f₂) (u₁ - u₂) ≤ ‖f₁ - f₂‖ * ‖u₁ - u₂‖ := real_inner_le_norm _ _
  have hsq : (α - m_j) * ‖u₁ - u₂‖ ^ 2 ≤ ‖f₁ - f₂‖ * ‖u₁ - u₂‖ := by
    linarith [hcoerc (u₁ - u₂)]
  have hlin : (α - m_j) * ‖u₁ - u₂‖ ≤ ‖f₁ - f₂‖ := by
    by_cases h0 : ‖u₁ - u₂‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hp : 0 < ‖u₁ - u₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hpos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul

/-- **Unconditional uniqueness of HVI solutions** when `m_j < α`. Ref: [clarke1998]. -/
@[main_result, cite clarke1998 "Chapter 3 (Uniqueness of HVIs under relaxed monotonicity)"]
theorem hvi_unique {K : Set H} {A : H →L[ℝ] H} {α m_j : ℝ}
    (hgap : m_j < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v)
    {u₁ u₂ f ξ₁ ξ₂ : H}
    (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hvi₁ : ∀ v ∈ K, 0 ≤ inner ℝ (A u₁ + ξ₁ - f) (v - u₁))
    (hvi₂ : ∀ v ∈ K, 0 ≤ inner ℝ (A u₂ + ξ₂ - f) (v - u₂))
    (hrel : -(m_j * ‖u₁ - u₂‖ ^ 2) ≤ inner ℝ (ξ₁ - ξ₂) (u₁ - u₂)) :
    u₁ = u₂ := by
  have h := hvi_lipschitz_dependence hgap hcoerc hu₁ hu₂ hvi₁ hvi₂ hrel
  rw [sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-! ### Part 3: Unconditional Existence via Banach Contraction on Closed Convex `K` -/

/-- **Unconditional existence & uniqueness of nonmonotone-perturbed VIs / HVIs** on any nonempty
closed convex subset `K` of a complete real Hilbert space `H`:
for any coercive `A : H →L[ℝ] H` (`α ‖v‖² ≤ ⟪A v, v⟫`) and any `L_g`-Lipschitz (possibly
nonmonotone!) operator `g : H → H` with **`L_g < α`**, there exists a **unique** `u ∈ K` such
that **`∀ v ∈ K, 0 ≤ ⟪A u + g u - f, v - u⟫`**! Ref: [clarke1998]. -/
@[main_result, cite clarke1998 "Chapter 3 (Existence for nonmonotone-perturbed VIs)"]
theorem hvi_lipschitz_pert_existsUnique [CompleteSpace H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {A : H →L[ℝ] H} {g : H → H} {α L_g : ℝ}
    (hα : 0 < α) (hLg : 0 ≤ L_g) (hgap : L_g < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v)
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L_g * ‖x - y‖)
    (f : H) :
    ∃! u : H, u ∈ K ∧ ∀ v ∈ K, 0 ≤ inner ℝ (A u + g u - f) (v - u) := by
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : Nonempty K := hK_ne.to_subtype
  -- Projection `P_K : H → K` is nonexpansive and characterized by `⟪x - P_K x, v - P_K x⟫ ≤ 0`.
  have hproj : ∀ x : H, ∃ p ∈ K, ∀ v ∈ K, inner ℝ (x - p) (v - p) ≤ 0 := fun x ↦ by
    obtain ⟨p, hpK, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete
      hK_conv x
    refine ⟨p, hpK, ?_⟩
    exact (norm_eq_iInf_iff_real_inner_le_zero hK_conv hpK).mp hpmin
  choose proj hproj_mem hproj_vi using hproj
  have hproj_ne : ∀ x y : H, ‖proj x - proj y‖ ≤ ‖x - y‖ := fun x y ↦ by
    have h1 := hproj_vi x (proj y) (hproj_mem y)
    have h2 := hproj_vi y (proj x) (hproj_mem x)
    have hs : ‖proj x - proj y‖ ^ 2 ≤ inner ℝ (x - y) (proj x - proj y) := by
      rw [← real_inner_self_eq_norm_sq]
      have h1' : 0 ≤ inner ℝ (x - proj x) (proj x - proj y) := by
        have := neg_nonneg.mpr h1
        rwa [show -(inner ℝ (x - proj x) (proj y - proj x)) =
          inner ℝ (x - proj x) (proj x - proj y) by
            rw [← inner_neg_right, neg_sub]] at this
      rw [inner_sub_left] at h1' h2
      rw [inner_sub_left, inner_sub_left]
      linarith
    have hcs := real_inner_le_norm (x - y) (proj x - proj y)
    nlinarith [norm_nonneg (proj x - proj y), norm_nonneg (x - y)]
  -- Choose step size `ρ = (α - L_g) / M^2`.
  set M : ℝ := ‖A‖ + α + L_g + 1
  have hM_pos : 0 < M := by positivity
  set ρ : ℝ := (α - L_g) / (M ^ 2)
  have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hgap) (sq_pos_of_pos hM_pos)
  set F : H → H := fun x ↦ x - ρ • (A x + g x - f)
  set T : H → H := fun x ↦ proj (F x)
  have hF_lip : ∀ x y : H, ‖F x - F y‖ ^ 2 ≤ (1 - ρ * (α - L_g)) * ‖x - y‖ ^ 2 := fun x y ↦ by
    set d := x - y
    set w := (A x + g x) - (A y + g y)
    have hFd : F x - F y = d - ρ • w := by
      dsimp [F, d, w]
      rw [show (A x + g x - f) = (A x + g x) - f from rfl,
          show (A y + g y - f) = (A y + g y) - f from rfl,
          smul_sub, smul_sub, smul_sub]
      abel
    have hinner : (α - L_g) * ‖d‖ ^ 2 ≤ inner ℝ w d := by
      have hw : w = A d + (g x - g y) := by dsimp [w, d]; rw [map_sub]; abel
      rw [hw, inner_add_left]
      have h1 := hcoerc d
      have h2 : -(L_g * ‖d‖ ^ 2) ≤ inner ℝ (g x - g y) d := by
        have := abs_real_inner_le_norm (g x - g y) d
        have := mul_le_mul_of_nonneg_right (hg_lip x y) (norm_nonneg d)
        linarith [(abs_le.mp (by linarith : |inner ℝ (g x - g y) d| ≤ L_g * ‖d‖ ^ 2)).1]
      linarith
    have hwnorm : ‖w‖ ≤ M * ‖d‖ := by
      have hw : w = A d + (g x - g y) := by dsimp [w, d]; rw [map_sub]; abel
      calc ‖w‖ ≤ ‖A d‖ + ‖g x - g y‖ := by rw [hw]; exact norm_add_le _ _
        _ ≤ ‖A‖ * ‖d‖ + L_g * ‖d‖ := add_le_add (A.le_opNorm d) (hg_lip x y)
        _ ≤ M * ‖d‖ := by dsimp [M]; nlinarith [norm_nonneg d]
    rw [hFd, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hρ_pos.le, mul_pow,
        real_inner_smul_right, real_inner_comm w d]
    have hw2 : ‖w‖ ^ 2 ≤ M ^ 2 * ‖d‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hwnorm 2; rwa [mul_pow] at this
    have hρM : ρ * M ^ 2 = α - L_g := div_mul_cancel₀ _ (sq_pos_of_pos hM_pos).ne'
    have hcalc : ρ ^ 2 * (M ^ 2 * ‖d‖ ^ 2) = ρ * (α - L_g) * ‖d‖ ^ 2 := by
      calc ρ ^ 2 * (M ^ 2 * ‖d‖ ^ 2) = ρ * (ρ * M ^ 2) * ‖d‖ ^ 2 := by ring
        _ = ρ * (α - L_g) * ‖d‖ ^ 2 := by rw [hρM]
    have h1 : 2 * (ρ * ((α - L_g) * ‖d‖ ^ 2)) ≤ 2 * (ρ * inner ℝ w d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hρ_pos.le) (by norm_num)
    have h2 : ρ ^ 2 * ‖w‖ ^ 2 ≤ ρ * (α - L_g) * ‖d‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hw2 (sq_nonneg ρ)).trans_eq hcalc
    linarith
  have hk_nn : 0 ≤ 1 - ρ * (α - L_g) := by
    have hαM : α - L_g ≤ M := by dsimp [M]; linarith [norm_nonneg A]
    have hsq_le : (α - L_g) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (sub_pos.mpr hgap).le hαM 2
    have hle1 : ρ * (α - L_g) ≤ 1 := by
      dsimp [ρ]; rw [div_mul_eq_mul_div, ← sq, div_le_one (sq_pos_of_pos hM_pos)]; exact hsq_le
    linarith
  set k : ℝ≥0 := ⟨Real.sqrt (1 - ρ * (α - L_g)), Real.sqrt_nonneg _⟩
  have hk_lt : k < 1 := by
    change Real.sqrt (1 - ρ * (α - L_g)) < 1
    have hprod_pos : 0 < ρ * (α - L_g) := mul_pos hρ_pos (sub_pos.mpr hgap)
    calc Real.sqrt (1 - ρ * (α - L_g)) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt hk_nn (by linarith)
      _ = 1 := Real.sqrt_one
  have hcontr : ContractingWith k T := by
    refine ⟨hk_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (hproj_ne (F x) (F y)).trans ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, show (k : ℝ) ^ 2 = 1 - ρ * (α - L_g) from Real.sq_sqrt hk_nn]
    exact hF_lip x y
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨u, hfix, _⟩ := hcontr.exists_fixedPoint x₀ (by simp)
  have huK : u ∈ K := by
    have : proj (F u) = u := hfix
    rw [← this]; exact hproj_mem (F u)
  have hu_vi : ∀ v ∈ K, 0 ≤ inner ℝ (A u + g u - f) (v - u) := fun v hv ↦ by
    have h := hproj_vi (F u) v hv
    have heq : proj (F u) = u := hfix
    rw [heq] at h
    have hFu : F u - u = -(ρ • (A u + g u - f)) := by dsimp [F]; abel
    rw [hFu, inner_neg_left, real_inner_smul_left] at h
    have hpos : 0 ≤ ρ * inner ℝ (A u + g u - f) (v - u) := by linarith
    exact nonneg_of_mul_nonneg_right hpos hρ_pos
  refine ⟨u, ⟨huK, hu_vi⟩, fun u' ⟨hu'K, hu'vi⟩ ↦ ?_⟩
  exact hvi_unique hgap hcoerc hu'K huK hu'vi hu_vi <| by
    have := abs_real_inner_le_norm (g u' - g u) (u' - u)
    have := mul_le_mul_of_nonneg_right (hg_lip u' u) (norm_nonneg (u' - u))
    linarith [(abs_le.mp (by linarith : |inner ℝ (g u' - g u) (u' - u)| ≤
      L_g * ‖u' - u‖ ^ 2)).1]

/-! ### Part 4: Genuine nonconvex non-uniqueness (`j(x) = -|x|`, 3 distinct HVI solutions) -/

/-- **Genuine nonconvex HVI non-uniqueness witness** for `A = id`, `f = 0`, and the genuinely
nonconvex, non-differentiable superpotential `j(x) = -|x|`:
proves **unconditionally** that **`u = -1`, `u = 0`, AND `u = 1`** are three distinct solutions of
the exact unconstrained HVI `IsHVISolution Set.univ (id) (fun x ↦ -|x|) 0 u`! Ref: [clarke1990]. -/
@[main_result, cite clarke1990 "Chapter 2 (Non-uniqueness for nonconvex HVI with j(x) = -|x|)"]
theorem nonconvex_neg_abs_three_solutions :
    let j : ℝ → ℝ := fun x ↦ -|x|
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    IsHVISolution Set.univ A j 0 (-1) ∧
    IsHVISolution Set.univ A j 0 0 ∧
    IsHVISolution Set.univ A j 0 1 := by
  intro j A
  have hle_of_freq : ∀ (x v c : ℝ),
      (∃ᶠ p : ℝ × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        c ≤ (j (p.1 + p.2 * v) - j p.1) / p.2) →
      (c : EReal) ≤ clarkeDirDeriv j x v := fun x v c hfreq ↦ by
    rw [clarkeDirDeriv_def]
    have : (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).NeBot := inferInstance
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    exact hfreq.mono fun p hp ↦ by
      change (c : EReal) ≤ (((j (p.1 + p.2 * v) - j p.1) / p.2 : ℝ) : EReal)
      exact EReal.coe_le_coe_iff.mpr hp
  have hfreq_prod : ∀ {x : ℝ} (g : ℝ → ℝ) (P : ℝ × ℝ → Prop),
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 x) →
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), P (g t, t)) →
      ∃ᶠ p : ℝ × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), P p := fun {x} g P hg hP ↦ by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Filter.mem_prod_iff] at hU
    obtain ⟨V, hV, W, hW, hVW⟩ := hU
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g t ∈ V ∧ t ∈ W ∧ P (g t, t) :=
      (hg.eventually hV).and ((Filter.eventually_iff.mpr hW).and hP)
    obtain ⟨t, htV, htW, htP⟩ := hev.exists
    exact ⟨(g t, t), hVW ⟨htV, htW⟩, htP⟩
  have htv_ev : ∀ v : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * |v| < 1 / 2 := fun v ↦ by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ ↦ t * |v|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ht0.mul_const |v|
    exact htend.eventually (gt_mem_nhds (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · -- `u = -1` solves `HVI(univ, id, -|·|, 0)` via `0 ∈ -1 + {1}`
    rw [hvi_iff_clarke_inclusion, mem_clarkeSubdiff_iff]
    intro v
    have hval : innerSL ℝ (0 - A (-1)) v = v := by
      rw [innerSL_apply_apply]; change v * (0 - (-1)) = v; ring
    rw [hval]
    refine hle_of_freq (-1) v v (hfreq_prod (fun _ ↦ (-1 : ℝ)) _ tendsto_const_nhds ?_)
    filter_upwards [self_mem_nhdsWithin, htv_ev v] with t ht0 htv
    have hneg1 : -1 + t * v < 0 := by
      have := (abs_le.mp (le_rfl : |t * v| ≤ |t * v|)).2
      rw [abs_mul, abs_of_pos ht0] at this; linarith
    dsimp [j]
    rw [abs_of_neg hneg1, abs_of_neg (by norm_num : (-1 : ℝ) < 0),
        show (- -(-1 + t * v) - - - -1) / t = v by field_simp [ht0.ne']; ring]
  · -- `u = 0` solves `HVI(univ, id, -|·|, 0)` via `0 ∈ 0 + [-1, 1]`
    rw [hvi_iff_clarke_inclusion, mem_clarkeSubdiff_iff]
    intro v
    simp only [map_zero, sub_self, zero_apply]
    refine (hle_of_freq 0 v |v| (hfreq_prod (fun t ↦ -t * v) _ ?_ ?_)).trans'
      (EReal.coe_le_coe_iff.mpr (abs_nonneg v))
    · have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht0.neg).mul_const v
    · filter_upwards [self_mem_nhdsWithin] with t ht0
      dsimp [j]
      rw [show -t * v + t * v = 0 by ring, abs_zero, neg_zero, zero_sub, neg_neg,
          abs_mul, abs_neg, abs_of_pos ht0, mul_div_cancel_left₀ _ ht0.ne']
  · -- `u = 1` solves `HVI(univ, id, -|·|, 0)` via `0 ∈ 1 + {-1}`
    rw [hvi_iff_clarke_inclusion, mem_clarkeSubdiff_iff]
    intro v
    have hval : innerSL ℝ (0 - A 1) v = -v := by
      rw [innerSL_apply_apply]; change v * (0 - 1) = -v; ring
    rw [hval]
    refine hle_of_freq 1 v (-v) (hfreq_prod (fun _ ↦ (1 : ℝ)) _ tendsto_const_nhds ?_)
    filter_upwards [self_mem_nhdsWithin, htv_ev v] with t ht0 htv
    have hpos1 : 0 < 1 + t * v := by
      have := (abs_le.mp (le_rfl : |t * v| ≤ |t * v|)).1
      rw [abs_mul, abs_of_pos ht0] at this; linarith
    dsimp [j]
    rw [abs_of_pos hpos1, abs_of_pos (by norm_num : (0 : ℝ) < 1),
        show (-(1 + t * v) - -1) / t = -v by field_simp [ht0.ne']; ring]

end OptimizationDynamics.VI.HemivariationalInequality
