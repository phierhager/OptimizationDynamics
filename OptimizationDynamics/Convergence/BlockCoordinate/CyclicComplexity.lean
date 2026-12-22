/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.BlockGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.BlockSmoothGradient

/-!
# Iteration complexity and linear rates for cyclic block-coordinate gradient descent (`5.10`)

Establishes nonasymptotic iteration-complexity bounds for deterministic cyclic block-coordinate
gradient descent on `PiLp 2 E` over arbitrary finite products of arbitrary real Hilbert spaces
`E i` (no finite dimension or ambient completeness needed):

- **Full-sweep descent (`[beck2013]`)**: derives the global gradient Lipschitz constant
  `L_g = M * L_max` from blockwise smoothness and convexity via Baillon–Haddad, and proves the
  exact sweep descent inequality `f (sweep x) ≤ f x - κ⁻¹ * ‖g x‖²` with
  `κ = 4 * L_max + 4 * M * (M * L_max)² / L_min` (`cyclicBlockGradientSweep_descent`).
- **Convex `O(κ R² / (k + 1))` rate (`[beck2013]`)**: proves
  `f (x_k) - f z ≤ max (f x₀ - f z) (4 * κ * R²) / (k + 1)` on bounded initial sublevels
  (`cyclicBlockGradient_convex_objective_le`).
- **PL and strong-convexity linear rates (`[beck2013]`)**: proves geometric linear convergence
  `f (x_k) - f z ≤ (1 - 2 μ / κ)^k * (f x₀ - f z)` under `μ`-PL
  (`cyclicBlockGradient_pl_linear_rate`) and `μ`-strong convexity
  (`cyclicBlockGradient_strong_convex_linear_rate`).
-/

@[expose] public section

open Set
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Intermediate prefix state after applying the first `r` block-gradient updates of a cyclic
sweep over `Fin (m + 1)`. -/
noncomputable def cyclicBlockGradientPrefix (L : Fin (m + 1) → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (x : PiLp 2 E) (r : ℕ) : PiLp 2 E :=
  Nat.rec x (fun r prev ↦
    if hr : r < m + 1 then blockGradientStep L g ⟨r, hr⟩ prev else prev) r

/-- One full deterministic cyclic sweep updating blocks `0, 1, ..., m` sequentially. -/
noncomputable def cyclicBlockGradientSweep (L : Fin (m + 1) → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (x : PiLp 2 E) : PiLp 2 E :=
  cyclicBlockGradientPrefix L g x (m + 1)

/-- Full-sweep trajectory `k ↦ sweep^[k] x₀`. -/
noncomputable def cyclicBlockGradientPath (L : Fin (m + 1) → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (x₀ : PiLp 2 E) (k : ℕ) : PiLp 2 E :=
  (cyclicBlockGradientSweep L g)^[k] x₀

private lemma cyclicBlockGradientPrefix_succ {L : Fin (m + 1) → ℝ}
    {g : PiLp 2 E → PiLp 2 E} {x : PiLp 2 E} {j : Fin (m + 1)} :
    cyclicBlockGradientPrefix L g x (j.val + 1) =
      blockGradientStep L g j (cyclicBlockGradientPrefix L g x j.val) := by
  simp [cyclicBlockGradientPrefix, j.isLt]

/-- One-block gradient descent inequality derived from `blockGradient_slice_objective_le`. -/
private theorem blockGradientStep_decrease {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : Fin (m + 1) → ℝ} (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (i : Fin (m + 1)) (x : PiLp 2 E) :
    f (blockGradientStep L g i x) ≤ f x - (2 * L i)⁻¹ * ‖g x i‖ ^ 2 := by
  have heq : blockGradientStep L g i x = x + PiLp.single 2 i (-(L i)⁻¹ • g x i) := by
    simp [blockGradientStep, sub_eq_add_neg, neg_smul, PiLp.single_neg]
  rw [heq]
  have h := blockGradient_slice_objective_le hF (fun j ↦ (hL j).le) hLip i x (-(L i)⁻¹ • g x i)
  have hin : ⟪g x i, -(L i)⁻¹ • g x i⟫_ℝ = -(L i)⁻¹ * ‖g x i‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hns : L i * ‖-(L i)⁻¹ • g x i‖ ^ 2 / 2 = (2 * L i)⁻¹ * ‖g x i‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 (hL i)), mul_pow]
    have hLi : L i ≠ 0 := (hL i).ne'
    field_simp
  rw [hin, hns] at h
  have hhalf : -(L i)⁻¹ * ‖g x i‖ ^ 2 + (2 * L i)⁻¹ * ‖g x i‖ ^ 2 = -(2 * L i)⁻¹ * ‖g x i‖ ^ 2 := by
    have hLi : L i ≠ 0 := (hL i).ne'; field_simp; ring
  linarith

/-- Baillon–Haddad gradient Lipschitz bound derived from convexity and a global quadratic upper
model on any real inner product space. -/
private theorem grad_lipschitz_of_smooth_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g : H → H} {Lg : ℝ} (hLg : 0 < Lg)
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsmooth : ∀ x d, f (x + d) ≤ f x + ⟪g x, d⟫_ℝ + Lg * ‖d‖ ^ 2 / 2)
    (x y : H) : ‖g y - g x‖ ≤ Lg * ‖y - x‖ := by
  have hco : ∀ a b : H, ‖g b - g a‖ ^ 2 / (2 * Lg) ≤ f b - f a - ⟪g a, b - a⟫_ℝ := by
    intro a b
    let d : H := -Lg⁻¹ • (g b - g a)
    have h1 := hsmooth b d
    have hconv : f a + ⟪g a, (b + d) - a⟫_ℝ ≤ f (b + d) := by
      have hsub := hf.fderiv_apply_sub_le (mem_univ a) (mem_univ (b + d)) (hF a)
      change ⟪g a, b + d - a⟫_ℝ ≤ f (b + d) - f a at hsub
      linarith
    have hinner1 : ⟪g b, d⟫_ℝ = -Lg⁻¹ * ⟪g b, g b - g a⟫_ℝ := by
      dsimp [d]; rw [inner_smul_right]
    have hinner2 : ⟪g a, (b + d) - a⟫_ℝ = ⟪g a, b - a⟫_ℝ - Lg⁻¹ * ⟪g a, g b - g a⟫_ℝ := by
      have : b + d - a = (b - a) + d := by abel
      rw [this, inner_add_right]; dsimp [d]; rw [inner_smul_right]; ring
    have hdiff_in : ⟪g b, g b - g a⟫_ℝ - ⟪g a, g b - g a⟫_ℝ = ‖g b - g a‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hnorm_d : Lg * ‖d‖ ^ 2 / 2 = ‖g b - g a‖ ^ 2 / (2 * Lg) := by
      dsimp [d]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hLg), mul_pow]
      have hne : Lg ≠ 0 := hLg.ne'
      field_simp
    have hstep : f a + ⟪g a, b - a⟫_ℝ - Lg⁻¹ * ⟪g a, g b - g a⟫_ℝ ≤
        f b - Lg⁻¹ * ⟪g b, g b - g a⟫_ℝ + ‖g b - g a‖ ^ 2 / (2 * Lg) := by
      linarith [h1, hconv, hinner1, hinner2, hnorm_d]
    have hcomb : Lg⁻¹ * ‖g b - g a‖ ^ 2 - ‖g b - g a‖ ^ 2 / (2 * Lg) =
        ‖g b - g a‖ ^ 2 / (2 * Lg) := by
      have hne : Lg ≠ 0 := hLg.ne'
      field_simp; ring
    have hlin : Lg⁻¹ * ⟪g b, g b - g a⟫_ℝ - Lg⁻¹ * ⟪g a, g b - g a⟫_ℝ =
        Lg⁻¹ * ‖g b - g a‖ ^ 2 := by
      rw [← mul_sub, hdiff_in]
    linarith
  have h1 := hco x y
  have h2 := hco y x
  have hsum : ‖g y - g x‖ ^ 2 / Lg ≤ ⟪g y - g x, y - x⟫_ℝ := by
    have hsym : ‖g x - g y‖ = ‖g y - g x‖ := norm_sub_rev _ _
    rw [hsym] at h2
    have hin : -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ = ⟪g y - g x, y - x⟫_ℝ := by
      rw [show x - y = -(y - x) by abel, inner_neg_right, inner_sub_left]; ring
    have hhalf : ‖g y - g x‖ ^ 2 / (2 * Lg) + ‖g y - g x‖ ^ 2 / (2 * Lg) =
        ‖g y - g x‖ ^ 2 / Lg := by field_simp; ring
    linarith
  have hcs : ⟪g y - g x, y - x⟫_ℝ ≤ ‖g y - g x‖ * ‖y - x‖ := real_inner_le_norm _ _
  have hsq : ‖g y - g x‖ ^ 2 ≤ Lg * ‖g y - g x‖ * ‖y - x‖ := by
    have := mul_le_mul_of_nonneg_left (hsum.trans hcs) hLg.le
    have hcancel : Lg * (‖g y - g x‖ ^ 2 / Lg) = ‖g y - g x‖ ^ 2 := mul_div_cancel₀ _ hLg.ne'
    linarith
  by_cases h0 : ‖g y - g x‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖g y - g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- **Full-sweep descent inequality for cyclic block-coordinate gradient descent (`5.10`,
`[beck2013]`).** On any finite product `PiLp 2 E` of arbitrary real Hilbert spaces, with block
constants `0 < L_min ≤ L i ≤ L_max` and global Lipschitz constant `L_g = (m + 1) * L_max`,
one full cyclic sweep satisfies `f (sweep x) ≤ f x - κ⁻¹ * ‖g x‖²` for
`κ = 4 * L_max + 4 * (m + 1) * L_g² / L_min`. -/
@[original, nolint taxonomy]
theorem cyclicBlockGradientSweep_descent {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : Fin (m + 1) → ℝ} {L_min L_max : ℝ} (hLmin : 0 < L_min)
    (hL_lb : ∀ i, L_min ≤ L i) (hL_ub : ∀ i, L i ≤ L_max)
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (x : PiLp 2 E) :
    let M : ℝ := ((m + 1 : ℕ) : ℝ)
    let Lg : ℝ := M * L_max
    let κ : ℝ := 4 * L_max + 4 * M * Lg ^ 2 / L_min
    f (cyclicBlockGradientSweep L g x) ≤ f x - κ⁻¹ * ‖g x‖ ^ 2 := by
  intro M Lg κ
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : ∀ i, 0 < L i := fun i ↦ hLmin.trans_le (hL_lb i)
  have hLmax : 0 < L_max := (hL 0).trans_le (hL_ub 0)
  have hLg_pos : 0 < Lg := mul_pos hM hLmax
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hglob : ∀ a b : PiLp 2 E, ‖g b - g a‖ ≤ Lg * ‖b - a‖ :=
    grad_lipschitz_of_smooth_convex hLg_pos hf hF (fun a d ↦ by
      have := blockGradient_global_objective_le_of_convex hF (fun i ↦ (hL i).le) hLip hf hL_ub a d
      simpa only [Fintype.card_fin] using this)
  let p := cyclicBlockGradientPrefix L g x
  have hstep : ∀ j : Fin (m + 1),
      f (p (j.val + 1)) ≤ f (p j.val) - (2 * L j)⁻¹ * ‖g (p j.val) j‖ ^ 2 := fun j ↦ by
    dsimp [p]
    rw [cyclicBlockGradientPrefix_succ]
    exact blockGradientStep_decrease hF hL hLip j (p j.val)
  have htel : ∑ j : Fin (m + 1), (2 * L j)⁻¹ * ‖g (p j.val) j‖ ^ 2 ≤ f x - f (p (m + 1)) := by
    have hsum : ∑ j ∈ Finset.range (m + 1), (f (p j) - f (p (j + 1))) = f (p 0) - f (p (m + 1)) :=
      Finset.sum_range_sub' (fun r ↦ f (p r)) (m + 1)
    have hfin : ∑ j : Fin (m + 1), (f (p j.val) - f (p (j.val + 1))) = f x - f (p (m + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range] at hsum; exact hsum
    rw [← hfin]
    exact Finset.sum_le_sum fun j _ ↦ by linarith [hstep j]
  have hsum_g : ∑ j : Fin (m + 1), ‖g (p j.val) j‖ ^ 2 ≤ 2 * L_max * (f x - f (p (m + 1))) := by
    have h1 : (2 * L_max)⁻¹ * ∑ j : Fin (m + 1), ‖g (p j.val) j‖ ^ 2 ≤ f x - f (p (m + 1)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans htel
      exact inv_anti₀ (mul_pos zero_lt_two (hL j)) (mul_le_mul_of_nonneg_left (hL_ub j) zero_le_two)
    have := mul_le_mul_of_nonneg_left h1 (mul_pos zero_lt_two hLmax).le
    rwa [← mul_assoc, mul_inv_cancel₀ (mul_pos zero_lt_two hLmax).ne', one_mul] at this
  have hdist_sq : ∀ j : Fin (m + 1), ‖p j.val - x‖ ^ 2 ≤ 2 / L_min * (f x - f (p (m + 1))) := by
    intro j
    have hcoord : ∀ r ≤ m + 1, ‖p r - x‖ ^ 2 =
        ∑ l : Fin (m + 1), if l.val < r then (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 else 0 := by
      intro r hr
      induction r with
      | zero => simp [p, cyclicBlockGradientPrefix]
      | succ r ih =>
        have hrlt : r < m + 1 := Nat.lt_of_succ_le hr
        have hprev := ih hrlt.le
        let l₀ : Fin (m + 1) := ⟨r, hrlt⟩
        have hdiff : p (r + 1) - x = (p r - x) - PiLp.single 2 l₀ ((L l₀)⁻¹ • g (p r) l₀) := by
          dsimp [p]; rw [cyclicBlockGradientPrefix_succ (j := l₀)]; simp [blockGradientStep]; abel
        rw [PiLp.norm_sq_eq_of_L2] at hprev ⊢
        have hpr_same : ∀ i : Fin (m + 1), i ≠ l₀ → (p (r + 1) - x) i = (p r - x) i := fun i hi ↦ by
          rw [hdiff]; simp [PiLp.sub_apply, PiLp.single_eq_of_ne 2 hi]
        have hpr_l0 : (p r - x) l₀ = 0 := by
          have hstay : ∀ s ≤ r, p s l₀ = x l₀ := fun s hs ↦ by
            induction s with
            | zero => rfl
            | succ s ihs =>
              have hslt : s < m + 1 := Nat.lt_of_succ_le (hs.trans hrlt.le)
              have hne : l₀ ≠ ⟨s, hslt⟩ := fun heq ↦ by
                have hv : r = s := congrArg Fin.val heq
                omega
              have hstep_s : p (s + 1) l₀ = p s l₀ := by
                dsimp [p]; rw [cyclicBlockGradientPrefix_succ (j := ⟨s, hslt⟩)]
                simp [blockGradientStep, PiLp.sub_apply, PiLp.single_eq_of_ne 2 hne]
              exact hstep_s.trans (ihs (Nat.le_of_succ_le hs))
          simp [hstay r le_rfl]
        have hpr_new : ‖(p (r + 1) - x) l₀‖ ^ 2 = (L l₀)⁻¹ ^ 2 * ‖g (p l₀.val) l₀‖ ^ 2 := by
          rw [hdiff]; simp [PiLp.sub_apply, hpr_l0, norm_smul, Real.norm_eq_abs, mul_pow, l₀]
        calc ∑ i : Fin (m + 1), ‖(p (r + 1) - x) i‖ ^ 2
            = ∑ i : Fin (m + 1), (if i = l₀ then (L l₀)⁻¹ ^ 2 * ‖g (p l₀.val) l₀‖ ^ 2
                else ‖(p r - x) i‖ ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ by
                by_cases hi : i = l₀
                · subst hi; rw [ite_eq_left rfl]; simpa only [PiLp.sub_apply] using hpr_new
                · simp [hi, hpr_same i hi]
          _ = (L l₀)⁻¹ ^ 2 * ‖g (p l₀.val) l₀‖ ^ 2 +
                ∑ i : Fin (m + 1), (if i = l₀ then 0 else ‖(p r - x) i‖ ^ 2) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀),
                ← Finset.add_sum_erase Finset.univ (fun i ↦ if i = l₀ then 0 else
                  ‖(p r - x) i‖ ^ 2) (Finset.mem_univ l₀)]
              simp only [ite_true, zero_add]
              congr 1
              exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
          _ = (L l₀)⁻¹ ^ 2 * ‖g (p l₀.val) l₀‖ ^ 2 + ∑ i : Fin (m + 1), ‖(p r - x) i‖ ^ 2 := by
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
                by_cases hi : i = l₀
                · subst hi; simp [hpr_l0]
                · simp [hi]
          _ = ∑ l : Fin (m + 1),
                if l.val < r + 1 then (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 else 0 := by
              rw [hprev]
              calc (L l₀)⁻¹ ^ 2 * ‖g (p l₀.val) l₀‖ ^ 2 +
                    ∑ l : Fin (m + 1),
                      (if l.val < r then (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 else 0)
                  = ∑ l : Fin (m + 1),
                      ((if l = l₀ then (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 else 0) +
                        (if l.val < r then (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 else 0)) := by
                    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
                _ = ∑ l : Fin (m + 1),
                      (if l.val < r + 1 then (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 else 0) :=
                    Finset.sum_congr rfl fun l _ ↦ by
                      by_cases hl : l = l₀
                      · subst hl; simp [l₀]
                      · have hne : l.val ≠ r := fun h ↦ hl (Fin.ext h)
                        by_cases hlt : l.val < r
                        · have hlt' : l.val < r + 1 := Nat.lt_succ_of_lt hlt
                          simp [hl, hlt, hlt']
                        · have hlt' : ¬l.val < r + 1 := by omega
                          simp [hl, hlt, hlt']
    rw [hcoord j.val j.isLt.le]
    calc ∑ l : Fin (m + 1), (if l.val < j.val then (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 else 0)
        ≤ ∑ l : Fin (m + 1), (L l)⁻¹ ^ 2 * ‖g (p l.val) l‖ ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ by
            split_ifs
            · exact le_rfl
            · positivity
      _ ≤ ∑ l : Fin (m + 1), (2 / L_min) * ((2 * L l)⁻¹ * ‖g (p l.val) l‖ ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ by
            have hcoef : (L l)⁻¹ ^ 2 ≤ (2 / L_min) * (2 * L l)⁻¹ := by
              have hLl : 0 < L l := hL l
              rw [show (2 / L_min) * (2 * L l)⁻¹ = (L_min * L l)⁻¹ by field_simp]
              have : L_min * L l ≤ L l ^ 2 := by nlinarith [hL_lb l]
              exact (show (L l)⁻¹ ^ 2 = (L l ^ 2)⁻¹ by rw [inv_pow]).trans_le
                (inv_anti₀ (mul_pos hLmin hLl) this)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = (2 / L_min) * ∑ l : Fin (m + 1), (2 * L l)⁻¹ * ‖g (p l.val) l‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 2 / L_min * (f x - f (p (m + 1))) :=
          mul_le_mul_of_nonneg_left htel (by positivity)
  have hgx_sq : ‖g x‖ ^ 2 ≤ κ * (f x - f (p (m + 1))) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcomp : ∀ j : Fin (m + 1), ‖g x j‖ ^ 2 ≤
        2 * ‖g (p j.val) j‖ ^ 2 + 2 * Lg ^ 2 * ‖p j.val - x‖ ^ 2 := fun j ↦ by
      have htri : ‖g x j‖ ≤ ‖g (p j.val) j‖ + ‖g (p j.val) j - g x j‖ := by
        have h1 := norm_add_le (g (p j.val) j) (g x j - g (p j.val) j)
        have h2 : g (p j.val) j + (g x j - g (p j.val) j) = g x j := by abel
        rw [h2, norm_sub_rev] at h1
        exact h1
      have hcoord_lip : ‖g (p j.val) j - g x j‖ ≤ Lg * ‖p j.val - x‖ := by
        have h1 : ‖g (p j.val) j - g x j‖ ≤ ‖g (p j.val) - g x‖ := by
          have := PiLp.norm_apply_le (g (p j.val) - g x) j
          simpa [WithLp.ofLp_sub, Pi.sub_apply] using this
        exact h1.trans (hglob x (p j.val))
      have hadd := pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add le_rfl hcoord_lip)) 2
      have hsq : (‖g (p j.val) j‖ + Lg * ‖p j.val - x‖) ^ 2 ≤
          2 * ‖g (p j.val) j‖ ^ 2 + 2 * (Lg * ‖p j.val - x‖) ^ 2 := by
        nlinarith [sq_nonneg (‖g (p j.val) j‖ - Lg * ‖p j.val - x‖)]
      exact hadd.trans (hsq.trans_eq (by rw [mul_pow]; ring))
    calc ∑ j : Fin (m + 1), ‖g x j‖ ^ 2
        ≤ ∑ j : Fin (m + 1), (2 * ‖g (p j.val) j‖ ^ 2 + 2 * Lg ^ 2 * ‖p j.val - x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hcomp j
      _ = 2 * ∑ j : Fin (m + 1), ‖g (p j.val) j‖ ^ 2 +
            2 * Lg ^ 2 * ∑ j : Fin (m + 1), ‖p j.val - x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (2 * L_max * (f x - f (p (m + 1)))) +
            2 * Lg ^ 2 * (M * (2 / L_min * (f x - f (p (m + 1))))) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hsum_g zero_le_two)
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          calc ∑ j : Fin (m + 1), ‖p j.val - x‖ ^ 2
              ≤ ∑ _ : Fin (m + 1), (2 / L_min * (f x - f (p (m + 1)))) :=
                Finset.sum_le_sum fun j _ ↦ hdist_sq j
            _ = M * (2 / L_min * (f x - f (p (m + 1)))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = κ * (f x - f (p (m + 1))) := by dsimp [κ]; ring
  have hdiv : κ⁻¹ * ‖g x‖ ^ 2 ≤ f x - f (p (m + 1)) := by
    have := mul_le_mul_of_nonneg_left hgx_sq (inv_nonneg.2 hκ_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul] at this
  change f (p (m + 1)) ≤ f x - κ⁻¹ * ‖g x‖ ^ 2
  linarith

/-- **Convex `O(κ R² / (k + 1))` iteration complexity of cyclic block-coordinate gradient descent
(`5.10`, `[beck2013]`).** On any finite product `PiLp 2 E` of arbitrary real Hilbert spaces, with
`0 < L_min ≤ L i ≤ L_max`, convex `f`, minimizer `z`, and initial sublevel radius `R`
(`f x ≤ f x₀ → ‖x - z‖ ≤ R`), the cyclic full-sweep path satisfies
`f (x_k) - f z ≤ max (f x₀ - f z) (4 κ R²) / (k + 1)` where
`κ = 4 L_max + 4 (m + 1) ((m + 1) L_max)² / L_min`. This differs from `[beck2013]` by working
on arbitrary (possibly infinite-dimensional or incomplete) real Hilbert blocks without assuming
a separate global Lipschitz constant. -/
@[main_result, cite beck2013 "Theorem 3.6 (Sublinear convex rate of cyclic BCGP)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "O(kappa * R^2 / (k + 1)) convex objective gap per cyclic sweep")]
theorem cyclicBlockGradient_convex_objective_le {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : Fin (m + 1) → ℝ} {L_min L_max R : ℝ} (hLmin : 0 < L_min)
    (hL_lb : ∀ i, L_min ≤ L i) (hL_ub : ∀ i, L i ≤ L_max)
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    {x₀ z : PiLp 2 E} (hmin : IsMinOn f univ z) (hR : 0 < R)
    (hsub : ∀ x, f x ≤ f x₀ → ‖x - z‖ ≤ R) (k : ℕ) :
    let M : ℝ := ((m + 1 : ℕ) : ℝ)
    let Lg : ℝ := M * L_max
    let κ : ℝ := 4 * L_max + 4 * M * Lg ^ 2 / L_min
    f (cyclicBlockGradientPath L g x₀ k) - f z ≤
      max (f x₀ - f z) (4 * κ * R ^ 2) / ((k : ℝ) + 1) := by
  intro M Lg κ
  have hL : ∀ i, 0 < L i := fun i ↦ hLmin.trans_le (hL_lb i)
  have hLmax : 0 < L_max := (hL 0).trans_le (hL_ub 0)
  have hκ : 0 < κ := by dsimp [κ, Lg, M]; positivity
  let c : ℝ := (κ * R ^ 2)⁻¹
  have hc : 0 < c := by positivity
  let x := cyclicBlockGradientPath L g x₀
  have hmono : ∀ n, f (x (n + 1)) ≤ f (x n) := fun n ↦ by
    have hd := cyclicBlockGradientSweep_descent hLmin hL_lb hL_ub hf hF hLip (x n)
    have hnn : 0 ≤ κ⁻¹ * ‖g (x n)‖ ^ 2 := by positivity
    have hsucc : x (n + 1) = cyclicBlockGradientSweep L g (x n) :=
      Function.iterate_succ_apply' (cyclicBlockGradientSweep L g) n x₀
    rw [hsucc]; linarith
  have hle0 : ∀ n, f (x n) ≤ f x₀ := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hmono n).trans ih
  have hrec : ∀ n, f (x (n + 1)) - f z ≤ (f (x n) - f z) - c * (f (x n) - f z) ^ 2 := fun n ↦ by
    have hd := cyclicBlockGradientSweep_descent hLmin hL_lb hL_ub hf hF hLip (x n)
    have hcv : f (x n) - f z ≤ ‖g (x n)‖ * R := by
      have h1 := hf.fderiv_apply_sub_le (mem_univ (x n)) (mem_univ z) (hF (x n))
      change ⟪g (x n), z - x n⟫_ℝ ≤ f z - f (x n) at h1
      have h2 := abs_real_inner_le_norm (g (x n)) (z - x n)
      have h3 : ‖z - x n‖ ≤ R := by rw [norm_sub_rev]; exact hsub (x n) (hle0 n)
      have h4 : -⟪g (x n), z - x n⟫_ℝ ≤ ‖g (x n)‖ * R :=
        (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
      linarith
    have hsq : (f (x n) - f z) ^ 2 ≤ ‖g (x n)‖ ^ 2 * R ^ 2 := by
      have hnn : 0 ≤ f (x n) - f z := sub_nonneg.2 (isMinOn_iff.mp hmin (x n) (mem_univ _))
      calc (f (x n) - f z) ^ 2 ≤ (‖g (x n)‖ * R) ^ 2 := pow_le_pow_left₀ hnn hcv 2
        _ = ‖g (x n)‖ ^ 2 * R ^ 2 := mul_pow _ _ _
    have hcsq : c * (f (x n) - f z) ^ 2 ≤ κ⁻¹ * ‖g (x n)‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq hc.le
      have h2 : c * (‖g (x n)‖ ^ 2 * R ^ 2) = κ⁻¹ * ‖g (x n)‖ ^ 2 := by
        dsimp [c]; field_simp
      linarith
    have hsucc : x (n + 1) = cyclicBlockGradientSweep L g (x n) :=
      Function.iterate_succ_apply' (cyclicBlockGradientSweep L g) n x₀
    rw [hsucc]; linarith
  let B : ℝ := max (f x₀ - f z) (4 * κ * R ^ 2)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hcB : 4 ≤ c * B := by
    have h1 : 4 * κ * R ^ 2 ≤ B := le_max_right _ _
    calc (4 : ℝ) = c * (4 * κ * R ^ 2) := by dsimp [c]; field_simp
      _ ≤ c * B := mul_le_mul_of_nonneg_left h1 hc.le
  induction k with
  | zero => simp [cyclicBlockGradientPath]
  | succ k ih =>
    set u : ℝ := f (x k) - f z
    have hkp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkp2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    by_cases hhalf : u ≤ B / (2 * ((k : ℝ) + 1))
    · have hle : B / (2 * ((k : ℝ) + 1)) ≤ B / ((k : ℝ) + 2) :=
        div_le_div_of_nonneg_left hB_pos.le hkp2 (by linarith)
      exact ((sub_le_sub_right (hmono k) _).trans hhalf).trans hle
    · push Not at hhalf
      have hsq : (B / (2 * ((k : ℝ) + 1))) ^ 2 ≤ u ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf.le 2
      have hstep := hrec k
      have hdec : B / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ c * (B / (2 * ((k : ℝ) + 1))) ^ 2 := by
        have h1 : B / ((k : ℝ) + 1) ^ 2 ≤ c * B ^ 2 / (4 * ((k : ℝ) + 1) ^ 2) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hkp1) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hcB
            (mul_nonneg hB_pos.le (sq_nonneg ((k : ℝ) + 1)))
          linarith
        have h2 : B / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ B / ((k : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_left hB_pos.le (sq_pos_of_pos hkp1) (by nlinarith)
        exact h2.trans (h1.trans_eq (by field_simp; ring))
      have htel_id : B / ((k : ℝ) + 1) - B / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
          B / ((k : ℝ) + 2) := by field_simp; ring
      have := mul_le_mul_of_nonneg_left hsq hc.le
      linarith

/-- **Global linear convergence of cyclic block-coordinate gradient descent under PL (`5.10`,
`[beck2013]`).** Under `μ`-Polyak–Łojasiewicz (`2 μ (f x - f z) ≤ ‖g x‖²`), cyclic full sweeps
satisfy `f (x_k) - f z ≤ (1 - 2 μ / κ)^k * (f x₀ - f z)` on arbitrary finite products of real
Hilbert spaces. This differs from `[beck2013]` by proving the PL rate directly on arbitrary
(possibly infinite-dimensional or incomplete) real Hilbert blocks without assuming strong
convexity or a separate global Lipschitz constant. -/
@[main_result, cite beck2013 "Theorem 3.7 (Linear rate under strong convexity / PL)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Global linear rate (1 - 2 * mu / kappa)^k per cyclic sweep")]
theorem cyclicBlockGradient_pl_linear_rate {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : Fin (m + 1) → ℝ} {L_min L_max μ : ℝ} (hLmin : 0 < L_min)
    (hL_lb : ∀ i, L_min ≤ L i) (hL_ub : ∀ i, L i ≤ L_max)
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    {x₀ z : PiLp 2 E} (hmin : IsMinOn f univ z) (_hμ : 0 ≤ μ)
    (hpl : ∀ x, 2 * μ * (f x - f z) ≤ ‖g x‖ ^ 2) (k : ℕ) :
    let M : ℝ := ((m + 1 : ℕ) : ℝ)
    let Lg : ℝ := M * L_max
    let κ : ℝ := 4 * L_max + 4 * M * Lg ^ 2 / L_min
    f (cyclicBlockGradientPath L g x₀ k) - f z ≤
      (1 - 2 * μ / κ) ^ k * (f x₀ - f z) := by
  intro M Lg κ
  have hL : ∀ i, 0 < L i := fun i ↦ hLmin.trans_le (hL_lb i)
  have hLmax : 0 < L_max := (hL 0).trans_le (hL_ub 0)
  have hκ : 0 < κ := by dsimp [κ, Lg, M]; positivity
  by_cases h0 : f x₀ - f z = 0
  · have hmono : ∀ n, f (cyclicBlockGradientPath L g x₀ n) ≤ f x₀ := fun n ↦ by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have hd := cyclicBlockGradientSweep_descent hLmin hL_lb hL_ub hf hF hLip
          (cyclicBlockGradientPath L g x₀ n)
        rw [cyclicBlockGradientPath, Function.iterate_succ_apply']
        have hnn : 0 ≤ κ⁻¹ * ‖g (cyclicBlockGradientPath L g x₀ n)‖ ^ 2 := by positivity
        change f (cyclicBlockGradientSweep L g (cyclicBlockGradientPath L g x₀ n)) ≤ f x₀
        linarith
    rw [h0, mul_zero]; linarith [hmono k]
  · have hpos : 0 < f x₀ - f z :=
      lt_of_le_of_ne (sub_nonneg.2 (isMinOn_iff.mp hmin x₀ (mem_univ _))) (Ne.symm h0)
    have h1ρ : 0 ≤ 1 - 2 * μ / κ := by
      have hd := cyclicBlockGradientSweep_descent hLmin hL_lb hL_ub hf hF hLip x₀
      have hmin_step : f z ≤ f (cyclicBlockGradientSweep L g x₀) :=
        isMinOn_iff.mp hmin _ (mem_univ _)
      have hstep : f (cyclicBlockGradientSweep L g x₀) - f z ≤
          (1 - 2 * μ / κ) * (f x₀ - f z) := by
        have := mul_le_mul_of_nonneg_left (hpl x₀) (inv_nonneg.2 hκ.le)
        have heq : κ⁻¹ * (2 * μ * (f x₀ - f z)) = 2 * μ / κ * (f x₀ - f z) := by ring
        linarith
      nlinarith
    induction k with
    | zero => simp [cyclicBlockGradientPath]
    | succ k ih =>
      rw [cyclicBlockGradientPath, Function.iterate_succ_apply', pow_succ']
      have hd := cyclicBlockGradientSweep_descent hLmin hL_lb hL_ub hf hF hLip
        (cyclicBlockGradientPath L g x₀ k)
      have hstep : f (cyclicBlockGradientSweep L g (cyclicBlockGradientPath L g x₀ k)) - f z ≤
          (1 - 2 * μ / κ) * (f (cyclicBlockGradientPath L g x₀ k) - f z) := by
        have := mul_le_mul_of_nonneg_left (hpl (cyclicBlockGradientPath L g x₀ k))
          (inv_nonneg.2 hκ.le)
        have heq : κ⁻¹ * (2 * μ * (f (cyclicBlockGradientPath L g x₀ k) - f z)) =
            2 * μ / κ * (f (cyclicBlockGradientPath L g x₀ k) - f z) := by ring
        linarith
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih h1ρ).trans_eq (by ring))

/-- **Global linear convergence of cyclic block-coordinate gradient descent under strong convexity
(`5.10`, `[beck2013]`).** Direct corollary of `cyclicBlockGradient_pl_linear_rate` for any
`μ`-strongly convex differentiable objective on arbitrary finite products of real Hilbert spaces.
This differs from `[beck2013]` by deriving PL from strong convexity on arbitrary real Hilbert
blocks without finite dimension. -/
@[main_result, cite beck2013 "Theorem 3.7 (Strongly convex linear rate)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Global linear rate (1 - 2 * mu / kappa)^k under mu-strong convexity")]
theorem cyclicBlockGradient_strong_convex_linear_rate {f : PiLp 2 E → ℝ}
    {g : PiLp 2 E → PiLp 2 E} {L : Fin (m + 1) → ℝ} {L_min L_max μ : ℝ} (hLmin : 0 < L_min)
    (hL_lb : ∀ i, L_min ≤ L i) (hL_ub : ∀ i, L i ≤ L_max)
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    {x₀ z : PiLp 2 E} (hmin : IsMinOn f univ z) (hμ : 0 < μ)
    (hstrong : ∀ x y, f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) (k : ℕ) :
    let M : ℝ := ((m + 1 : ℕ) : ℝ)
    let Lg : ℝ := M * L_max
    let κ : ℝ := 4 * L_max + 4 * M * Lg ^ 2 / L_min
    f (cyclicBlockGradientPath L g x₀ k) - f z ≤
      (1 - 2 * μ / κ) ^ k * (f x₀ - f z) := by
  refine cyclicBlockGradient_pl_linear_rate hLmin hL_lb hL_ub hf hF hLip hmin hμ.le (fun x ↦ ?_) k
  have hsc := hstrong x z
  have hcs : -‖g x‖ * ‖z - x‖ ≤ ⟪g x, z - x⟫_ℝ := by
    have := (abs_le.1 (abs_real_inner_le_norm (g x) (z - x))).1; linarith
  have hquad : 0 ≤ (μ * ‖z - x‖ - ‖g x‖) ^ 2 := sq_nonneg _
  nlinarith [hμ]

end OptimizationDynamics
