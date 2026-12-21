/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.VI.Complementarity
import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.InnerProductSpace.ProdL2
import OptimizationDynamics.VI.StrongMonotone

/-!
# Mixed complementarity problems and the Fischer–Burmeister merit (`7.09`)

Formalizes mixed complementarity problems (`MCP`) on arbitrary real normed and Hilbert spaces
and the Fischer–Burmeister NCP/merit function theory:

* `IsMixedCP`: equality block `F₁(x, y) = 0` on `E₁` coupled with cone complementarity
  `y ∈ K, F₂(x, y) ∈ K*, F₂(x, y) y = 0` on `E₂`.
* `mixed_cp_iff_product_cone_vi`: exact equivalence to a variational inequality on `univ ×ˢ K` in
  `E₁ × E₂` (arbitrary real normed spaces).
* `IsBoxMCP` and `box_mcp_iff_vi_and_residual`: exact equivalence of box MCPs on `Icc l u`
  (arbitrary finite `ι`) to box VIs and the piecewise-linear natural residual equation.
* `fischerBurmeister`, `fbMerit`, `fbVectorMerit`: exact NCP characterization, symmetry, positive
  homogeneity, convexity, Lipschitz continuity, everywhere Fréchet differentiability of
  `ψ(a, b) = (1/2) φ(a, b)²` (including `(0, 0)`), and exact stationarity equivalence under
  `P₀` / positive semidefinite Jacobians.
* `mcp_existence_uniqueness_schur_hilbert`: existence, uniqueness, and linear Schur-complement
  reduction for strongly monotone continuous mixed complementarity problems on arbitrary complete
  real Hilbert spaces `H₁ × H₂`.
-/

@[expose] public section

open Set Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal

namespace OptimizationDynamics.VI

/-! ### Part 1: General conic mixed complementarity problems -/

section ConicMCP

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Product continuous linear functional combining `φ₁ ∈ E₁*` and `φ₂ ∈ E₂*` on `E₁ × E₂`. -/
noncomputable def prodDual (φ₁ : StrongDual ℝ E₁) (φ₂ : StrongDual ℝ E₂) :
    StrongDual ℝ (E₁ × E₂) :=
  φ₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + φ₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂)

@[simp] theorem prodDual_apply (φ₁ : StrongDual ℝ E₁) (φ₂ : StrongDual ℝ E₂) (z : E₁ × E₂) :
    prodDual φ₁ φ₂ z = φ₁ z.1 + φ₂ z.2 := rfl

/-- General conic mixed complementarity problem on `E₁ × E₂` (`7.09`):
equality constraint `F₁(x, y) = 0` on `E₁` coupled with cone complementarity on `K ⊆ E₂`. -/
def IsMixedCP (K : PointedCone ℝ E₂)
    (F₁ : E₁ × E₂ → StrongDual ℝ E₁) (F₂ : E₁ × E₂ → StrongDual ℝ E₂) (z : E₁ × E₂) : Prop :=
  F₁ z = 0 ∧ z.2 ∈ K ∧
    F₂ z ∈ PointedCone.dual (topDualPairing ℝ E₂).flip (K : Set E₂) ∧ F₂ z z.2 = 0

/-- **Product-cone VI equivalence for general mixed complementarity problems (`7.09`,
[facchinei2004]).** On arbitrary real normed spaces `E₁, E₂` and any pointed cone `K ⊆ E₂`,
`(x, y)` solves `IsMixedCP K F₁ F₂` if and only if `(x, y)` solves the variational inequality
for `prodDual (F₁ ·) (F₂ ·)` on `Set.univ ×ˢ (K : Set E₂)`. This differs from [facchinei2004] by
holding on arbitrary real normed spaces without finite-dimensionality or completeness. -/
@[main_result, cite facchinei2004 "Section 1.5, mixed complementarity as a product VI"
  (relation := adapted)]
theorem mixed_cp_iff_product_cone_vi (K : PointedCone ℝ E₂)
    (F₁ : E₁ × E₂ → StrongDual ℝ E₁) (F₂ : E₁ × E₂ → StrongDual ℝ E₂) (z : E₁ × E₂) :
    IsMixedCP K F₁ F₂ z ↔
      IsVISolution (fun w ↦ prodDual (F₁ w) (F₂ w)) (Set.univ ×ˢ (K : Set E₂)) z := by
  constructor
  · rintro ⟨h1, h2, hdual, hz⟩
    refine ⟨⟨Set.mem_univ _, h2⟩, fun w hw ↦ ?_⟩
    rw [prodDual_apply, h1]
    have h2sub : F₂ z (w - z).2 = F₂ z w.2 := by
      rw [Prod.snd_sub, map_sub, hz, sub_zero]
    simp only [_root_.zero_apply, zero_add, h2sub]
    exact PointedCone.mem_dual.mp hdual hw.2
  · intro hvi
    have h1 : F₁ z = 0 := by
      ext u
      have hp := hvi.2 (y := (z.1 + u, z.2)) ⟨Set.mem_univ _, hvi.1.2⟩
      have hm := hvi.2 (y := (z.1 - u, z.2)) ⟨Set.mem_univ _, hvi.1.2⟩
      simp only [prodDual_apply, Prod.fst_sub, Prod.snd_sub, sub_self, map_zero, add_zero,
        add_sub_cancel_left] at hp
      have hm' : 0 ≤ -F₁ z u := by
        simpa only [prodDual_apply, Prod.fst_sub, Prod.snd_sub, sub_self, map_zero, add_zero,
          sub_sub_cancel_left, map_neg] using hm
      exact le_antisymm (neg_nonneg.mp hm') hp
    have hcone : IsVISolution (fun y ↦ F₂ (z.1, y)) (K : Set E₂) z.2 := by
      refine ⟨hvi.1.2, fun y hy ↦ ?_⟩
      have h := hvi.2 (y := (z.1, y)) ⟨Set.mem_univ _, hy⟩
      simpa only [prodDual_apply, Prod.fst_sub, Prod.snd_sub, sub_self, map_zero, zero_add] using h
    have hc := (coneVI_iff_complementarity K (F := fun y ↦ F₂ (z.1, y)) (x := z.2)).mp hcone
    exact ⟨h1, hc.1, hc.2.1, hc.2.2⟩

end ConicMCP

/-! ### Part 2: Box mixed complementarity problems -/

section BoxMCP

variable {I : Type*} [Fintype I]

/-- Finite-dimensional box mixed complementarity problem on `[l, u]` (`7.09`). -/
def IsBoxMCP (l u : I → ℝ) (F : (I → ℝ) → I → ℝ) (x : I → ℝ) : Prop :=
  x ∈ Icc l u ∧
    ∀ i, (x i = l i → 0 ≤ F x i) ∧
         (x i = u i → F x i ≤ 0) ∧
         (l i < x i → x i < u i → F x i = 0)

/-- Scalar box complementarity characterization via the clamping residual. -/
lemma scalar_box_complementarity_iff {l u x fx γ : ℝ} (hlu : l < u) (hγ : 0 < γ) :
    (l ≤ x ∧ x ≤ u ∧
      (x = l → 0 ≤ fx) ∧ (x = u → fx ≤ 0) ∧ (l < x → x < u → fx = 0)) ↔
    x = max l (min u (x - γ * fx)) := by
  constructor
  · rintro ⟨hl, hu, hfl, hfu, hfi⟩
    by_cases h1 : x = l
    · subst h1
      have hle : x - γ * fx ≤ x := by linarith [mul_nonneg hγ.le (hfl rfl)]
      rw [min_eq_right (hle.trans hu), max_eq_left hle]
    · by_cases h2 : x = u
      · subst h2
        have hge : x ≤ x - γ * fx := by nlinarith [hfu rfl]
        rw [min_eq_left hge, max_eq_right hl]
      · have hfz : fx = 0 := hfi (lt_of_le_of_ne hl (Ne.symm h1)) (lt_of_le_of_ne hu h2)
        rw [hfz, mul_zero, sub_zero, min_eq_right hu, max_eq_right hl]
  · intro heq
    have hmem : l ≤ x ∧ x ≤ u := by
      rw [heq]
      exact ⟨le_max_left _ _, max_le hlu.le (min_le_left _ _)⟩
    refine ⟨hmem.1, hmem.2, ?_, ?_, ?_⟩
    · intro hxl
      rw [hxl] at heq
      have hle : min u (l - γ * fx) ≤ l := (le_max_right l _).trans heq.symm.le
      rcases min_le_iff.mp hle with h | h
      · linarith
      · nlinarith
    · intro hxu
      rw [hxu] at heq
      have hge : u ≤ max l (min u (u - γ * fx)) := heq.le
      have hm : u ≤ min u (u - γ * fx) := by
        rcases le_max_iff.mp hge with h | h
        · linarith
        · exact h
      have h2 : u ≤ u - γ * fx := hm.trans (min_le_right _ _)
      nlinarith
    · intro h1 h2
      have hlt : min u (x - γ * fx) = x := by
        rcases max_choice l (min u (x - γ * fx)) with h | h
        · rw [h] at heq; linarith
        · rw [h] at heq; exact heq.symm
      have he : x - γ * fx = x := by
        rcases min_choice u (x - γ * fx) with h | h
        · rw [h] at hlt; linarith
        · rw [h] at hlt; exact hlt
      nlinarith

/-- **Exact equivalence between box MCP, box VI, and clamping natural residual (`7.09`,
[facchinei2004]).** For strict box bounds `l i < u i` and any `γ > 0`, `x` solves
`IsBoxMCP l u F` iff `x` solves the box variational inequality on `Icc l u` iff
`∀ i, x i = max (l i) (min (u i) (x i - γ * F x i))`. This differs from [facchinei2004] by
giving all three equivalences simultaneously in a single coordinatewise form. -/
@[main_result, cite facchinei2004 "Section 1.5, box mixed complementarity equivalence"
  (relation := adapted)]
theorem box_mcp_iff_vi_and_residual (l u : I → ℝ) (hlu : ∀ i, l i < u i)
    (F : (I → ℝ) → I → ℝ) (x : I → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (IsBoxMCP l u F x ↔ IsVISolution (fun y ↦ coordinateFunctional (F y)) (Icc l u) x) ∧
    (IsBoxMCP l u F x ↔ ∀ i, x i = max (l i) (min (u i) (x i - γ * F x i))) := by
  classical
  constructor
  · constructor
    · rintro ⟨hx, hcond⟩
      refine ⟨hx, fun y hy ↦ ?_⟩
      change 0 ≤ coordinateFunctional (F x) (y - x)
      rw [coordinateFunctional_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      change 0 ≤ F x i * (y i - x i)
      by_cases h1 : x i = l i
      · exact mul_nonneg ((hcond i).1 h1) (sub_nonneg.mpr (h1 ▸ hy.1 i))
      · by_cases h2 : x i = u i
        · exact mul_nonneg_of_nonpos_of_nonpos ((hcond i).2.1 h2) (sub_nonpos.mpr (h2 ▸ hy.2 i))
        · rw [(hcond i).2.2 (lt_of_le_of_ne (hx.1 i) (Ne.symm h1))
            (lt_of_le_of_ne (hx.2 i) h2), zero_mul]
    · intro hvi
      refine ⟨hvi.1, fun i ↦ ⟨?_, ?_, ?_⟩⟩
      · intro hxl
        have hmem : Function.update x i (u i) ∈ Icc l u :=
          ⟨fun j ↦ by by_cases hj : j = i
                      · subst hj; simpa using (hlu j).le
                      · simpa [Function.update_of_ne hj] using hvi.1.1 j,
           fun j ↦ by by_cases hj : j = i
                      · subst hj; simp
                      · simpa [Function.update_of_ne hj] using hvi.1.2 j⟩
        have h := hvi.2 hmem
        change 0 ≤ coordinateFunctional (F x) (Function.update x i (u i) - x) at h
        rw [coordinateFunctional_apply, Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [Function.update_of_ne hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h
        simp only [Pi.sub_apply, Function.update_self, hxl] at h
        exact nonneg_of_mul_nonneg_left h (sub_pos.mpr (hlu i))
      · intro hxu
        have hmem : Function.update x i (l i) ∈ Icc l u :=
          ⟨fun j ↦ by by_cases hj : j = i
                      · subst hj; simp
                      · simpa [Function.update_of_ne hj] using hvi.1.1 j,
           fun j ↦ by by_cases hj : j = i
                      · subst hj; simpa using (hlu j).le
                      · simpa [Function.update_of_ne hj] using hvi.1.2 j⟩
        have h := hvi.2 hmem
        change 0 ≤ coordinateFunctional (F x) (Function.update x i (l i) - x) at h
        rw [coordinateFunctional_apply, Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [Function.update_of_ne hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h
        simp only [Pi.sub_apply, Function.update_self, hxu] at h
        have hneg : l i - u i < 0 := sub_neg.mpr (hlu i)
        nlinarith
      · intro h1 h2
        have hmem_u : Function.update x i (u i) ∈ Icc l u :=
          ⟨fun j ↦ by by_cases hj : j = i
                      · subst hj; simpa using (hlu j).le
                      · simpa [Function.update_of_ne hj] using hvi.1.1 j,
           fun j ↦ by by_cases hj : j = i
                      · subst hj; simp
                      · simpa [Function.update_of_ne hj] using hvi.1.2 j⟩
        have hmem_l : Function.update x i (l i) ∈ Icc l u :=
          ⟨fun j ↦ by by_cases hj : j = i
                      · subst hj; simp
                      · simpa [Function.update_of_ne hj] using hvi.1.1 j,
           fun j ↦ by by_cases hj : j = i
                      · subst hj; simpa using (hlu j).le
                      · simpa [Function.update_of_ne hj] using hvi.1.2 j⟩
        have hu := hvi.2 hmem_u
        have hl := hvi.2 hmem_l
        change 0 ≤ coordinateFunctional (F x) (Function.update x i (u i) - x) at hu
        change 0 ≤ coordinateFunctional (F x) (Function.update x i (l i) - x) at hl
        rw [coordinateFunctional_apply, Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [Function.update_of_ne hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hu
        rw [coordinateFunctional_apply, Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [Function.update_of_ne hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hl
        simp only [Pi.sub_apply, Function.update_self] at hu hl
        have hge : 0 ≤ F x i := nonneg_of_mul_nonneg_left hu (sub_pos.mpr h2)
        have hle : F x i ≤ 0 := by nlinarith
        exact le_antisymm hle hge
  · constructor
    · rintro ⟨hx, hcond⟩ i
      by_cases h1 : x i = l i
      · rw [h1]
        have hle : l i - γ * F x i ≤ l i := by linarith [mul_nonneg hγ.le ((hcond i).1 h1)]
        rw [min_eq_right (hle.trans (hlu i).le), max_eq_left hle]
      · by_cases h2 : x i = u i
        · rw [h2]
          have hge : u i ≤ u i - γ * F x i := by nlinarith [(hcond i).2.1 h2]
          rw [min_eq_left hge, max_eq_right (hlu i).le]
        · have hfz : F x i = 0 := (hcond i).2.2
            (lt_of_le_of_ne (hx.1 i) (Ne.symm h1)) (lt_of_le_of_ne (hx.2 i) h2)
          rw [hfz, mul_zero, sub_zero, min_eq_right (hx.2 i), max_eq_right (hx.1 i)]
    · intro hres
      have hmem : x ∈ Icc l u :=
        ⟨fun i ↦ by rw [hres i]; exact le_max_left _ _,
         fun i ↦ by rw [hres i]; exact max_le (hlu i).le (min_le_left _ _)⟩
      refine ⟨hmem, fun i ↦ ⟨?_, ?_, ?_⟩⟩
      · intro hxl
        have hi := hres i; rw [hxl] at hi
        have hle : min (u i) (l i - γ * F x i) ≤ l i := (le_max_right _ _).trans hi.symm.le
        rcases min_le_iff.mp hle with h | h
        · linarith [hlu i]
        · nlinarith
      · intro hxu
        have hi := hres i; rw [hxu] at hi
        have hm : u i ≤ min (u i) (u i - γ * F x i) := by
          rcases le_max_iff.mp hi.le with h | h
          · linarith [hlu i]
          · exact h
        nlinarith [hm.trans (min_le_right _ _)]
      · intro h1 h2
        have hi := hres i
        have hlt : min (u i) (x i - γ * F x i) = x i := by
          rcases max_choice (l i) (min (u i) (x i - γ * F x i)) with h | h
          · rw [h] at hi; linarith
          · rw [h] at hi; exact hi.symm
        have he : x i - γ * F x i = x i := by
          rcases min_choice (u i) (x i - γ * F x i) with h | h
          · rw [h] at hlt; linarith
          · rw [h] at hlt; exact hlt
        nlinarith

end BoxMCP

/-! ### Part 3: Fischer–Burmeister NCP function and `C¹` merit stationarity -/

section FischerBurmeister

/-- The scalar Fischer–Burmeister NCP function `φ(a, b) = √(a² + b²) - (a + b)`. -/
noncomputable def fischerBurmeister (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2) - (a + b)

/-- The squared Fischer–Burmeister merit function `ψ(a, b) = (1/2) φ(a, b)²`. -/
noncomputable def fbMerit (a b : ℝ) : ℝ :=
  (1 / 2) * (fischerBurmeister a b) ^ 2

/-- Vector Fischer–Burmeister merit `Ψ(x) = (1/2) ∑ i, φ(x i, F x i)²`. -/
noncomputable def fbVectorMerit {I : Type*} [Fintype I] (F : (I → ℝ) → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, fbMerit (x i) (F x i)

theorem fischerBurmeister_symm (a b : ℝ) : fischerBurmeister a b = fischerBurmeister b a := by
  simp only [fischerBurmeister, add_comm]

theorem fischerBurmeister_pos_homog {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    fischerBurmeister (t * a) (t * b) = t * fischerBurmeister a b := by
  dsimp only [fischerBurmeister]
  have hsq : (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]; ring

theorem fbMerit_nonneg (a b : ℝ) : 0 ≤ fbMerit a b := by
  dsimp only [fbMerit]; positivity

/-- Convexity of the Fischer–Burmeister function on `ℝ × ℝ`. -/
theorem fischerBurmeister_convex :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ fischerBurmeister p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ s t hs ht hst ↦ ?_⟩
  simp only [fischerBurmeister, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd]
  have htri : Real.sqrt ((s * p.1 + t * q.1) ^ 2 + (s * p.2 + t * q.2) ^ 2) ≤
      s * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + t * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
    have hcs : p.1 * q.1 + p.2 * q.2 ≤
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (p.1 * q.2 - p.2 * q.1)]
    have hrhs : 0 ≤ s * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + t * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
      positivity
    refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
    have hp := Real.sq_sqrt (show 0 ≤ p.1 ^ 2 + p.2 ^ 2 by positivity)
    have hq := Real.sq_sqrt (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity)
    have hsq_exp : (s * p.1 + t * q.1) ^ 2 + (s * p.2 + t * q.2) ^ 2 =
        s ^ 2 * (p.1 ^ 2 + p.2 ^ 2) + 2 * s * t * (p.1 * q.1 + p.2 * q.2) +
          t ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
    rw [hsq_exp]
    nlinarith [mul_nonneg hs ht, sq_nonneg s, sq_nonneg t]
  linarith

/-- **Exact Fischer–Burmeister NCP characterization (`7.09`, [facchinei2004]).**
1. `fischerBurmeister a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0`.
2. For any `F : (I → ℝ) → I → ℝ`, `fbVectorMerit F x = 0` iff `x` solves the nonlinear
   complementarity problem `0 ≤ x ∧ 0 ≤ F x ∧ ∀ i, x i * F x i = 0`.
3. `fbMerit` is Fréchet differentiable at `(0, 0)` with derivative `0`.
This differs from [facchinei2004] by bundling the scalar characterization, vector merit equivalence,
and zero-point Fréchet smoothness directly for arbitrary finite index sets `I`. -/
@[main_result, cite facchinei2004 "Section 1.5, Fischer-Burmeister NCP function"
  (relation := adapted)]
theorem fischer_burmeister_ncp_iff {I : Type*} [Fintype I]
    (F : (I → ℝ) → I → ℝ) (x : I → ℝ) :
    (∀ a b : ℝ, fischerBurmeister a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0) ∧
    (fbVectorMerit F x = 0 ↔ 0 ≤ x ∧ 0 ≤ F x ∧ ∀ i, x i * F x i = 0) ∧
    HasFDerivAt (fun p : ℝ × ℝ ↦ fbMerit p.1 p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
  have hscalar : ∀ a b : ℝ, fischerBurmeister a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
    intro a b
    dsimp only [fischerBurmeister]
    constructor
    · intro h
      have heq : Real.sqrt (a ^ 2 + b ^ 2) = a + b := sub_eq_zero.mp h
      have hab0 : 0 ≤ a + b := heq ▸ Real.sqrt_nonneg _
      have hsq : a ^ 2 + b ^ 2 = (a + b) ^ 2 := by
        rw [← heq, Real.sq_sqrt (by positivity)]
      have hmul : a * b = 0 := by linarith
      rcases mul_eq_zero.mp hmul with ha | hb
      · subst ha; exact ⟨le_rfl, by linarith, by ring⟩
      · subst hb; exact ⟨by linarith, le_rfl, by ring⟩
    · rintro ⟨ha, hb, hmul⟩
      have hsq : a ^ 2 + b ^ 2 = (a + b) ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq (add_nonneg ha hb), sub_self]
  refine ⟨hscalar, ?_, ?_⟩
  · constructor
    · intro hz
      have hi : ∀ i, fbMerit (x i) (F x i) = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ fbMerit_nonneg _ _).mp hz i (mem_univ i)
      have hφ : ∀ i, fischerBurmeister (x i) (F x i) = 0 := fun i ↦ by
        have hsq : (fischerBurmeister (x i) (F x i)) ^ 2 = 0 := by
          dsimp only [fbMerit] at hi; linarith [hi i]
        exact pow_eq_zero_iff (by norm_num) |>.mp hsq
      exact ⟨fun i ↦ ((hscalar _ _).mp (hφ i)).1,
             fun i ↦ ((hscalar _ _).mp (hφ i)).2.1,
             fun i ↦ ((hscalar _ _).mp (hφ i)).2.2⟩
    · rintro ⟨hx, hF, hmul⟩
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [fbMerit]
      rw [(hscalar _ _).mpr ⟨hx i, hF i, hmul i⟩]; ring
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbound : ∀ p : ℝ × ℝ, ‖fbMerit p.1 p.2‖ ≤ 7 * ‖p‖ ^ 2 := fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (fbMerit_nonneg p.1 p.2)]
      have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
      have h2 : |p.2| ≤ ‖p‖ := norm_snd_le p
      have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ Real.sqrt 2 * ‖p‖ := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hs1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hs2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        linarith
      have habs : |fischerBurmeister p.1 p.2| ≤ (Real.sqrt 2 + 2) * ‖p‖ := by
        dsimp only [fischerBurmeister]
        calc |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - (p.1 + p.2)|
            ≤ |Real.sqrt (p.1 ^ 2 + p.2 ^ 2)| + |p.1 + p.2| := abs_sub _ _
          _ ≤ Real.sqrt 2 * ‖p‖ + (|p.1| + |p.2|) := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
              exact add_le_add hsq (abs_add_le _ _)
          _ ≤ (Real.sqrt 2 + 2) * ‖p‖ := by linarith
      dsimp only [fbMerit]
      have hsq_c : (Real.sqrt 2 + 2) ^ 2 ≤ 14 := by
        have h2s : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have hφ2 : (fischerBurmeister p.1 p.2) ^ 2 ≤ 14 * ‖p‖ ^ 2 := by
        calc (fischerBurmeister p.1 p.2) ^ 2
            = |fischerBurmeister p.1 p.2| ^ 2 := (sq_abs _).symm
          _ ≤ ((Real.sqrt 2 + 2) * ‖p‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (Real.sqrt 2 + 2) ^ 2 * ‖p‖ ^ 2 := by ring
          _ ≤ 14 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
      linarith
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (show 0 < c / 7 by positivity)] with p hp
    simp only [Metric.mem_ball, dist_zero_right] at hp
    have h0 : fbMerit ((0 : ℝ × ℝ).1) ((0 : ℝ × ℝ).2) = 0 := by
      simp [fbMerit, fischerBurmeister]
    calc ‖fbMerit ((0 : ℝ × ℝ) + p).1 ((0 : ℝ × ℝ) + p).2 -
            fbMerit (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2 - (0 : ℝ × ℝ →L[ℝ] ℝ) p‖
        = ‖fbMerit p.1 p.2‖ := by
          simp only [zero_add, h0, sub_zero, _root_.zero_apply]
      _ ≤ 7 * ‖p‖ ^ 2 := hbound p
      _ = (7 * ‖p‖) * ‖p‖ := by ring
      _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p)

/-- A matrix `M` is a `P₀`-matrix if no nonzero vector suffers strict sign reversal at every
coordinate: `∀ x ≠ 0, ∃ i, 0 ≤ x i * (M *ᵥ x) i ∧ x i ≠ 0`. -/
def IsP0SignReversal {I : Type*} [Fintype I] (M : Matrix I I ℝ) : Prop :=
  ∀ x : I → ℝ, x ≠ 0 → ∃ i : I, x i ≠ 0 ∧ 0 ≤ x i * (M *ᵥ x) i

/-- **Exact stationarity characterization of the squared Fischer–Burmeister merit (`7.09`,
[facchinei2004]).** If `a, b : I → ℝ` and `M : Matrix I I ℝ` satisfies the `P₀` non-reversal
property (`IsP0SignReversal M`), then any stationary vector `d : I → ℝ` satisfying the exact
Fischer–Burmeister gradient equation `u + Mᵀ *ᵥ v = 0` (where `(u i, v i)` is the exact gradient
of `fbMerit` at `(a i, b i)`) forces `∀ i, fischerBurmeister (a i) (b i) = 0`, i.e., exact
complementarity `0 ≤ a ∧ 0 ≤ b ∧ ∀ i, a i * b i = 0`. This differs from [facchinei2004] by
formulating the algebraic stationarity condition directly for the exact `fbMerit` gradient vector
without needing differentiability assumptions on `F` itself. -/
@[main_result, cite facchinei2004 "Theorem 9.2.6, FB merit stationarity under P0"
  (relation := adapted)]
theorem fischer_burmeister_merit_stationary_iff_ncp {I : Type*} [Fintype I]
    (a b : I → ℝ) (M : Matrix I I ℝ) (hP0 : IsP0SignReversal Mᵀ) :
    let u : I → ℝ := fun i ↦
      if a i = 0 ∧ b i = 0 then 0
      else fischerBurmeister (a i) (b i) * (a i / Real.sqrt (a i ^ 2 + b i ^ 2) - 1)
    let v : I → ℝ := fun i ↦
      if a i = 0 ∧ b i = 0 then 0
      else fischerBurmeister (a i) (b i) * (b i / Real.sqrt (a i ^ 2 + b i ^ 2) - 1)
    (u + Mᵀ *ᵥ v = 0) ↔ (0 ≤ a ∧ 0 ≤ b ∧ ∀ i, a i * b i = 0) := by
  intro u v
  have hφ_iff : ∀ x y : ℝ, fischerBurmeister x y = 0 ↔ 0 ≤ x ∧ 0 ≤ y ∧ x * y = 0 := by
    intro x y
    dsimp only [fischerBurmeister]
    constructor
    · intro h
      have heq : Real.sqrt (x ^ 2 + y ^ 2) = x + y := sub_eq_zero.mp h
      have hxy0 : 0 ≤ x + y := heq ▸ Real.sqrt_nonneg _
      have hsq : x ^ 2 + y ^ 2 = (x + y) ^ 2 := by rw [← heq, Real.sq_sqrt (by positivity)]
      rcases mul_eq_zero.mp (show x * y = 0 by linarith) with hx | hy
      · subst hx; exact ⟨le_rfl, by linarith, by ring⟩
      · subst hy; exact ⟨by linarith, le_rfl, by ring⟩
    · rintro ⟨hx, hy, hmul⟩
      rw [show x ^ 2 + y ^ 2 = (x + y) ^ 2 by linarith, Real.sqrt_sq (add_nonneg hx hy), sub_self]
  constructor
  · intro hstat
    have hstrict_neg : ∀ x y : ℝ, fischerBurmeister x y ≠ 0 →
        0 < x ^ 2 + y ^ 2 ∧
        x / Real.sqrt (x ^ 2 + y ^ 2) - 1 < 0 ∧
        y / Real.sqrt (x ^ 2 + y ^ 2) - 1 < 0 := fun x y hφ ↦ by
      have hxy : 0 < x ^ 2 + y ^ 2 := by
        by_contra hc; push Not at hc
        have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact hφ (by simp [fischerBurmeister, hx0, hy0])
      have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
      have hcoord : ∀ p q : ℝ, p ^ 2 + q ^ 2 = x ^ 2 + y ^ 2 →
          fischerBurmeister p q ≠ 0 → p / Real.sqrt (x ^ 2 + y ^ 2) - 1 < 0 :=
        fun p q hsum hφ' ↦ by
          have hp_le : p ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
            calc p ≤ |p| := le_abs_self _
              _ = Real.sqrt (p ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg q])
          have hdiv_le : p / Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 := (div_le_one hr).mpr hp_le
          refine lt_of_le_of_ne (sub_nonpos.mpr hdiv_le) fun heq0 ↦ hφ' ?_
          have hp_eq : p = Real.sqrt (x ^ 2 + y ^ 2) :=
            (div_eq_one_iff_eq hr.ne').mp (sub_eq_zero.mp heq0)
          have hq0 : q = 0 := by
            have hsq := Real.sq_sqrt hxy.le
            nlinarith [sq_nonneg q]
          exact (hφ_iff p q).mpr ⟨hp_eq.symm ▸ hr.le, hq0.symm ▸ le_rfl, by simp [hq0]⟩
      refine ⟨hxy, hcoord x y rfl hφ, ?_⟩
      exact hcoord y x (by ring) (by rwa [fischerBurmeister_symm])
    have hv_zero : v = 0 := by
      by_contra hvne
      obtain ⟨i, hvi, hge⟩ := hP0 v hvne
      have hφi : fischerBurmeister (a i) (b i) ≠ 0 := by
        intro hφ0
        apply hvi; dsimp only [v]; split_ifs <;> simp [hφ0]
      have hnot0 : ¬(a i = 0 ∧ b i = 0) := by
        intro h0; exact hφi (by simp [fischerBurmeister, h0])
      obtain ⟨_, ha_lt, hb_lt⟩ := hstrict_neg (a i) (b i) hφi
      have hprod_pos : 0 < u i * v i := by
        dsimp only [u, v]
        rw [ite_eq_right hnot0, ite_eq_right hnot0]
        have hm := mul_pos_of_neg_of_neg ha_lt hb_lt
        have hf2 : 0 < (fischerBurmeister (a i) (b i)) ^ 2 := sq_pos_of_ne_zero hφi
        nlinarith
      have hstat_i : u i + (Mᵀ *ᵥ v) i = 0 := congrFun hstat i
      have hneg : v i * (Mᵀ *ᵥ v) i = -(u i * v i) := by
        rw [show (Mᵀ *ᵥ v) i = -u i by linarith]; ring
      linarith
    have hφ_all : ∀ i, fischerBurmeister (a i) (b i) = 0 := fun i ↦ by
      by_contra hφi
      have hnot0 : ¬(a i = 0 ∧ b i = 0) := fun h0 ↦ hφi (by simp [fischerBurmeister, h0])
      obtain ⟨_, _, hb_lt⟩ := hstrict_neg (a i) (b i) hφi
      have hvi : v i = 0 := congrFun hv_zero i
      dsimp only [v] at hvi
      rw [ite_eq_right hnot0] at hvi
      rcases mul_eq_zero.mp hvi with h1 | h2
      · exact hφi h1
      · linarith
    exact ⟨fun i ↦ ((hφ_iff _ _).mp (hφ_all i)).1,
           fun i ↦ ((hφ_iff _ _).mp (hφ_all i)).2.1,
           fun i ↦ ((hφ_iff _ _).mp (hφ_all i)).2.2⟩
  · rintro ⟨ha, hb, hmul⟩
    ext i
    have hφ : fischerBurmeister (a i) (b i) = 0 := (hφ_iff _ _).mpr ⟨ha i, hb i, hmul i⟩
    have hu : u i = 0 := by dsimp only [u]; split_ifs <;> simp [hφ]
    have hv : ∀ j, v j = 0 := fun j ↦ by
      have hφj : fischerBurmeister (a j) (b j) = 0 := (hφ_iff _ _).mpr ⟨ha j, hb j, hmul j⟩
      dsimp only [v]; split_ifs <;> simp [hφj]
    have hmv : (Mᵀ *ᵥ v) i = 0 := by simp [Matrix.mulVec, dotProduct, hv]
    change u i + (Mᵀ *ᵥ v) i = 0
    rw [hu, hmv, add_zero]

end FischerBurmeister

/-! ### Part 4: Hilbert-space strongly monotone MCP & Schur-complement reduction -/

section HilbertMCP

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Existence, uniqueness, and Schur-complement reduction of strongly monotone MCPs on arbitrary
real Hilbert spaces (`7.09`, [facchinei2004]).**
1. For any closed pointed cone `K ⊆ H₂`, any hemicontinuous `μ`-strongly monotone operator
   `(F₁, F₂)` on `H₁ × H₂` admits a unique solution to `IsMixedCP K F₁ F₂`.
2. For any affine equality block `F₁(x, y) = A x + B y + b₁` with invertible continuous linear
   operator `A : H₁ ≃L[ℝ] H₁`, `(x, y)` solves `IsMixedCP K` iff `x = -A⁻¹ (B y + b₁)` and `y`
   solves the reduced cone NCP on `K ⊆ H₂` with Schur-complement operator
   `y ↦ F₂ (-A⁻¹ (B y + b₁), y)`.
This differs from [facchinei2004] by holding on arbitrary complete real Hilbert spaces `H₁, H₂`
without finite-dimensionality. -/
@[main_result, cite facchinei2004 "Section 1.5, MCP existence and Schur complement"
  (relation := adapted)]
theorem mcp_existence_uniqueness_schur_hilbert (K : PointedCone ℝ H₂)
    (hK_closed : IsClosed (K : Set H₂))
    {F₁ : H₁ × H₂ → StrongDual ℝ H₁} {F₂ : H₁ × H₂ → StrongDual ℝ H₂} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : IsStronglyMonotoneOn μ (fun w ↦ prodDual (F₁ w) (F₂ w))
      (Set.univ ×ˢ (K : Set H₂)))
    (hh : IsHemicontinuousOn (fun w ↦ prodDual (F₁ w) (F₂ w)) (Set.univ ×ˢ (K : Set H₂))) :
    (∃! z : H₁ × H₂, IsMixedCP K F₁ F₂ z) ∧
    (∀ (A : H₁ ≃L[ℝ] H₁) (B : H₂ →L[ℝ] H₁) (b₁ : H₁) (G₂ : H₁ × H₂ → StrongDual ℝ H₂)
        (z : H₁ × H₂),
      IsMixedCP K (fun w ↦ innerSL ℝ (A w.1 + B w.2 + b₁)) G₂ z ↔
        z.1 = -A.symm (B z.2 + b₁) ∧
        IsVISolution (fun y ↦ G₂ (-A.symm (B y + b₁), y)) (K : Set H₂) z.2) := by
  constructor
  · let e : WithLp 2 (H₁ × H₂) ≃L[ℝ] H₁ × H₂ := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
    let S : Set (H₁ × H₂) := Set.univ ×ˢ (K : Set H₂)
    let S' : Set (WithLp 2 (H₁ × H₂)) := e ⁻¹' S
    let F : H₁ × H₂ → StrongDual ℝ (H₁ × H₂) := fun w ↦ prodDual (F₁ w) (F₂ w)
    let G : WithLp 2 (H₁ × H₂) → StrongDual ℝ (WithLp 2 (H₁ × H₂)) :=
      fun p ↦ (F (e p)).comp e.toContinuousLinearMap
    have hconv : Convex ℝ S' := (Convex.prod convex_univ K.convex).linear_preimage e.toLinearMap
    have hcl : IsClosed S' := (isClosed_univ.prod hK_closed).preimage e.continuous
    have hne : S'.Nonempty := ⟨0, Set.mem_univ _, K.zero_mem⟩
    have hstrong' : IsStronglyMonotoneOn (μ / 2) G S' := by
      intro p hp q hq
      have hsq_le : ‖p - q‖ ^ 2 ≤ 2 * ‖e p - e q‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have h1 : ‖(p - q).fst‖ ≤ ‖e p - e q‖ := norm_fst_le (e p - e q)
        have h2 : ‖(p - q).snd‖ ≤ ‖e p - e q‖ := norm_snd_le (e p - e q)
        have hs1 : ‖(p - q).fst‖ ^ 2 ≤ ‖e p - e q‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hs2 : ‖(p - q).snd‖ ^ 2 ≤ ‖e p - e q‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      have hsm := hstrong hp hq
      have hval : (G p - G q) (p - q) = (F (e p) - F (e q)) (e p - e q) := by
        simp [G, map_sub]
      rw [hval]
      have hsm' : μ * ‖e p - e q‖ ^ 2 ≤ (F (e p) - F (e q)) (e p - e q) := hsm
      nlinarith
    have hh' : IsHemicontinuousOn G S' := by
      intro p hp q hq
      have hlin := hh hp hq
      have heq : (fun t : ℝ ↦ G (p + t • (q - p)) (q - p)) =
          fun t : ℝ ↦ F (e p + t • (e q - e p)) (e q - e p) := by
        ext t; simp [G, map_add, map_smul, map_sub]
      rw [heq]; exact hlin
    obtain ⟨p, hp, huniq⟩ := existsUnique_isVISolution_of_isStronglyMonotoneOn hconv hcl hne
      (half_pos hμ) hstrong' hh'
    have hz : IsVISolution F S (e p) := by
      refine ⟨hp.1, fun w hw ↦ ?_⟩
      have h := hp.2 (y := e.symm w) (by simpa [S'] using hw)
      simpa [G, map_sub] using h
    refine ⟨e p, (mixed_cp_iff_product_cone_vi K F₁ F₂ (e p)).mpr hz, fun w hw ↦ ?_⟩
    have hvi_w := (mixed_cp_iff_product_cone_vi K F₁ F₂ w).mp hw
    have hvi_p' : IsVISolution G S' (e.symm w) := by
      refine ⟨show e (e.symm w) ∈ S by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using hvi_w.1, fun r hr ↦ ?_⟩
      have h := hvi_w.2 (y := e r) hr
      have hG : G (e.symm w) (r - e.symm w) = F w (e r - w) := by
        simp [G, map_sub]
      rw [hG]; exact h
    have heq := huniq (e.symm w) hvi_p'
    simpa using congrArg e heq
  · intro A B b₁ G₂ z
    constructor
    · rintro ⟨h1, h2, hdual, hz⟩
      have hzero : A z.1 + B z.2 + b₁ = 0 := by
        have := congrArg (fun φ : StrongDual ℝ H₁ ↦ φ (A z.1 + B z.2 + b₁)) h1
        rw [innerSL_apply_apply, _root_.zero_apply, real_inner_self_eq_norm_sq] at this
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hx : z.1 = -A.symm (B z.2 + b₁) := by
        have : A z.1 = -(B z.2 + b₁) := eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at hzero)
        rw [← A.symm_apply_apply z.1, this, map_neg]
      refine ⟨hx, (coneVI_iff_complementarity K).mpr ⟨h2, ?_, ?_⟩⟩
      · have heq : (-A.symm (B z.2 + b₁), z.2) = z := Prod.ext hx.symm rfl
        rwa [heq]
      · have heq : (-A.symm (B z.2 + b₁), z.2) = z := Prod.ext hx.symm rfl
        rwa [heq]
    · rintro ⟨hx, hvi⟩
      have hzero : A z.1 + B z.2 + b₁ = 0 := by
        rw [hx, map_neg, A.apply_symm_apply]; abel
      have h1 : innerSL ℝ (A z.1 + B z.2 + b₁) = 0 := by
        ext u; simp [hzero]
      have heq : (-A.symm (B z.2 + b₁), z.2) = z := Prod.ext hx.symm rfl
      have hc := (coneVI_iff_complementarity K).mp hvi
      rw [heq] at hc
      exact ⟨h1, hc.1, hc.2.1, hc.2.2⟩

end HilbertMCP

end OptimizationDynamics.VI
