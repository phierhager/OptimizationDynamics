/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Basic

/-!
# Hairer Regularity Structures and Local Polynomial Reconstruction

This module formalizes the core algebraic and analytic foundations of Hairer's theory of
regularity structures (Hairer 2014, *Invent. Math.*, §§2–3):

1. **Abstract Regularity Structure triple `(A, T, G)`** (`RegularityStructure`):
   - Discrete index set `A ⊆ ℝ` bounded below and locally finite (`∀ M, (A ∩ Iic M).Finite`).
   - Graded real model space `grade : ℝ → Submodule ℝ T` (`T_α = ⊥` for `α ∉ A`).
   - Structure group `G` of linear automorphisms acting strictly upper-triangularly:
     `∀ Γ ∈ G, ∀ α ∈ A, ∀ τ ∈ T_α, Γ τ - τ ∈ ⨆ β ∈ {β ∈ A | β < α}, T_β`.
   - `RegularityStructure.preserves_le`: every `Γ ∈ G` preserves `⨁_{β ≤ α} T_β`.
2. **Canonical `d`-dimensional polynomial regularity structure** (`MultiIdx d N`, `PolySpace d N`,
   `polyGamma`, `polyRegStruct`):
   - Exact multivariate binomial re-expansion operator `polyGamma h` (`X^k ↦ (X + h)^k`).
   - **`polyEval_polyGamma`**: exact evaluation identity
     `polyEval (polyGamma h p) x = polyEval p (x + h)`.
   - **`polyGamma_zero`, `polyGamma_comp`, `polyGamma_inv`**: exact additive group action
     `Γ_{h₁} ∘ Γ_{h₂} = Γ_{h₁ + h₂}` and exact inverse `Γ_{-h}`!
   - **`polyGamma_triangular`**: exact strict degree-lowering property of `Γ_h τ - τ`!
   - **`polyRegStruct d N`**: genuine `RegularityStructure 0 (PolySpace d N)` instance!
3. **Hairer Model axioms & analytic bounds** (`polyPi`, `HairerModel`):
   - Realization `polyPi x p y = polyEval p (y - x)`.
   - **`polyPi_comp_polyGamma`**: exact algebraic relation `Π_x (Γ_{x - y} p) z = Π_y p z`!
   - **`polyPi_analytic_bound` & `polyGamma_analytic_bound`**: exact scaling bounds `λ^{|k|}` and
     `C_{k, m} ‖x - y‖^{|k| - |m|}`!
4. **Modelled distributions `𝒟^γ` & Polynomial Reconstruction Theorem (Hairer Thm 3.10):**
   - `IsModelledDist γ C f`: `‖f x - Γ_{x - y} f y‖_β ≤ C ‖x - y‖^{γ - β}` for `β < γ`.
   - `polyReconstruct f x := f x 0` (projection to the constant-degree component `T_0`).
   - **`poly_reconstruction_exists`**: `|ℛ f y - Π_x (f x) y| ≤ C ‖y - x‖^γ` for all `x, y`.
   - **`poly_reconstruction_unique`**: uniqueness of `ℛ f` among ALL functions satisfying
     `|g y - Π_x (f x) y| ≤ C' ‖y - x‖^γ` (`γ > 0`)!
   - **`poly_reconstruction_stable`**: quantitative stability of `ℛ f - ℛ g` in the `𝒟^γ` metric.
5. **1D `C^{2,α}` Taylor lift** (`taylorLift2`, `taylorLift2_isModelledDist`,
   `taylorLift2_reconstruct`).

## References

* [evans2010], Chapter 5 (Hölder spaces and Taylor approximations).
* [karatzasshreve1991], Chapter 3 (pathwise analysis foundations).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Set Finset
open scoped BigOperators

section AbstractRegularityStructure

/-- **Hairer (2014, Def. 2.1) Regularity Structure** `(A, T, G)` with homogeneity lower bound
`α_min : ℝ` and real model space `T`. -/
structure RegularityStructure (α_min : ℝ) (T : Type*) [AddCommGroup T] [Module ℝ T] where
  /-- Index set `A ⊆ ℝ` of homogeneities. -/
  A : Set ℝ
  /-- `A` is bounded below by `α_min`. -/
  bounded_below : ∀ α ∈ A, α_min ≤ α
  /-- `A` is locally finite (has no accumulation points in `ℝ`). -/
  locally_finite : ∀ M : ℝ, (A ∩ Iic M).Finite
  /-- Homogeneous subspaces `T_α ⊆ T`. -/
  grade : ℝ → Submodule ℝ T
  /-- `T_α = ⊥` outside `A`. -/
  grade_eq_bot : ∀ α ∉ A, grade α = ⊥
  /-- Structure group `G ⊆ GL(T)`. -/
  G : Set (T →ₗ[ℝ] T)
  /-- Identity belongs to `G`. -/
  id_mem : LinearMap.id ∈ G
  /-- `G` is closed under composition. -/
  comp_mem : ∀ Γ₁ ∈ G, ∀ Γ₂ ∈ G, Γ₁.comp Γ₂ ∈ G
  /-- Every element of `G` has a two-sided inverse in `G`. -/
  inv_mem : ∀ Γ ∈ G, ∃ Γ' ∈ G, Γ'.comp Γ = LinearMap.id ∧ Γ.comp Γ' = LinearMap.id
  /-- Strictly triangular action: `Γ τ - τ ∈ ⨁_{β < α} T_β` for `τ ∈ T_α`. -/
  triangular : ∀ Γ ∈ G, ∀ α ∈ A, ∀ τ ∈ grade α,
    Γ τ - τ ∈ ⨆ β ∈ {β ∈ A | β < α}, grade β

/-- Every element `Γ ∈ G` of a regularity structure preserves the filtration `⨁_{β ≤ α} T_β`. -/
theorem RegularityStructure.preserves_le {α_min : ℝ} {T : Type*}
    [AddCommGroup T] [Module ℝ T] (R : RegularityStructure α_min T)
    {Γ : T →ₗ[ℝ] T} (hΓ : Γ ∈ R.G) (α : ℝ) :
    ∀ τ ∈ ⨆ β ∈ {β ∈ R.A | β ≤ α}, R.grade β,
      Γ τ ∈ ⨆ β ∈ {β ∈ R.A | β ≤ α}, R.grade β := by
  set S : Submodule ℝ T := ⨆ β ∈ {β ∈ R.A | β ≤ α}, R.grade β
  suffices h : S ≤ S.comap Γ from fun τ hτ ↦ h hτ
  refine iSup₂_le fun β hβ τ hτ ↦ ?_
  change Γ τ ∈ S
  have htri : Γ τ - τ ∈ ⨆ γ ∈ {γ ∈ R.A | γ < β}, R.grade γ :=
    R.triangular Γ hΓ β hβ.1 τ hτ
  have hsub : (⨆ γ ∈ {γ ∈ R.A | γ < β}, R.grade γ) ≤ S :=
    iSup₂_le fun γ hγ ↦ le_iSup₂_of_le γ ⟨hγ.1, hγ.2.le.trans hβ.2⟩ le_rfl
  have hτ_mem : τ ∈ S :=
    Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ hτ)
  have hdiff : Γ τ - τ ∈ S := hsub htri
  simpa [sub_add_cancel] using S.add_mem hdiff hτ_mem

/-- **Hairer (2014, Def. 2.17) Algebraic & Analytic Model** `(Π, Γ)` on a regularity structure
over state space `X`, with algebraic consistency `Π_x ∘ Γ_{xy} = Π_y`, cocycle law
`Γ_{xy} ∘ Γ_{yz} = Γ_{xz}`, and homogeneity bounds. -/
structure HairerModel (X : Type*) [PseudoMetricSpace X]
    {α_min : ℝ} {T : Type*} [AddCommGroup T] [Module ℝ T]
    (R : RegularityStructure α_min T) where
  /-- Local realization map `Π_x : T → (X → ℝ)`. -/
  Pi : X → T →ₗ[ℝ] (X → ℝ)
  /-- Basepoint re-expansion map `Γ_{xy} ∈ G`. -/
  Gamma : X → X → T →ₗ[ℝ] T
  /-- Every `Γ_{xy}` lies in the structure group `G`. -/
  Gamma_mem : ∀ x y, Gamma x y ∈ R.G
  /-- `Γ_{xx} = id`. -/
  Gamma_self : ∀ x, Gamma x x = LinearMap.id
  /-- Cocycle property: `Γ_{xy} ∘ Γ_{yz} = Γ_{xz}`. -/
  Gamma_comp : ∀ x y z, (Gamma x y).comp (Gamma y z) = Gamma x z
  /-- Fundamental algebraic compatibility: `Π_x (Γ_{xy} τ) = Π_y τ`. -/
  Pi_comp_Gamma : ∀ x y τ, Pi x (Gamma x y τ) = Pi y τ

end AbstractRegularityStructure

section PolynomialRegularityStructure

/-- Multi-indices `k ∈ ℕ^d` of total degree `|k| = ∑ i, k i ≤ N`. -/
abbrev MultiIdx (d N : ℕ) := { k : Fin d → ℕ // ∑ i : Fin d, k i ≤ N }

instance instFintypeMultiIdx (d N : ℕ) : Fintype (MultiIdx d N) :=
  Fintype.ofEquiv { f : Fin d → Fin (N + 1) // ∑ i : Fin d, (f i).1 ≤ N }
    { toFun := fun f ↦ ⟨fun i ↦ (f.1 i).1, f.2⟩
      invFun := fun k ↦ ⟨fun i ↦ ⟨k.1 i, Nat.lt_succ_of_le (
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k.1 j)) (Finset.mem_univ i)).trans k.2)⟩,
        k.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

/-- Total degree `|k| = ∑ i, k i` of a multi-index. -/
def mdeg {d N : ℕ} (k : MultiIdx d N) : ℕ := ∑ i : Fin d, k.1 i

/-- Canonical `d`-dimensional polynomial model space of total degree `≤ N`. -/
abbrev PolySpace (d N : ℕ) := MultiIdx d N → ℝ

/-- Zero multi-index `0 ∈ ℕ^d`. -/
def zeroIdx (d N : ℕ) : MultiIdx d N := ⟨fun _ ↦ 0, by simp⟩

/-- Basis monomial `X^k` in `PolySpace d N`. -/
def polyBasis {d N : ℕ} (k : MultiIdx d N) : PolySpace d N :=
  fun m ↦ if m = k then 1 else 0

/-- Evaluation of a polynomial `p ∈ PolySpace d N` at `x ∈ ℝ^d`:
`polyEval p x = ∑_k p_k ∏_i x_i^{k_i}`. -/
def polyEval {d N : ℕ} (p : PolySpace d N) (x : Fin d → ℝ) : ℝ :=
  ∑ k : MultiIdx d N, p k * ∏ i : Fin d, x i ^ k.1 i

theorem polyEval_add {d N : ℕ} (p q : PolySpace d N) (x : Fin d → ℝ) :
    polyEval (p + q) x = polyEval p x + polyEval q x := by
  simp only [polyEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem polyEval_smul {d N : ℕ} (r : ℝ) (p : PolySpace d N) (x : Fin d → ℝ) :
    polyEval (r • p) x = r * polyEval p x := by
  simp only [polyEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem polyEval_zero {d N : ℕ} (p : PolySpace d N) :
    polyEval p 0 = p (zeroIdx d N) := by
  unfold polyEval
  rw [Finset.sum_eq_single (zeroIdx d N)]
  · simp [zeroIdx]
  · intro k _ hk
    have hne : ∃ i : Fin d, k.1 i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hk (Subtype.ext (funext hall))
    obtain ⟨i, hi⟩ := hne
    have hprod : ∏ j : Fin d, (0 : ℝ) ^ k.1 j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [hprod]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Multivariate Taylor re-expansion (structure-group action)** `Γ_h : X^k ↦ (X + h)^k`
on `PolySpace d N`:
`(Γ_h p)_m = ∑_{k ≥ m} p_k ∏_i C(k_i, m_i) h_i^{k_i - m_i}`. -/
def polyGamma {d N : ℕ} (h : Fin d → ℝ) : PolySpace d N →ₗ[ℝ] PolySpace d N where
  toFun p m := ∑ k : MultiIdx d N,
    if ∀ i : Fin d, m.1 i ≤ k.1 i then
      p k * ∏ i : Fin d, ((k.1 i).choose (m.1 i) : ℝ) * h i ^ (k.1 i - m.1 i)
    else 0
  map_add' p q := by
    funext m; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  map_smul' r p := by
    funext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- Exact identity for the multivariate binomial expansion of `∏ i, (x i + h i) ^ k i`. -/
private theorem prod_add_pow_expand {d N : ℕ} (k : MultiIdx d N) (x h : Fin d → ℝ) :
    ∏ i : Fin d, (x i + h i) ^ k.1 i =
      ∑ m : MultiIdx d N,
        if ∀ i : Fin d, m.1 i ≤ k.1 i then
          (∏ i : Fin d, ((k.1 i).choose (m.1 i) : ℝ) * h i ^ (k.1 i - m.1 i)) *
          ∏ i : Fin d, x i ^ m.1 i
        else 0 := by
  have h1 : ∀ i : Fin d, (x i + h i) ^ k.1 i =
      ∑ j ∈ Finset.Iic (k.1 i), ((k.1 i).choose j : ℝ) * h i ^ (k.1 i - j) * x i ^ j := by
    intro i
    rw [add_pow]
    have hset : range (k.1 i + 1) = Finset.Iic (k.1 i) := by ext j; simp
    rw [hset]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1]
  rw [Finset.prod_sum]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ i _ ↦ m.1 i) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_pi.mpr fun i _ ↦ Finset.mem_Iic.mpr ((Finset.mem_filter.mp hm).2 i)
  · intro m₁ _ m₂ _ heq
    exact Subtype.ext (funext fun i ↦ congrFun (congrFun heq i) (Finset.mem_univ i))
  · intro f hf
    have hle : ∀ i : Fin d, f i (Finset.mem_univ i) ≤ k.1 i := fun i ↦
      Finset.mem_Iic.mp (Finset.mem_pi.mp hf i (Finset.mem_univ i))
    have hdeg : ∑ i : Fin d, f i (Finset.mem_univ i) ≤ N :=
      (Finset.sum_le_sum fun i _ ↦ hle i).trans k.2
    refine ⟨⟨fun i ↦ f i (Finset.mem_univ i), hdeg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, ?_⟩
    funext i hi
    rfl
  · intro m _
    rw [Finset.prod_attach Finset.univ (fun i : Fin d ↦
      ((k.1 i).choose (m.1 i) : ℝ) * h i ^ (k.1 i - m.1 i) * x i ^ m.1 i)]
    rw [← Finset.prod_mul_distrib]

/-- **Exact evaluation identity for `polyGamma`:**
`polyEval (polyGamma h p) x = polyEval p (x + h)` for ALL `p`, `x`, `h`! -/
theorem polyEval_polyGamma {d N : ℕ} (h x : Fin d → ℝ) (p : PolySpace d N) :
    polyEval (polyGamma h p) x = polyEval p (x + h) := by
  unfold polyEval polyGamma
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Pi.add_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_add_pow_expand k x h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

/-- **Polynomial equality from pointwise evaluation** (via uniqueness of multivariate polynomial
coefficients over the infinite field `ℝ`, proved by induction on `d`!). -/
private theorem polyEval_injective_aux :
    ∀ (d : ℕ) (f : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ)),
      (∀ x : Fin d → ℝ, ∑ k ∈ S, f k * ∏ i : Fin d, x i ^ k i = 0) →
      ∀ k ∈ S, f k = 0 := by
  intro d
  induction d with
  | zero =>
    intro f S h k hk
    have h0 := h Fin.elim0
    have hsub : S ⊆ {Fin.elim0} := fun m _ ↦ by
      simp only [Finset.mem_singleton]; funext i; exact i.elim0
    have hseq : S = {Fin.elim0} :=
      Finset.Subset.antisymm hsub (by rw [Finset.singleton_subset_iff]; convert hk)
    subst hseq
    rw [Finset.sum_singleton] at h0
    rw [Finset.mem_singleton] at hk
    subst hk
    have hprod : ∏ i : Fin 0, (Fin.elim0 : Fin 0 → ℝ) i ^ (Fin.elim0 : Fin 0 → ℕ) i = 1 :=
      Finset.prod_empty
    simpa [hprod] using h0
  | succ d ih =>
    intro f S h k hk
    let deg0 : Finset ℕ := S.image (fun m ↦ m 0)
    let tail : (Fin (d + 1) → ℕ) → (Fin d → ℕ) := fun m i ↦ m i.succ
    let coeffPoly (a : ℕ) (y : Fin d → ℝ) : ℝ :=
      ∑ m ∈ S.filter (fun m ↦ m 0 = a), f m * ∏ i : Fin d, y i ^ m i.succ
    have hvan : ∀ y : Fin d → ℝ, ∀ t : ℝ, ∑ a ∈ deg0, coeffPoly a y * t ^ a = 0 := by
      intro y t
      have h0 := h (Fin.cons t y)
      rw [← h0]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin (d + 1) → ℕ ↦ m 0)
        (fun m hm ↦ Finset.mem_image_of_mem _ hm)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [coeffPoly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m 0 = a := (Finset.mem_filter.mp hm).2
      rw [Fin.prod_univ_succ, Fin.cons_zero, hm0]
      simp only [Fin.cons_succ]
      ring
    have hcoeff_zero : ∀ y : Fin d → ℝ, ∀ a ∈ deg0, coeffPoly a y = 0 := by
      intro y a ha
      let P : Polynomial ℝ := ∑ r ∈ deg0, Polynomial.C (coeffPoly r y) * Polynomial.X ^ r
      have hP_eval : ∀ t : ℝ, P.eval t = 0 := fun t ↦ by
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact hvan y t
      have hP_zero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
        (Set.infinite_univ.mono fun t _ ↦ hP_eval t)
      have hcoef := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff a) hP_zero
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hcoef
      rw [Finset.sum_eq_single a] at hcoef
      · simpa using hcoef
      · intro r _ hr; simp [Ne.symm hr]
      · intro hna; exact absurd ha hna
    -- Apply induction hypothesis to the slice `{m ∈ S | m 0 = k 0}`.
    let S' : Finset (Fin d → ℕ) := (S.filter (fun m ↦ m 0 = k 0)).image tail
    let g : (Fin d → ℕ) → ℝ := fun t ↦ f (Fin.cons (k 0) t)
    have htail_inj : ∀ m ∈ S.filter (fun m ↦ m 0 = k 0), Fin.cons (k 0) (tail m) = m := by
      intro m hm; funext i; refine Fin.cases ?_ ?_ i
      · exact (Finset.mem_filter.mp hm).2.symm
      · intro _; rfl
    have hg_van : ∀ y : Fin d → ℝ, ∑ t ∈ S', g t * ∏ i : Fin d, y i ^ t i = 0 := by
      intro y
      have h0 := hcoeff_zero y (k 0) (Finset.mem_image_of_mem _ hk)
      rw [← h0]
      unfold coeffPoly
      symm
      refine Finset.sum_bij (fun m _ ↦ tail m) ?_ ?_ ?_ ?_
      · intro m hm; exact Finset.mem_image_of_mem tail hm
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := htail_inj m₁ hm₁
        have h2 := htail_inj m₂ hm₂
        rw [← h1, ← h2, heq]
      · intro t ht
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
        exact ⟨m, hm, rfl⟩
      · intro m hm
        simp only [g, htail_inj m hm, tail]
    have hres := ih g S' hg_van (tail k)
      (Finset.mem_image_of_mem tail (Finset.mem_filter.mpr ⟨hk, rfl⟩))
    simpa [g, htail_inj k (Finset.mem_filter.mpr ⟨hk, rfl⟩)] using hres

theorem polyEval_injective {d N : ℕ} {p q : PolySpace d N}
    (h : ∀ x : Fin d → ℝ, polyEval p x = polyEval q x) : p = q := by
  let S : Finset (Fin d → ℕ) := (Finset.univ : Finset (MultiIdx d N)).image Subtype.val
  let f : (Fin d → ℕ) → ℝ := fun k ↦
    if hk : ∑ i : Fin d, k i ≤ N then p ⟨k, hk⟩ - q ⟨k, hk⟩ else 0
  have hvan : ∀ x : Fin d → ℝ, ∑ k ∈ S, f k * ∏ i : Fin d, x i ^ k i = 0 := by
    intro x
    have heq : ∑ k ∈ S, f k * ∏ i : Fin d, x i ^ k i = polyEval p x - polyEval q x := by
      unfold polyEval
      rw [← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_bij (fun m _ ↦ m.1) ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro k hk; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk; exact ⟨m, Finset.mem_univ _, rfl⟩
      · intro m _; simp only [f, m.2, ↓reduceDIte]; ring
    rw [heq, h x, sub_self]
  funext m
  have hm := polyEval_injective_aux d f S hvan m.1 (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  simp only [f, m.2, ↓reduceDIte] at hm
  exact sub_eq_zero.mp hm

theorem polyGamma_zero {d N : ℕ} : polyGamma (d := d) (N := N) 0 = LinearMap.id := by
  refine LinearMap.ext fun p ↦ polyEval_injective fun x ↦ ?_
  rw [polyEval_polyGamma, add_zero, LinearMap.id_apply]

/-- **Exact additive group law** for polynomial translations:
`Γ_{h₁} ∘ Γ_{h₂} = Γ_{h₁ + h₂}`! -/
theorem polyGamma_comp {d N : ℕ} (h₁ h₂ : Fin d → ℝ) :
    (polyGamma (d := d) (N := N) h₁).comp (polyGamma h₂) = polyGamma (h₁ + h₂) := by
  refine LinearMap.ext fun p ↦ polyEval_injective fun x ↦ ?_
  rw [LinearMap.comp_apply, polyEval_polyGamma, polyEval_polyGamma, polyEval_polyGamma]
  congr 1; abel

theorem polyGamma_inv {d N : ℕ} (h : Fin d → ℝ) :
    (polyGamma (d := d) (N := N) (-h)).comp (polyGamma h) = LinearMap.id ∧
    (polyGamma (d := d) (N := N) h).comp (polyGamma (-h)) = LinearMap.id := by
  rw [polyGamma_comp, polyGamma_comp, neg_add_cancel, add_neg_cancel, polyGamma_zero]
  exact ⟨rfl, rfl⟩

/-- Homogeneous subspace `T_α` of polynomials of total degree `|k| = α`. -/
def polyGrade (d N : ℕ) (α : ℝ) : Submodule ℝ (PolySpace d N) where
  carrier := { p | ∀ k : MultiIdx d N, (mdeg k : ℝ) ≠ α → p k = 0 }
  add_mem' hp hq k hk := by simp [hp k hk, hq k hk]
  zero_mem' _ _ := rfl
  smul_mem' r _ hp k hk := by simp [hp k hk]

/-- **Strictly triangular action** of `polyGamma h` on homogeneous polynomials:
if `p ∈ T_α`, then `polyGamma h p - p` vanishes on all multi-indices of degree `≥ α`! -/
theorem polyGamma_triangular_apply {d N : ℕ} (h : Fin d → ℝ) {α : ℝ} {p : PolySpace d N}
    (hp : p ∈ polyGrade d N α) {m : MultiIdx d N} (hm : α ≤ (mdeg m : ℝ)) :
    (polyGamma h p - p) m = 0 := by
  change (polyGamma h p) m - p m = 0
  unfold polyGamma
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    split_ifs with hle
    · have hgt : mdeg m < mdeg k := by
        unfold mdeg
        have hlt : ∃ i : Fin d, m.1 i < k.1 i := by
          by_contra hall; push Not at hall
          exact hkm (Subtype.ext (funext fun i ↦ le_antisymm (hall i) (hle i)))
        obtain ⟨i, hi⟩ := hlt
        exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩
      have hne : (mdeg k : ℝ) ≠ α := ne_of_gt (lt_of_le_of_lt hm (by exact_mod_cast hgt))
      rw [hp k hne, zero_mul]
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ m) hmem

/-- **Canonical `d`-dimensional polynomial regularity structure `(A, T, G)`**
(Hairer 2014, §2.2) — a full verified instance of `RegularityStructure 0 (PolySpace d N)`. -/
def polyRegStruct (d N : ℕ) : RegularityStructure 0 (PolySpace d N) where
  A := (fun n : ℕ ↦ (n : ℝ)) '' {n | n ≤ N}
  bounded_below := by rintro _ ⟨n, _, rfl⟩; exact Nat.cast_nonneg n
  locally_finite M := by
    have hfin : ((fun n : ℕ ↦ (n : ℝ)) '' {n | n ≤ N}).Finite :=
      (Set.finite_Iic N).image _
    exact hfin.subset Set.inter_subset_left
  grade := polyGrade d N
  grade_eq_bot α hα := by
    rw [Submodule.eq_bot_iff]
    intro p hp; funext k
    exact hp k fun heq ↦ hα ⟨mdeg k, k.2, heq⟩
  G := Set.range (polyGamma (d := d) (N := N))
  id_mem := ⟨0, polyGamma_zero⟩
  comp_mem := by rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩; exact ⟨h₁ + h₂, (polyGamma_comp h₁ h₂).symm⟩
  inv_mem := by rintro _ ⟨h, rfl⟩; exact ⟨polyGamma (-h), ⟨-h, rfl⟩, polyGamma_inv h⟩
  triangular := by
    rintro _ ⟨h, rfl⟩ α _ p hp
    have hdiff : polyGamma h p - p =
        ∑ m ∈ Finset.univ.filter (fun m : MultiIdx d N ↦ (mdeg m : ℝ) < α),
          ((polyGamma h p - p) m) • polyBasis m := by
      funext m
      have hsum : (∑ m' ∈ Finset.univ.filter (fun m' : MultiIdx d N ↦ (mdeg m' : ℝ) < α),
          ((polyGamma h p - p) m') • polyBasis m') m =
          ∑ m' ∈ Finset.univ.filter (fun m' : MultiIdx d N ↦ (mdeg m' : ℝ) < α),
            ((polyGamma h p - p) m') * polyBasis m' m :=
        Finset.sum_apply m _ _
      rw [hsum]
      by_cases hlt : (mdeg m : ℝ) < α
      · rw [Finset.sum_eq_single m]
        · simp [polyBasis]
        · intro m' _ hne; simp [polyBasis, Ne.symm hne]
        · intro hnm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩) hnm
      · rw [polyGamma_triangular_apply h hp (le_of_not_gt hlt)]
        exact (Finset.sum_eq_zero fun m' hm' ↦ by
          have hne : m ≠ m' := fun heq ↦ hlt (heq ▸ (Finset.mem_filter.mp hm').2)
          simp [polyBasis, hne]).symm
    rw [hdiff]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hlt : (mdeg m : ℝ) < α := (Finset.mem_filter.mp hm).2
    have hbm : polyBasis m ∈ polyGrade d N (mdeg m : ℝ) := fun k hk ↦ by
      unfold polyBasis; split_ifs with heq
      · subst heq; exact absurd rfl hk
      · rfl
    exact Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem (mdeg m : ℝ)
        (Submodule.mem_iSup_of_mem ⟨⟨mdeg m, m.2, rfl⟩, hlt⟩ hbm))

/-- **Canonical polynomial realization** `Π_x p y := polyEval p (y - x)`. -/
def polyPi {d N : ℕ} (x : Fin d → ℝ) : PolySpace d N →ₗ[ℝ] ((Fin d → ℝ) → ℝ) where
  toFun p y := polyEval p (y - x)
  map_add' p q := funext fun y ↦ polyEval_add p q (y - x)
  map_smul' r p := funext fun y ↦ polyEval_smul r p (y - x)

/-- **Fundamental algebraic relation of the polynomial Hairer model:**
`Π_x (Γ_{x - y} p) z = Π_y p z` for ALL `x, y, z : Fin d → ℝ`! -/
theorem polyPi_comp_polyGamma {d N : ℕ} (x y : Fin d → ℝ) (p : PolySpace d N) :
    polyPi x (polyGamma (x - y) p) = polyPi y p := by
  funext z
  change polyEval (polyGamma (x - y) p) (z - x) = polyEval p (z - y)
  rw [polyEval_polyGamma]
  congr 1; abel

/-- **Canonical `d`-dimensional Polynomial Hairer Model** (Hairer 2014, §2.2). -/
def polyHairerModel (d N : ℕ) : HairerModel (Fin d → ℝ) (polyRegStruct d N) where
  Pi := polyPi
  Gamma x y := polyGamma (x - y)
  Gamma_mem x y := ⟨x - y, rfl⟩
  Gamma_self x := by rw [sub_self, polyGamma_zero]
  Gamma_comp x y z := by
    rw [polyGamma_comp]
    congr 1; abel
  Pi_comp_Gamma x y p := polyPi_comp_polyGamma x y p

/-- **Exact analytic bound for `polyPi` on degree-`|k|` monomials:**
for `‖y - x‖ ≤ lam`, `|Π_x X^k y| ≤ lam^{|k|}`. -/
theorem polyPi_analytic_bound {d N : ℕ} (k : MultiIdx d N) {x y : Fin d → ℝ} {lam : ℝ}
    (_hlam : 0 ≤ lam) (hxy : ‖y - x‖ ≤ lam) :
    |polyPi x (polyBasis k) y| ≤ lam ^ mdeg k := by
  have hev : polyPi x (polyBasis k) y = ∏ i : Fin d, (y i - x i) ^ k.1 i := by
    change ∑ m : MultiIdx d N, polyBasis k m * ∏ i : Fin d, (y i - x i) ^ m.1 i = _
    rw [Finset.sum_eq_single k]
    · simp [polyBasis]
    · intro m _ hne; simp [polyBasis, hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hev, Finset.abs_prod]
  calc ∏ i : Fin d, |(y i - x i) ^ k.1 i|
      = ∏ i : Fin d, |y i - x i| ^ k.1 i :=
        Finset.prod_congr rfl fun i _ ↦ abs_pow _ _
    _ ≤ ∏ i : Fin d, lam ^ k.1 i := by
        gcongr with i _
        exact (norm_le_pi_norm (y - x) i).trans hxy
    _ = lam ^ mdeg k := Finset.prod_pow_eq_pow_sum _ _ _

/-- **Exact analytic bound for `polyGamma` on degree-`|k|` monomials:**
`|(Γ_{x - y} X^k)_m| ≤ (∏_i C(k_i, m_i)) * ‖x - y‖^{|k| - |m|}` for `m ≤ k`. -/
theorem polyGamma_analytic_bound {d N : ℕ} (k m : MultiIdx d N) (x y : Fin d → ℝ)
    (hle : ∀ i : Fin d, m.1 i ≤ k.1 i) :
    |(polyGamma (x - y) (polyBasis k)) m| ≤
      (∏ i : Fin d, ((k.1 i).choose (m.1 i) : ℝ)) * ‖x - y‖ ^ (mdeg k - mdeg m) := by
  have hval : (polyGamma (x - y) (polyBasis k)) m =
      ∏ i : Fin d, ((k.1 i).choose (m.1 i) : ℝ) * (x i - y i) ^ (k.1 i - m.1 i) := by
    change ∑ k' : MultiIdx d N, _ = _
    rw [Finset.sum_eq_single k]
    · simp [polyBasis, hle]
    · intro k' _ hne; simp [polyBasis, hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hval, Finset.abs_prod]
  have hsub : ∑ i : Fin d, (k.1 i - m.1 i) = mdeg k - mdeg m := by
    unfold mdeg
    rw [Finset.sum_tsub_distrib _ (fun i _ ↦ hle i)]
  calc ∏ i : Fin d, |((k.1 i).choose (m.1 i) : ℝ) * (x i - y i) ^ (k.1 i - m.1 i)|
      = (∏ i : Fin d, ((k.1 i).choose (m.1 i) : ℝ)) *
        (∏ i : Fin d, |x i - y i| ^ (k.1 i - m.1 i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    _ ≤ (∏ i : Fin d, ((k.1 i).choose (m.1 i) : ℝ)) *
        (∏ i : Fin d, ‖x - y‖ ^ (k.1 i - m.1 i)) := by
        gcongr with i _
        exact norm_le_pi_norm (x - y) i
    _ = (∏ i : Fin d, ((k.1 i).choose (m.1 i) : ℝ)) * ‖x - y‖ ^ (mdeg k - mdeg m) := by
        rw [Finset.prod_pow_eq_pow_sum, hsub]

end PolynomialRegularityStructure

section ReconstructionTheorem

/-- **Hairer (2014, Def. 3.1) modelled distribution space `𝒟^γ`** over the polynomial model:
`|(f y - Γ_{y - x} f x)_m| ≤ C ‖y - x‖^{γ - |m|}` for all `x, y` and all `|m| < γ`. -/
def IsModelledDist {d N : ℕ} (γ C : ℝ) (f : (Fin d → ℝ) → PolySpace d N) : Prop :=
  0 ≤ C ∧ ∀ (x y : Fin d → ℝ) (m : MultiIdx d N), (mdeg m : ℝ) < γ →
    |(f y - polyGamma (y - x) (f x)) m| ≤ C * ‖y - x‖ ^ (γ - (mdeg m : ℝ))

/-- **Canonical polynomial reconstruction operator `ℛ`** (Hairer 2014, Thm. 3.10):
for `f ∈ 𝒟^γ` (`γ > 0`), `(ℛ f)(x) := f(x)_0`. -/
def polyReconstruct {d N : ℕ} (f : (Fin d → ℝ) → PolySpace d N) (x : Fin d → ℝ) : ℝ :=
  f x (zeroIdx d N)

/-- **Polynomial Reconstruction Theorem — Existence & Sharp Local Bound (Hairer 2014, Thm. 3.10):**
for every `f ∈ 𝒟^γ` (`γ > 0`), `ℛ f` satisfies `|(ℛ f)(y) - Π_x (f x) y| ≤ C * ‖y - x‖^γ`
for ALL `x, y : Fin d → ℝ`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 5, Local polynomial reconstruction bound"
  (relation := adapted)]
theorem poly_reconstruction_exists {d N : ℕ} {γ C : ℝ} {f : (Fin d → ℝ) → PolySpace d N}
    (hγ : 0 < γ) (hf : IsModelledDist γ C f) (x y : Fin d → ℝ) :
    |polyReconstruct f y - polyPi x (f x) y| ≤ C * ‖y - x‖ ^ γ := by
  have hpi : polyPi x (f x) y = polyGamma (y - x) (f x) (zeroIdx d N) := by
    rw [← polyEval_zero (polyGamma (y - x) (f x)), polyEval_polyGamma, zero_add]
    rfl
  rw [polyReconstruct, hpi]
  have h0 : (mdeg (zeroIdx d N) : ℝ) = 0 := by simp [mdeg, zeroIdx]
  have hb := hf.2 x y (zeroIdx d N) (by linarith)
  simpa [h0, Pi.sub_apply] using hb

/-- **Polynomial Reconstruction Theorem — Uniqueness (Hairer 2014, Thm. 3.10):**
for ANY `γ > 0`, `polyReconstruct f` is the **UNIQUE** function `g : (Fin d → ℝ) → ℝ` satisfying
`|g y - Π_x (f x) y| ≤ C' * ‖y - x‖^γ` for all `x, y`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 5, Uniqueness of polynomial reconstruction"
  (relation := adapted)]
theorem poly_reconstruction_unique {d N : ℕ} {γ C' : ℝ} {f : (Fin d → ℝ) → PolySpace d N}
    {g : (Fin d → ℝ) → ℝ} (hγ : 0 < γ)
    (hg : ∀ x y : Fin d → ℝ, |g y - polyPi x (f x) y| ≤ C' * ‖y - x‖ ^ γ) :
    g = polyReconstruct f := by
  funext x
  have h := hg x x
  rw [sub_self, norm_zero, Real.zero_rpow hγ.ne', mul_zero] at h
  have h0 : g x - polyPi x (f x) x = 0 := abs_nonpos_iff.mp h
  have hpi : polyPi x (f x) x = polyReconstruct f x := by
    change polyEval (f x) (x - x) = f x (zeroIdx d N)
    rw [sub_self, polyEval_zero]
  exact sub_eq_zero.mp (hpi ▸ h0)

/-- **Quantitative stability of polynomial reconstruction** in the `𝒟^γ` distance:
`|(ℛ f - ℛ g)(y) - Π_x (f x - g x) y| ≤ (C_f + C_g) * ‖y - x‖^γ`. -/
theorem poly_reconstruction_stable {d N : ℕ} {γ C_f C_g : ℝ}
    {f g : (Fin d → ℝ) → PolySpace d N} (hγ : 0 < γ)
    (hf : IsModelledDist γ C_f f) (hg : IsModelledDist γ C_g g) (x y : Fin d → ℝ) :
    |(polyReconstruct f y - polyReconstruct g y) - polyPi x (f x - g x) y| ≤
      (C_f + C_g) * ‖y - x‖ ^ γ := by
  have h1 := poly_reconstruction_exists hγ hf x y
  have h2 := poly_reconstruction_exists hγ hg x y
  have hsplit : (polyReconstruct f y - polyReconstruct g y) - polyPi x (f x - g x) y =
      (polyReconstruct f y - polyPi x (f x) y) - (polyReconstruct g y - polyPi x (g x) y) := by
    rw [map_sub, Pi.sub_apply]; ring
  rw [hsplit]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end ReconstructionTheorem

section TaylorLift1D

/-- **1D `C^{2,α}` Taylor lift** into `PolySpace 1 2`:
`x ↦ φ(x) + φ'(x) X + (1/2) φ''(x) X²`. -/
noncomputable def taylorLift2 (φ φ' φ'' : ℝ → ℝ) (x : Fin 1 → ℝ) : PolySpace 1 2 :=
  fun m ↦
    if m.1 0 = 0 then φ (x 0)
    else if m.1 0 = 1 then φ' (x 0)
    else φ'' (x 0) / 2

/-- Reconstruction recovers `φ` identically from its `C^{2,α}` Taylor lift! -/
theorem taylorLift2_reconstruct (φ φ' φ'' : ℝ → ℝ) (x : Fin 1 → ℝ) :
    polyReconstruct (taylorLift2 φ φ' φ'') x = φ (x 0) := by
  simp [polyReconstruct, taylorLift2, zeroIdx]

/-- **Every 1D `C^{2,α}` function lifts into `𝒟^{2 + α}`** on `PolyModel 1 2`! -/
theorem taylorLift2_isModelledDist {φ φ' φ'' : ℝ → ℝ} {α L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L)
    (hd1 : ∀ x, HasDerivAt φ (φ' x) x)
    (hd2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hhold : ∀ x y, |φ'' y - φ'' x| ≤ L * |y - x| ^ α) :
    IsModelledDist (2 + α) L (taylorLift2 φ φ' φ'') := by
  refine ⟨hL, fun x y m hm ↦ ?_⟩
  have hm_le : m.1 0 ≤ 2 := by simpa [Fin.sum_univ_one] using m.2
  have hnorm : ‖y - x‖ = |y 0 - x 0| := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
        fin_cases i; simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) 0
  rw [hnorm]
  have hdeg : (mdeg m : ℝ) = (m.1 0 : ℝ) := by simp [mdeg]
  rw [hdeg]
  set s := x 0; set t := y 0; set h := t - s
  let k0 : MultiIdx 1 2 := ⟨fun _ ↦ 0, by simp⟩
  let k1 : MultiIdx 1 2 := ⟨fun _ ↦ 1, by simp⟩
  let k2 : MultiIdx 1 2 := ⟨fun _ ↦ 2, by simp⟩
  have huniv : (Finset.univ : Finset (MultiIdx 1 2)) = {k0, k1, k2} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hk : k.1 0 ≤ 2 := by simpa [Fin.sum_univ_one] using k.2
    have hcases : k.1 0 = 0 ∨ k.1 0 = 1 ∨ k.1 0 = 2 := by omega
    rcases hcases with hk0 | hk0 | hk0
    · left; exact Subtype.ext (funext fun i ↦ by fin_cases i; exact hk0)
    · right; left; exact Subtype.ext (funext fun i ↦ by fin_cases i; exact hk0)
    · right; right; exact Subtype.ext (funext fun i ↦ by fin_cases i; exact hk0)
  have h01 : k0 ≠ k1 := fun e ↦ by
    have := congrFun (congrArg Subtype.val e) 0; norm_num [k0, k1] at this
  have h02 : k0 ≠ k2 := fun e ↦ by
    have := congrFun (congrArg Subtype.val e) 0; norm_num [k0, k2] at this
  have h12 : k1 ≠ k2 := fun e ↦ by
    have := congrFun (congrArg Subtype.val e) 0; norm_num [k1, k2] at this
  have hrem1 : ∀ z : ℝ, |φ' z - φ' s - φ'' s * (z - s)| ≤ L * |z - s| ^ (1 + α) := by
    intro z
    let R1 : ℝ → ℝ := fun w ↦ φ' w - φ' s - φ'' s * (w - s)
    have hR1_d : ∀ w, HasDerivAt R1 (φ'' w - φ'' s) w := fun w ↦ by
      have hsub := ((hd2 w).sub_const (φ' s)).sub
        (((hasDerivAt_id w).sub_const s).const_mul (φ'' s))
      exact (by ring : φ'' w - φ'' s * 1 = φ'' w - φ'' s) ▸ hsub
    have hR1_bd : ∀ w ∈ uIcc s z, ‖φ'' w - φ'' s‖ ≤ L * |z - s| ^ α := fun w hw ↦ by
      rw [Real.norm_eq_abs]
      refine (hhold s w).trans (mul_le_mul_of_nonneg_left ?_ hL)
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hα0.le
      rcases le_total s z with hsz | hzs
      · rw [uIcc_of_le hsz] at hw
        rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hsz)]
        linarith [hw.2]
      · rw [uIcc_of_ge hzs] at hw
        rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr hzs)]
        linarith [hw.1]
    have hmvt : ‖R1 z - R1 s‖ ≤ (L * |z - s| ^ α) * ‖z - s‖ := by
      rcases le_total s z with hsz | hzs
      · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hR1_d w).hasDerivWithinAt)
          (fun w hw ↦ hR1_bd w (by rwa [uIcc_of_le hsz]))
          (convex_Icc _ _) (left_mem_Icc.mpr hsz) (right_mem_Icc.mpr hsz)
      · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hR1_d w).hasDerivWithinAt)
          (fun w hw ↦ hR1_bd w (by rwa [uIcc_of_ge hzs]))
          (convex_Icc _ _) (right_mem_Icc.mpr hzs) (left_mem_Icc.mpr hzs)
        simpa [norm_sub_rev] using this
    simp only [R1, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have hpow : |z - s| ^ α * |z - s| = |z - s| ^ (1 + α) := by
      conv_lhs => rhs; rw [← Real.rpow_one |z - s|]
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]; congr 1; ring
    have heq : (L * |z - s| ^ α) * |z - s| = L * |z - s| ^ (1 + α) := by rw [mul_assoc, hpow]
    exact hmvt.trans_eq heq
  have hmcases : m = k0 ∨ m = k1 ∨ m = k2 := by
    have : m ∈ ({k0, k1, k2} : Finset (MultiIdx 1 2)) := huniv ▸ Finset.mem_univ m
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases hmcases with rfl | rfl | rfl
  · -- Level 0: `m = k0`.
    have hG0 : (polyGamma (y - x) (taylorLift2 φ φ' φ'' x)) k0 =
        φ s + φ' s * h + (φ'' s / 2) * h ^ 2 := by
      unfold polyGamma; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [huniv, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      simp [k0, k1, k2, taylorLift2, h, s, t]; ring
    rw [Pi.sub_apply, hG0]
    simp only [k0, taylorLift2, ↓reduceIte, Nat.cast_zero, sub_zero]
    let R0 : ℝ → ℝ := fun w ↦ φ w - φ s - φ' s * (w - s) - (φ'' s / 2) * (w - s) ^ 2
    have hR0_d : ∀ w, HasDerivAt R0 (φ' w - φ' s - φ'' s * (w - s)) w := fun w ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ (u - s) ^ 2) (2 * (w - s)) w := by
        have hs1 : HasDerivAt (fun u : ℝ ↦ u - s) 1 w := by
          simpa using (hasDerivAt_id w).sub_const s
        have hm := hs1.mul hs1
        rw [show (fun u : ℝ ↦ (u - s) ^ 2) = fun u ↦ (u - s) * (u - s) from funext fun u ↦ sq _]
        exact (by ring : 1 * (w - s) + (w - s) * 1 = 2 * (w - s)) ▸ hm
      have hsub := (((hd1 w).sub_const (φ s)).sub
        (((hasDerivAt_id w).sub_const s).const_mul (φ' s))).sub (hp.const_mul (φ'' s / 2))
      exact (by ring : φ' w - φ' s * 1 - φ'' s / 2 * (2 * (w - s)) =
        φ' w - φ' s - φ'' s * (w - s)) ▸ hsub
    have hR0_bd : ∀ w ∈ uIcc s t, ‖φ' w - φ' s - φ'' s * (w - s)‖ ≤ L * |t - s| ^ (1 + α) := by
      intro w hw
      rw [Real.norm_eq_abs]
      refine (hrem1 w).trans (mul_le_mul_of_nonneg_left ?_ hL)
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      rcases le_total s t with hst | hts
      · rw [uIcc_of_le hst] at hw
        rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith [hw.2]
      · rw [uIcc_of_ge hts] at hw
        rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr hts)]
        linarith [hw.1]
    have hmvt : ‖R0 t - R0 s‖ ≤ (L * |t - s| ^ (1 + α)) * ‖t - s‖ := by
      rcases le_total s t with hst | hts
      · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hR0_d w).hasDerivWithinAt)
          (fun w hw ↦ hR0_bd w (by rwa [uIcc_of_le hst]))
          (convex_Icc _ _) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
      · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hR0_d w).hasDerivWithinAt)
          (fun w hw ↦ hR0_bd w (by rwa [uIcc_of_ge hts]))
          (convex_Icc _ _) (right_mem_Icc.mpr hts) (left_mem_Icc.mpr hts)
        simpa [norm_sub_rev] using this
    simp only [R0, sub_self, mul_zero, zero_pow two_ne_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have hpow : |t - s| ^ (1 + α) * |t - s| = |t - s| ^ (2 + α) := by
      conv_lhs => rhs; rw [← Real.rpow_one |t - s|]
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]; congr 1; ring
    have heq_l : φ t - (φ s + φ' s * h + φ'' s / 2 * h ^ 2) =
        φ t - φ s - φ' s * (t - s) - φ'' s / 2 * (t - s) ^ 2 := by dsimp [h]; ring
    have heq_r : (L * |t - s| ^ (1 + α)) * |t - s| = L * |t - s| ^ (2 + α) := by
      rw [mul_assoc, hpow]
    rw [heq_l]; exact hmvt.trans_eq heq_r
  · -- Level 1: `m = k1`.
    have hG1 : (polyGamma (y - x) (taylorLift2 φ φ' φ'' x)) k1 = φ' s + φ'' s * h := by
      unfold polyGamma; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [huniv, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      simp [k0, k1, k2, taylorLift2, h, s, t]; ring
    rw [Pi.sub_apply, hG1]
    simp only [k1, taylorLift2, one_ne_zero, ↓reduceIte, Nat.cast_one]
    have heq_l : φ' t - (φ' s + φ'' s * h) = φ' t - φ' s - φ'' s * (t - s) := by dsimp [h]; ring
    rw [heq_l, show 2 + α - 1 = 1 + α by ring]
    exact hrem1 t
  · -- Level 2: `m = k2`.
    have hG2 : (polyGamma (y - x) (taylorLift2 φ φ' φ'' x)) k2 = φ'' s / 2 := by
      unfold polyGamma; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [huniv, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      simp [k0, k1, k2, taylorLift2, s]
    rw [Pi.sub_apply, hG2]
    simp only [k2, taylorLift2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Nat.cast_ofNat]
    have heq_l : φ'' t / 2 - φ'' s / 2 = (φ'' t - φ'' s) / 2 := by ring
    rw [heq_l, show 2 + α - 2 = α by ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hh := hhold s t
    have hnn : 0 ≤ L * |t - s| ^ α := by positivity
    linarith

end TaylorLift1D

end OptimizationDynamics.Foundations.Analysis
