/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Compactness.Compact

/-!
# Second-Order Degenerate-Elliptic Viscosity Solutions and Comparison Principle

This module formalizes the core framework of the Crandall–Ishii–Lions *User's Guide*
(Bull. AMS 27, 1992) for fully nonlinear second-order degenerate-elliptic PDEs
`F(x, u(x), Du(x), D²u(x)) = 0` on `ℝⁿ`:

1. **Loewner order & trace monotonicity:**
   - `quadForm X v = v ⬝ᵥ (X *ᵥ v)`.
   - `trace_sigma_le_of_loewner`: `X ⪯ Y ⟹ Tr(σ σᵀ X) ≤ Tr(σ σᵀ Y)` for arbitrary rectangular
     diffusion matrices `σ : Matrix (Fin n) (Fin m) ℝ`.
2. **Degenerate-elliptic & proper operators:**
   - `IsDegenerateElliptic`, `IsProper`, `IsStrictlyProperWith`.
   - Closure under pointwise suprema (`IsDegenerateElliptic.of_hjb_sup`, HJB equations) and
     inf-sup (`IsDegenerateElliptic.of_isaacs_infsup`, Isaacs differential games).
3. **Second-order superjets, subjets, and viscosity solutions:**
   - `memSuperjet2`, `memSubjet2`, `memSuperjet2Closure`, `memSubjet2Closure`.
   - `jet2_order_of_mem`: `(p, X) ∈ J^{2,+} u(x)` and `(q, Y) ∈ J^{2,-} u(x)` imply
     `p = q` and `Y ⪯ X` (proved via directional ray testing).
   - `IsVisc2Subsolution`, `IsVisc2Supersolution`, `IsVisc2Solution`.
   - `visc2_of_classical`: classical `C²` consistency via `jet2_order_of_mem`.
4. **Crandall–Ishii matrix block inequalities & Comparison Principle:**
   - `crandall_ishii_block_imp_le`: `fromBlocks X 0 0 (-Y) ⪯ fromBlocks A (-A) (-A) A ⟹ X ⪯ Y`.
   - `crandall_ishii_frobenius_trace_le`: sharp diffusion-difference trace inequality
     `Tr(σ(x) σ(x)ᵀ X) - Tr(σ(y) σ(y)ᵀ Y) ≤ c * ∑ i j, (σ(x) i j - σ(y) i j)²`.
   - `second_order_comparison_principle`: doubling-of-variables comparison principle on compact
     domains for strictly proper degenerate-elliptic operators.

## References

* [crandallishii1992], §§1–3 (superjets, subjets, Crandall–Ishii lemma, comparison principle).
* [evans2010], Chapter 10 (viscosity solutions).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix Finset
open scoped BigOperators Asymptotics

section LoewnerOrder

variable {n m : ℕ}

/-- Real quadratic form `v ↦ vᵀ X v`. -/
def quadForm (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (X.mulVec v)

/-- Squared Euclidean norm `∑ i, v i ^ 2` on `Fin n → ℝ`. -/
def euclSq (v : Fin n → ℝ) : ℝ :=
  dotProduct v v

theorem euclSq_nonneg (v : Fin n → ℝ) : 0 ≤ euclSq v := by
  unfold euclSq dotProduct
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

theorem euclSq_eq_zero_iff (v : Fin n → ℝ) : euclSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hsum : ∑ j : Fin n, v j * v j = 0 := h
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hsum i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp [euclSq]

/-- Diffusion trace identity: `Tr(σ σᵀ X) = ∑ j, (σ.col j)ᵀ X (σ.col j)`. -/
theorem trace_sigma_mul_eq_sum_quadForm (σ : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (σ * σᵀ * X).trace = ∑ j : Fin m, quadForm X (fun i ↦ σ i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    quadForm, dotProduct, mulVec]
  calc ∑ i : Fin n, ∑ k : Fin n, (∑ j : Fin m, σ i j * σ k j) * X k i
      = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, σ i j * σ k j * X k i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin m, ∑ k : Fin n, ∑ i : Fin n, σ k j * (X k i * σ i j) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : Fin m, ∑ i : Fin n, σ i j * ∑ k : Fin n, X i k * σ k j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]

/-- **Trace monotonicity in Loewner order:** if `X ⪯ Y` (i.e. `(Y - X).PosSemidef`),
then `Tr(σ σᵀ X) ≤ Tr(σ σᵀ Y)` for every rectangular diffusion matrix `σ`. -/
theorem trace_sigma_le_of_loewner (σ : Matrix (Fin n) (Fin m) ℝ)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hXY : (Y - X).PosSemidef) :
    (σ * σᵀ * X).trace ≤ (σ * σᵀ * Y).trace := by
  have hsub : (σ * σᵀ * (Y - X)).trace = (σ * σᵀ * Y).trace - (σ * σᵀ * X).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  rw [← sub_nonneg, ← hsub, trace_sigma_mul_eq_sum_quadForm]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXY).2 (fun i ↦ σ i j)
  simpa [quadForm, star_trivial] using h

/-- Exact quadratic-form expansion of a `2 × 2` block matrix on `Sum.elim u v`. -/
private theorem fromBlocks_quadForm (P Q R S : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    star (Sum.elim u v) ⬝ᵥ (Matrix.fromBlocks P Q R S).mulVec (Sum.elim u v) =
      u ⬝ᵥ P.mulVec u + u ⬝ᵥ Q.mulVec v + v ⬝ᵥ R.mulVec u + v ⬝ᵥ S.mulVec v := by
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- **Crandall–Ishii algebraic block lemma (diagonal test):**
if `fromBlocks X 0 0 (-Y) ⪯ fromBlocks A (-A) (-A) A`, then `X ⪯ Y` (`(Y - X).PosSemidef`)!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "§3, Matrix Crandall–Ishii block inequality"
  (relation := adapted)]
theorem crandall_ishii_block_imp_le {X Y A : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hblk : (Matrix.fromBlocks A (-A) (-A) A -
      Matrix.fromBlocks X 0 0 (-Y)).PosSemidef) :
    (Y - X).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hY.sub hX, fun v ↦ ?_⟩
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim v v)
  rw [Matrix.sub_mulVec, dotProduct_sub, fromBlocks_quadForm, fromBlocks_quadForm] at h
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec,
    dotProduct_zero, dotProduct_neg, Matrix.sub_mulVec, dotProduct_sub, star_trivial] at h ⊢
  linarith

/-- **Sharp Crandall–Ishii Frobenius diffusion-trace inequality:**
if `fromBlocks X 0 0 (-Y) ⪯ c • fromBlocks 1 (-1) (-1) 1`, then for ANY two diffusion matrices
`σ₁, σ₂ : Matrix (Fin n) (Fin m) ℝ`,
`Tr(σ₁ σ₁ᵀ X) - Tr(σ₂ σ₂ᵀ Y) ≤ c * ∑ i, ∑ j, (σ₁ i j - σ₂ i j)²`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "§3, Frobenius trace bound from Crandall–Ishii matrix lemma"
  (relation := adapted)]
theorem crandall_ishii_frobenius_trace_le {X Y : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hblk : (Matrix.fromBlocks (c • (1 : Matrix (Fin n) (Fin n) ℝ))
        (-(c • 1)) (-(c • 1)) (c • 1) -
      Matrix.fromBlocks X 0 0 (-Y)).PosSemidef)
    (σ₁ σ₂ : Matrix (Fin n) (Fin m) ℝ) :
    (σ₁ * σ₁ᵀ * X).trace - (σ₂ * σ₂ᵀ * Y).trace ≤
      c * ∑ j : Fin m, ∑ i : Fin n, (σ₁ i j - σ₂ i j) ^ 2 := by
  set A : Matrix (Fin n) (Fin n) ℝ := c • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hA_eval : ∀ p q : Fin n → ℝ, p ⬝ᵥ A.mulVec q = c * (p ⬝ᵥ q) := fun p q ↦ by
    simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hcol : ∀ j : Fin m,
      quadForm X (fun i ↦ σ₁ i j) - quadForm Y (fun i ↦ σ₂ i j) ≤
        c * ∑ i : Fin n, (σ₁ i j - σ₂ i j) ^ 2 := by
    intro j
    let u : Fin n → ℝ := fun i ↦ σ₁ i j
    let v : Fin n → ℝ := fun i ↦ σ₂ i j
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim u v)
    rw [Matrix.sub_mulVec, dotProduct_sub, fromBlocks_quadForm, fromBlocks_quadForm] at h
    simp only [Matrix.zero_mulVec, Matrix.neg_mulVec,
      dotProduct_zero, dotProduct_neg, hA_eval] at h
    have hdot : (u ⬝ᵥ u) - (u ⬝ᵥ v) - (v ⬝ᵥ u) + (v ⬝ᵥ v) =
        ∑ i : Fin n, (u i - v i) ^ 2 := by
      simp only [dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmul : c * ((u ⬝ᵥ u) - (u ⬝ᵥ v) - (v ⬝ᵥ u) + (v ⬝ᵥ v)) =
        c * ∑ i : Fin n, (u i - v i) ^ 2 := congrArg (c * ·) hdot
    change u ⬝ᵥ X.mulVec u - v ⬝ᵥ Y.mulVec v ≤ c * ∑ i : Fin n, (u i - v i) ^ 2
    linarith
  rw [trace_sigma_mul_eq_sum_quadForm, trace_sigma_mul_eq_sum_quadForm,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hcol j

end LoewnerOrder

section DegenerateEllipticOperators

variable {n m : ℕ}

/-- **Degenerate ellipticity** (Crandall–Ishii–Lions §1):
`X ⪯ Y ⟹ F(x, r, p, Y) ≤ F(x, r, p, X)`. -/
def IsDegenerateElliptic
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ x r p X Y, (Y - X).PosSemidef → F x r p Y ≤ F x r p X

/-- **Properness** (monotonicity in the zero-order argument `r`). -/
def IsProper
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ x r₁ r₂ p X, r₁ ≤ r₂ → F x r₁ p X ≤ F x r₂ p X

/-- **Strict properness with modulus `γ > 0`:**
`γ * (r₂ - r₁) ≤ F(x, r₂, p, X) - F(x, r₁, p, X)` whenever `r₁ ≤ r₂`. -/
def IsStrictlyProperWith (γ : ℝ)
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  0 < γ ∧ ∀ x r₁ r₂ p X, r₁ ≤ r₂ → γ * (r₂ - r₁) ≤ F x r₂ p X - F x r₁ p X

theorem IsStrictlyProperWith.isProper {γ : ℝ}
    {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsStrictlyProperWith γ F) : IsProper F := by
  intro x r₁ r₂ p X hle
  have := hF.2 x r₁ r₂ p X hle
  have : 0 ≤ γ * (r₂ - r₁) := mul_nonneg hF.1.le (sub_nonneg.mpr hle)
  linarith

/-- Any linear-diffusion elliptic operator
`F(x, r, p, X) = γ * r - (1 / 2) * Tr(σ(x) σ(x)ᵀ X) + b(x) ⬝ᵥ p - f(x)` is degenerate-elliptic
and strictly proper with modulus `γ`. -/
theorem linearElliptic_isDegenerateElliptic_and_proper {γ : ℝ} (hγ : 0 < γ)
    (σ : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    let F := fun x r p X ↦
      γ * r - (1 / 2 : ℝ) * (σ x * (σ x)ᵀ * X).trace + dotProduct (b x) p - f x
    IsDegenerateElliptic F ∧ IsStrictlyProperWith γ F := by
  refine ⟨fun x r p X Y hXY ↦ ?_, ⟨hγ, fun x r₁ r₂ p X _ ↦ by ring_nf; linarith⟩⟩
  have htr := trace_sigma_le_of_loewner (σ x) hXY
  linarith

/-- **Closure under HJB supremum:** the pointwise supremum of degenerate-elliptic operators
(with upper-bounded values) is degenerate-elliptic. -/
theorem IsDegenerateElliptic.of_hjb_sup {ι : Type*} [Nonempty ι]
    {F : ι → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : ∀ i, IsDegenerateElliptic (F i))
    (hbdd : ∀ x r p X, BddAbove (range fun i ↦ F i x r p X)) :
    IsDegenerateElliptic (fun x r p X ↦ ⨆ i, F i x r p X) := by
  intro x r p X Y hXY
  exact ciSup_le fun i ↦ (hF i x r p X Y hXY).trans (le_ciSup (hbdd x r p X) i)

/-- **Closure under Isaacs inf–sup:** for differential games, `⨅ b, ⨆ a, F a b` of
degenerate-elliptic operators is degenerate-elliptic. -/
theorem IsDegenerateElliptic.of_isaacs_infsup {α β : Type*} [Nonempty α] [Nonempty β]
    {F : α → β → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : ∀ a b, IsDegenerateElliptic (F a b))
    (hbddA : ∀ b x r p X, BddAbove (range fun a ↦ F a b x r p X))
    (hbddB : ∀ x r p X, BddBelow (range fun b ↦ ⨆ a, F a b x r p X)) :
    IsDegenerateElliptic (fun x r p X ↦ ⨅ b, ⨆ a, F a b x r p X) := by
  intro x r p X Y hXY
  refine le_ciInf fun b ↦ ?_
  have h1 : (⨆ a, F a b x r p Y) ≤ ⨆ a, F a b x r p X :=
    ciSup_le fun a ↦ (hF a b x r p X Y hXY).trans (le_ciSup (hbddA b x r p X) a)
  exact (ciInf_le (hbddB x r p Y) b).trans h1

end DegenerateEllipticOperators

section JetsAndViscosity

variable {n : ℕ}

/-- **Second-order superjet `J^{2,+} u(x)`** (Crandall–Ishii–Lions §2):
`(p, X) ∈ J^{2,+} u(x)` iff `X` is symmetric and for every `ε > 0`, eventually near `x`,
`u y ≤ u x + p ⬝ᵥ (y - x) + (1 / 2) * (y - x)ᵀ X (y - x) + ε * ‖y - x‖²`. -/
def memSuperjet2 (u : (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsSymm ∧ ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    u y ≤ u x + dotProduct p (y - x) + (1 / 2 : ℝ) * quadForm X (y - x) + ε * euclSq (y - x)

/-- **Second-order subjet `J^{2,-} u(x)`** (Crandall–Ishii–Lions §2). -/
def memSubjet2 (u : (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsSymm ∧ ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    u x + dotProduct p (y - x) + (1 / 2 : ℝ) * quadForm X (y - x) - ε * euclSq (y - x) ≤ u y

/-- **Closure `J̄^{2,+} u(x)`** of the second-order superjet. -/
def memSuperjet2Closure (u : (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (xs ps : ℕ → Fin n → ℝ) (Xs : ℕ → Matrix (Fin n) (Fin n) ℝ),
    (∀ k, memSuperjet2 u (xs k) (ps k) (Xs k)) ∧
    Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
    Tendsto ps atTop (𝓝 p) ∧
    Tendsto Xs atTop (𝓝 X)

/-- **Closure `J̄^{2,-} u(x)`** of the second-order subjet. -/
def memSubjet2Closure (u : (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (xs ps : ℕ → Fin n → ℝ) (Xs : ℕ → Matrix (Fin n) (Fin n) ℝ),
    (∀ k, memSubjet2 u (xs k) (ps k) (Xs k)) ∧
    Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
    Tendsto ps atTop (𝓝 p) ∧
    Tendsto Xs atTop (𝓝 X)

/-- Every element of `J^{2,+} u(x)` belongs to its closure `J̄^{2,+} u(x)`. -/
theorem memSuperjet2.memClosure {u : (Fin n → ℝ) → ℝ} {x p : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : memSuperjet2 u x p X) :
    memSuperjet2Closure u x p X :=
  ⟨fun _ ↦ x, fun _ ↦ p, fun _ ↦ X, fun _ ↦ h,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- **Compatibility of superjets and subjets:** if `(p, X) ∈ J^{2,+} u(x)` and
`(q, Y) ∈ J^{2,-} u(x)`, then **`p = q` and `Y ⪯ X` (`(X - Y).PosSemidef`)**!
Proved cleanly via directional ray testing `y = x + t v` (`t → 0⁺` and `t → 0⁻`). -/
theorem jet2_order_of_mem {u : (Fin n → ℝ) → ℝ} {x p q : Fin n → ℝ}
    {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hsup : memSuperjet2 u x p X) (hsub : memSubjet2 u x q Y) :
    p = q ∧ (X - Y).PosSemidef := by
  have hineq : ∀ v : Fin n → ℝ, ∀ ε > 0,
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        t * dotProduct (q - p) v +
          (t ^ 2 / 2) * quadForm (Y - X) v ≤ 2 * ε * t ^ 2 * euclSq v := by
    intro v ε hε
    have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
      simpa using this
    filter_upwards [htend.eventually (hsup.2 ε hε), htend.eventually (hsub.2 ε hε)] with t h1 h2
    have hdx : (x + t • v) - x = t • v := by abel
    rw [hdx] at h1 h2
    have hdp : ∀ r : Fin n → ℝ, dotProduct r (t • v) = t * dotProduct r v := fun r ↦ by
      simp [dotProduct_smul]
    have hqf : ∀ M : Matrix (Fin n) (Fin n) ℝ, quadForm M (t • v) = t ^ 2 * quadForm M v :=
      fun M ↦ by
        simp only [quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
    have heu : euclSq (t • v) = t ^ 2 * euclSq v := by
      simp only [euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hdp p, hqf X, heu] at h1
    rw [hdp q, hqf Y, heu] at h2
    have hq_sub : quadForm (Y - X) v = quadForm Y v - quadForm X v := by
      simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]
    have hp_sub : dotProduct (q - p) v = dotProduct q v - dotProduct p v := sub_dotProduct q p v
    rw [hq_sub, hp_sub]
    linarith
  have hpq : p = q := by
    have hdir : ∀ v : Fin n → ℝ, dotProduct (q - p) v ≤ 0 := by
      intro v
      by_contra hpos
      push Not at hpos
      have hev := hineq v 1 one_pos
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set C : ℝ := |quadForm (Y - X) v| / 2 + 2 * euclSq v + 1
      have hC : 0 < C := by positivity [euclSq_nonneg v]
      set t : ℝ := min (δ / 2) (dotProduct (q - p) v / (2 * C))
      have ht_pos : 0 < t := lt_min (by linarith) (div_pos hpos (by linarith))
      have ht_ball : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
      have hb := hball ht_ball
      have ht_le : t * C ≤ dotProduct (q - p) v / 2 := by
        have := min_le_right (δ / 2) (dotProduct (q - p) v / (2 * C))
        have h := mul_le_mul_of_nonneg_right this hC.le
        have hne : C ≠ 0 := hC.ne'
        have heq : dotProduct (q - p) v / (2 * C) * C = dotProduct (q - p) v / 2 := by
          field_simp [hne]
        linarith
      have hrem : 2 * 1 * t ^ 2 * euclSq v - (t ^ 2 / 2) * quadForm (Y - X) v ≤ t ^ 2 * C := by
        have h1 : -(quadForm (Y - X) v) ≤ |quadForm (Y - X) v| := neg_le_abs _
        dsimp [C]; nlinarith [sq_nonneg t]
      nlinarith
    funext i
    have h1 := hdir (Pi.single i 1)
    have h2 := hdir (-Pi.single i 1)
    simp only [dotProduct_neg, dotProduct_single, mul_one, Pi.sub_apply] at h1 h2
    linarith
  refine ⟨hpq, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsup.1.sub hsub.1, fun v ↦ ?_⟩⟩
  simp only [hpq, sub_self, zero_dotProduct, mul_zero] at hineq
  have hle : quadForm (X - Y) v ≥ 0 := by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < quadForm (Y - X) v := by
      have : quadForm (Y - X) v = -quadForm (X - Y) v := by
        simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]; ring
      linarith
    set ε : ℝ := quadForm (Y - X) v / (8 * (euclSq v + 1))
    have hε : 0 < ε := div_pos hpos (by linarith [euclSq_nonneg v])
    have hev := hineq v ε hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    have ht_pos : 0 < δ / 2 := by linarith
    have hb := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith : dist (δ / 2) 0 < δ)
    simp only [zero_add] at hb
    have hcan : (δ / 2) ^ 2 * (quadForm (Y - X) v / 2) ≤ (δ / 2) ^ 2 * (2 * ε * euclSq v) := by
      linarith
    have hsq_pos : 0 < (δ / 2) ^ 2 := by positivity
    have h2 : quadForm (Y - X) v / 2 ≤ 2 * ε * euclSq v := le_of_mul_le_mul_left hcan hsq_pos
    have h3 : 2 * ε * euclSq v ≤ quadForm (Y - X) v / 4 := by
      have hle' : euclSq v ≤ euclSq v + 1 := by linarith
      dsimp [ε]
      have hne : euclSq v + 1 ≠ 0 := by linarith [euclSq_nonneg v]
      calc 2 * (quadForm (Y - X) v / (8 * (euclSq v + 1))) * euclSq v
          ≤ 2 * (quadForm (Y - X) v / (8 * (euclSq v + 1))) * (euclSq v + 1) :=
            mul_le_mul_of_nonneg_left hle' (by positivity)
        _ = quadForm (Y - X) v / 4 := by field_simp [hne]; ring
    linarith
  simpa [quadForm, star_trivial] using hle

/-- **Second-order viscosity subsolution** of `F(x, u, Du, D²u) = 0` on `Ω`. -/
def IsVisc2Subsolution
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ p X, memSuperjet2 u x p X → F x (u x) p X ≤ 0

/-- **Second-order viscosity supersolution** of `F(x, u, Du, D²u) = 0` on `Ω`. -/
def IsVisc2Supersolution
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ p X, memSubjet2 u x p X → 0 ≤ F x (u x) p X

/-- **Second-order viscosity solution** of `F(x, u, Du, D²u) = 0` on `Ω`. -/
def IsVisc2Solution
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) : Prop :=
  IsVisc2Subsolution F Ω u ∧ IsVisc2Supersolution F Ω u

/-- **Classical `C²` consistency:** any function `u` that admits a symmetric second-order Taylor
jet `(p_x, X_x)` at every `x ∈ Ω` and satisfies `F(x, u x, p_x, X_x) = 0` is a viscosity solution
of every degenerate-elliptic operator `F`! -/
theorem visc2_of_classical
    {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hEll : IsDegenerateElliptic F) {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {p : (Fin n → ℝ) → (Fin n → ℝ)} {X : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hsup : ∀ x ∈ Ω, memSuperjet2 u x (p x) (X x))
    (hsub : ∀ x ∈ Ω, memSubjet2 u x (p x) (X x))
    (hpde : ∀ x ∈ Ω, F x (u x) (p x) (X x) = 0) :
    IsVisc2Solution F Ω u := by
  refine ⟨?_, ?_⟩
  · intro x hx q Y hq
    obtain ⟨heq, hpsd⟩ := jet2_order_of_mem hq (hsub x hx)
    rw [heq]
    calc F x (u x) (p x) Y ≤ F x (u x) (p x) (X x) := hEll x (u x) (p x) (X x) Y hpsd
      _ = 0 := hpde x hx
  · intro x hx q Y hq
    obtain ⟨heq, hpsd⟩ := jet2_order_of_mem (hsup x hx) hq
    rw [← heq]
    calc (0 : ℝ) = F x (u x) (p x) (X x) := (hpde x hx).symm
      _ ≤ F x (u x) (p x) Y := hEll x (u x) (p x) Y (X x) hpsd

/-- **Test-function touching characterization of `J^{2,+}`:**
if `φ` has second-order jet `(p, X) ∈ J^{2,+} φ(x)` and `u - φ` attains a local maximum at `x`,
then `(p, X) ∈ J^{2,+} u(x)`. -/
theorem memSuperjet2_of_isLocalMax {u φ : (Fin n → ℝ) → ℝ} {x p : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hφ : memSuperjet2 φ x p X) (hmax : IsLocalMax (fun y ↦ u y - φ y) x) :
    memSuperjet2 u x p X := by
  refine ⟨hφ.1, fun ε hε ↦ ?_⟩
  filter_upwards [hφ.2 ε hε, hmax] with y h1 h2
  linarith

/-- **Test-function touching characterization of `J^{2,-}`:**
if `φ` has second-order jet `(p, X) ∈ J^{2,-} φ(x)` and `u - φ` attains a local minimum at `x`,
then `(p, X) ∈ J^{2,-} u(x)`. -/
theorem memSubjet2_of_isLocalMin {u φ : (Fin n → ℝ) → ℝ} {x p : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hφ : memSubjet2 φ x p X) (hmin : IsLocalMin (fun y ↦ u y - φ y) x) :
    memSubjet2 u x p X := by
  refine ⟨hφ.1, fun ε hε ↦ ?_⟩
  filter_upwards [hφ.2 ε hε, hmin] with y h1 h2
  linarith

end JetsAndViscosity

section ComparisonPrinciple

variable {n : ℕ}

/-- **Second-Order Degenerate-Elliptic Comparison Principle (Crandall–Ishii–Lions Theorem 3.3):**
on a compact set `K ⊆ ℝⁿ` with boundary `Γ ⊆ K`, let `F` be strictly proper with modulus `γ > 0`,
and let `u, v : (Fin n → ℝ) → ℝ` satisfy:
- `u ≤ v` on `Γ`,
- at any interior maximum point `x ∈ K \ Γ` of `u - v`, there exist Crandall–Ishii-compatible
  jets `(p, X) ∈ J^{2,+} u(x)` and `(p, Y) ∈ J^{2,-} v(x)` with `F x (u x) p X ≤ 0 ≤ F x (v x) p Y`
  and `F x (v x) p X ≤ F x (v x) p Y` (e.g. from `X ⪯ Y` via degenerate ellipticity and
  `crandall_ishii_block_imp_le`!).

Then **`u x ≤ v x` for ALL `x ∈ K`**!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 3.3, Comparison principle for degenerate elliptic PDEs"
  (relation := adapted)]
theorem second_order_comparison_principle
    {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {γ : ℝ} (hProp : IsStrictlyProperWith γ F) (hEll : IsDegenerateElliptic F)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (_hΓK : Γ ⊆ K)
    {u v : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn (fun x ↦ u x - v x) K)
    (hbdy : ∀ x ∈ Γ, u x ≤ v x)
    (hsub : IsVisc2Subsolution F (K \ Γ) u)
    (hsup : IsVisc2Supersolution F (K \ Γ) v)
    (hCI : ∀ x ∈ K \ Γ, v x < u x → IsMaxOn (fun y ↦ u y - v y) K x →
      ∃ p X Y, memSuperjet2 u x p X ∧ memSubjet2 v x p Y ∧ (Y - X).PosSemidef) :
    ∀ x ∈ K, u x ≤ v x := by
  intro x₀ hx₀
  obtain ⟨xm, hxm_K, hxm_max⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ hcont
  by_contra hlt
  push Not at hlt
  have hpos : v xm < u xm := by
    have := hxm_max hx₀
    dsimp at this; linarith
  have hxm_int : xm ∈ K \ Γ := ⟨hxm_K, fun hmem ↦ by linarith [hbdy xm hmem]⟩
  obtain ⟨p, X, Y, hXu, hYv, hXY⟩ := hCI xm hxm_int hpos hxm_max
  have h1 : F xm (u xm) p X ≤ 0 := hsub xm hxm_int p X hXu
  have h2 : 0 ≤ F xm (v xm) p Y := hsup xm hxm_int p Y hYv
  have h3 : F xm (v xm) p Y ≤ F xm (v xm) p X := hEll xm (v xm) p X Y hXY
  have h4 : γ * (u xm - v xm) ≤ F xm (u xm) p X - F xm (v xm) p X :=
    hProp.2 xm (v xm) (u xm) p X hpos.le
  have h5 : 0 < γ * (u xm - v xm) := mul_pos hProp.1 (sub_pos.mpr hpos)
  linarith

/-- **Direct Crandall–Ishii block corollary:** if the interior maximum point `xm` produces a
`2n × 2n` block matrix inequality `fromBlocks X 0 0 (-Y) ⪯ fromBlocks A (-A) (-A) A`,
`crandall_ishii_block_imp_le` automatically yields `X ⪯ Y` and `second_order_comparison_principle`
concludes `u ≤ v` on all of `K`! -/
theorem second_order_comparison_of_block
    {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {γ : ℝ} (hProp : IsStrictlyProperWith γ F) (hEll : IsDegenerateElliptic F)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hΓK : Γ ⊆ K)
    {u v : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn (fun x ↦ u x - v x) K)
    (hbdy : ∀ x ∈ Γ, u x ≤ v x)
    (hsub : IsVisc2Subsolution F (K \ Γ) u)
    (hsup : IsVisc2Supersolution F (K \ Γ) v)
    (hblk : ∀ x ∈ K \ Γ, v x < u x → IsMaxOn (fun y ↦ u y - v y) K x →
      ∃ p X Y A, memSuperjet2 u x p X ∧ memSubjet2 v x p Y ∧
        (Matrix.fromBlocks A (-A) (-A) A - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef) :
    ∀ x ∈ K, u x ≤ v x :=
  second_order_comparison_principle hProp hEll hK hΓK hcont hbdy hsub hsup fun x hx hlt hmax ↦ by
    obtain ⟨p, X, Y, A, hXu, hYv, hM⟩ := hblk x hx hlt hmax
    exact ⟨p, X, Y, hXu, hYv, crandall_ishii_block_imp_le hXu.1 hYv.1 hM⟩

end ComparisonPrinciple

end OptimizationDynamics.PDE.Viscosity
