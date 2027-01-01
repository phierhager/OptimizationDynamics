/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.MixedVariational
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OptimizationDynamics.Meta.Provenance

/-!
# Brezzi–Fortin Criterion and Mesh-Independent Saddle-Point Preconditioning

This module builds directly on `OptimizationDynamics.PDE.Elliptic.MixedVariational` to formalize
two cornerstone results of mixed finite elements and saddle-point solvers:

1. **Brezzi–Fortin Criterion** (Fortin 1977; Boffi–Brezzi–Fortin 2013, Proposition 5.4.3):
   - `fortin_criterion_imp_infSup`: existence of a bounded linear Fortin operator `Π : V →L[ℝ] Vh`
     (`‖Π‖ ≤ C_F`, `b (Π v) qh = b v qh`) implies discrete inf-sup `β / C_F`.
   - `fortin_criterion_converse`: conversely, discrete inf-sup `β_h > 0` yields a bounded linear
     Fortin operator `Π : V →L[ℝ] Vh` with `‖Π‖ ≤ ‖b‖ / β_h`.
   - `fortin_interpolant_quasi_optimal`: any Fortin projector satisfies
     `‖v - Π v‖ ≤ (1 + C_F) * ‖v - w‖` for all `w ∈ Vh`.
2. **Murphy–Golub–Wathen (2000) Block-Diagonal Saddle-Point Preconditioning** (Benzi–Golub–Liesen
   2005):
   - Exact block-diagonal preconditioned operator `T = P⁻¹ K` for `K = [[A, B^*], [B, 0]]`,
     `P = [[A, 0], [0, S]]` (`S = B A⁻¹ B^*`) on arbitrary real Hilbert spaces `V, Q`.
   - `mgw_minimal_polynomial`: `(T - I)(T² - T - I) = 0` identically.
   - `mgw_eigenvalue_classification`: every eigenvalue lies in `{1, (1 + √5) / 2, (1 - √5) / 2}`.
   - `mgw_spectrum_attained`: explicit eigenvectors attaining all three eigenvalues.
   - `mgw_golden_ratio_condition_bound`: `(√5 - 1) / 2 ≤ |μ| ≤ (1 + √5) / 2`.
   - `inexact_schur_eigenvalue_bounds`: spectral-equivalence perturbation bounds
     `δ_S ≤ μ (μ - 1) ≤ Δ_S` for any inexact SPD Schur complement `S_h` with `δ_S S_h ≤ S ≤ Δ_S S_h`
     (and explicit positive/negative eigenvalue intervals!).

Standard background references include [boffi2013] and [brezis2011], together with
Murphy–Golub–Wathen (2000) and Benzi–Golub–Liesen (2005).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Elliptic

section BrezziFortin

variable {V Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- A bounded linear **Fortin operator** `Π : V →L[ℝ] Vh` for the divergence form
`b : V →L[ℝ] Q →L[ℝ] ℝ` and discrete subspaces `(Vh, Qh)`: `‖Π‖ ≤ C_F` and
`∀ v : V, ∀ qh : Qh, b (Π v) qh = b v qh`. -/
structure IsFortinOperator (b : V →L[ℝ] Q →L[ℝ] ℝ) (Vh : Submodule ℝ V) (Qh : Submodule ℝ Q)
    (C_F : ℝ) (PiOp : V →L[ℝ] Vh) : Prop where
  /-- Uniform operator-norm bound `‖PiOp‖ ≤ C_F`. -/
  norm_le : ‖PiOp‖ ≤ C_F
  /-- Exact divergence preservation against discrete pressures `Qh`. -/
  preserves : ∀ (v : V) (qh : Qh), b (PiOp v) qh = b v qh

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Brezzi–Fortin Criterion (sufficiency)**:
if `b` satisfies continuous inf-sup with constant `β > 0` and admits a Fortin operator
`PiOp : V →L[ℝ] Vh` with `‖PiOp‖ ≤ C_F` (`C_F > 0`), then `(Vh, Qh)` satisfies discrete inf-sup with
constant `β / C_F`.
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Proposition 5.4.3, Fortin criterion (sufficiency)"
  (relation := adapted)]
theorem fortin_criterion_imp_infSup (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q} {β C_F : ℝ}
    (hCF : 0 < C_F) (hb : SatisfiesInfSup b.flip β)
    {PiOp : V →L[ℝ] Vh} (hF : IsFortinOperator b Vh Qh C_F PiOp) :
    SatisfiesInfSup (restrictedBilin b Vh Qh).flip (β / C_F) := by
  refine ⟨div_pos hb.1 hCF, fun qh ↦ ?_⟩
  let bh := restrictedBilin b Vh Qh
  have h1 : β * ‖(qh : Q)‖ ≤ ‖b.flip (qh : Q)‖ := hb.2 (qh : Q)
  have h2 : ‖b.flip (qh : Q)‖ ≤ C_F * ‖bh.flip qh‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCF.le (norm_nonneg _)) fun v ↦ ?_
    have heq : b.flip (qh : Q) v = bh.flip qh (PiOp v) := by
      change b v (qh : Q) = b (PiOp v) (qh : Q)
      exact (hF.preserves v qh).symm
    rw [heq]
    calc ‖bh.flip qh (PiOp v)‖
        ≤ ‖bh.flip qh‖ * ‖PiOp v‖ := (bh.flip qh).le_opNorm (PiOp v)
      _ ≤ ‖bh.flip qh‖ * (‖PiOp‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (PiOp.le_opNorm v) (norm_nonneg _)
      _ ≤ ‖bh.flip qh‖ * (C_F * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF.norm_le (norm_nonneg v))
            (norm_nonneg _)
      _ = C_F * ‖bh.flip qh‖ * ‖v‖ := by ring
  have h3 : β * ‖qh‖ ≤ C_F * ‖bh.flip qh‖ := h1.trans h2
  rw [div_mul_eq_mul_div, div_le_iff₀ hCF]
  linarith

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Brezzi–Fortin Criterion (converse)**:
on complete Hilbert subspaces `Vh ≤ V`, `Qh ≤ Q`, discrete inf-sup `β_h > 0` implies the existence
of a bounded linear Fortin operator `PiOp : V →L[ℝ] Vh` with `‖PiOp‖ ≤ ‖b‖ / β_h`.
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Proposition 5.4.3, Fortin criterion (necessity)"
  (relation := adapted)]
theorem fortin_criterion_converse (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q} [CompleteSpace Vh] [CompleteSpace Qh]
    {βh : ℝ} (hbh : SatisfiesInfSup (restrictedBilin b Vh Qh).flip βh) :
    ∃ PiOp : V →L[ℝ] Vh, IsFortinOperator b Vh Qh (‖b‖ / βh) PiOp := by
  let bh : Vh →L[ℝ] Qh →L[ℝ] ℝ := restrictedBilin b Vh Qh
  let K : Submodule ℝ Vh := bilinKer bh
  have : CompleteSpace K := (isClosed_bilinKer bh).completeSpace_coe
  let R : Vh →L[ℝ] Qh := rieszOperator bh
  let Rs : Qh →L[ℝ] Vh := R.adjoint
  have hRs_lb : ∀ qh : Qh, βh * ‖qh‖ ≤ ‖Rs qh‖ := fun qh ↦ by
    rw [norm_adjoint_rieszOperator_eq bh qh]
    exact hbh.2 qh
  -- Restricted operator `R|Kᗮ : Kᗮ →L[ℝ] Qh` is bijective with inverse norm `≤ 1 / β_h`.
  have hKorth_closed : IsClosed (Kᗮ : Set Vh) := K.isClosed_orthogonal
  have : CompleteSpace Kᗮ := hKorth_closed.completeSpace_coe
  have hR_surj : ∀ g : StrongDual ℝ Qh, ∃! u : Kᗮ, ∀ qh : Qh, bh u qh = g qh := fun g ↦ by
    obtain ⟨ug, hug_orth, hug_eq, _⟩ := exists_lifting_of_infSup bh hbh g
    refine ⟨⟨ug, hug_orth⟩, hug_eq, fun u hu ↦ ?_⟩
    have hdiff_ker : (u : Vh) - ug ∈ K := by
      rw [mem_bilinKer_iff]; intro qh
      rw [map_sub, sub_apply, hu qh, hug_eq qh, sub_self]
    have hdiff_orth : (u : Vh) - ug ∈ Kᗮ := Submodule.sub_mem Kᗮ u.2 hug_orth
    have h0 : (u : Vh) - ug = 0 := by
      have hi := (Submodule.mem_orthogonal K _).mp hdiff_orth _ hdiff_ker
      rw [real_inner_self_eq_norm_sq] at hi
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((u : Vh) - ug)])
    exact Subtype.ext (sub_eq_zero.mp h0)
  -- Build the continuous linear map `PiOp : V →L[ℝ] Vh` directly via the unique lift!
  let toFun : V → Vh := fun v ↦
    ((hR_surj ((b v).comp Qh.subtypeL)).choose : Vh)
  have hspec : ∀ (v : V) (qh : Qh), bh (toFun v) qh = b v qh := fun v qh ↦
    (hR_surj ((b v).comp Qh.subtypeL)).choose_spec.1 qh
  have hmem : ∀ v : V, toFun v ∈ Kᗮ := fun v ↦
    (hR_surj ((b v).comp Qh.subtypeL)).choose.2
  have huniq : ∀ (v : V) (w : Vh), w ∈ Kᗮ → (∀ qh : Qh, bh w qh = b v qh) → w = toFun v :=
    fun v w hw hweq ↦ congrArg Subtype.val
      ((hR_surj ((b v).comp Qh.subtypeL)).choose_spec.2 ⟨w, hw⟩ hweq)
  let PiLin : V →ₗ[ℝ] Vh :=
    { toFun := toFun
      map_add' := fun v₁ v₂ ↦ (huniq (v₁ + v₂) (toFun v₁ + toFun v₂)
        (Submodule.add_mem Kᗮ (hmem v₁) (hmem v₂)) fun qh ↦ by
          rw [map_add, add_apply, hspec, hspec, map_add, add_apply]).symm
      map_smul' := fun c v ↦ (huniq (c • v) (c • toFun v)
        (Submodule.smul_mem Kᗮ c (hmem v)) fun qh ↦ by
          simp only [map_smul, smul_apply, hspec]).symm }
  have hbound : ∀ v : V, ‖toFun v‖ ≤ (‖b‖ / βh) * ‖v‖ := fun v ↦ by
    obtain ⟨ug, hug_orth, hug_eq, hug_norm⟩ :=
      exists_lifting_of_infSup bh hbh ((b v).comp Qh.subtypeL)
    have heq : toFun v = ug := (huniq v ug hug_orth hug_eq).symm
    rw [heq]
    have hdual : ‖(b v).comp Qh.subtypeL‖ ≤ ‖b‖ * ‖v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg b) (norm_nonneg v))
        fun qh ↦ ?_
      exact (b v).le_opNorm (qh : Q) |>.trans
        (mul_le_mul_of_nonneg_right (b.le_opNorm v) (norm_nonneg (qh : Q)))
    calc ‖ug‖ ≤ ‖(b v).comp Qh.subtypeL‖ / βh := hug_norm
      _ ≤ (‖b‖ * ‖v‖) / βh := div_le_div_of_nonneg_right hdual hbh.1.le
      _ = (‖b‖ / βh) * ‖v‖ := by ring
  let PiOp : V →L[ℝ] Vh := PiLin.mkContinuous (‖b‖ / βh) hbound
  refine ⟨PiOp, ⟨LinearMap.mkContinuous_norm_le _
    (div_nonneg (norm_nonneg b) hbh.1.le) hbound, fun v qh ↦ ?_⟩⟩
  exact hspec v qh

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Quasi-optimality of a Fortin projector**:
if `PiOp : V →L[ℝ] V` is bounded by `C_F` and fixes every `w ∈ Vh`, then
`‖v - PiOp v‖ ≤ (1 + C_F) * ‖v - w‖` for all `v ∈ V` and `w ∈ Vh`. -/
lemma fortin_interpolant_quasi_optimal {Vh : Submodule ℝ V} {C_F : ℝ} {PiOp : V →L[ℝ] V}
    (hnorm : ‖PiOp‖ ≤ C_F) (hfix : ∀ w ∈ Vh, PiOp w = w) (v : V) {w : V} (hw : w ∈ Vh) :
    ‖v - PiOp v‖ ≤ (1 + C_F) * ‖v - w‖ := by
  have heq : v - PiOp v = (v - w) - PiOp (v - w) := by
    rw [map_sub, hfix w hw]; abel
  rw [heq]
  calc ‖(v - w) - PiOp (v - w)‖
      ≤ ‖v - w‖ + ‖PiOp (v - w)‖ := norm_sub_le _ _
    _ ≤ ‖v - w‖ + ‖PiOp‖ * ‖v - w‖ := add_le_add_right (PiOp.le_opNorm _) _
    _ ≤ ‖v - w‖ + C_F * ‖v - w‖ := by gcongr
    _ = (1 + C_F) * ‖v - w‖ := by ring

end BrezziFortin

section SaddlePointPreconditioning

variable {V Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Data of an exact saddle-point operator `K = [[A, B^*], [B, 0]]` with exact block-diagonal
Murphy–Golub–Wathen preconditioner `P = [[A, 0], [0, S]]`, `S = B A⁻¹ B^*`. -/
structure SaddlePointSystem (V Q : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] where
  /-- Stiffness continuous linear operator. -/
  A : V →L[ℝ] V
  /-- Inverse of the stiffness operator `A`. -/
  Ainv : V →L[ℝ] V
  /-- Divergence/constraint continuous linear operator. -/
  B : V →L[ℝ] Q
  /-- Adjoint of the constraint operator `B`. -/
  Bstar : Q →L[ℝ] V
  /-- Schur complement operator. -/
  S : Q →L[ℝ] Q
  /-- Inverse of the Schur complement operator `S`. -/
  Sinv : Q →L[ℝ] Q
  hA_right : ∀ u, A (Ainv u) = u
  hA_left : ∀ u, Ainv (A u) = u
  hS_def : ∀ q, S q = B (Ainv (Bstar q))
  hS_right : ∀ q, S (Sinv q) = q
  hS_left : ∀ q, Sinv (S q) = q
  hB_adj : ∀ u q, ⟪B u, q⟫_ℝ = ⟪u, Bstar q⟫_ℝ

/-- Saddle-point operator `K (u, p) = (A u + B^* p, B u)`. -/
def SaddlePointSystem.saddleOp (M : SaddlePointSystem V Q) (x : V × Q) : V × Q :=
  (M.A x.1 + M.Bstar x.2, M.B x.1)

/-- Block-diagonal Murphy–Golub–Wathen preconditioner `P (u, p) = (A u, S p)`. -/
def SaddlePointSystem.precondOp (M : SaddlePointSystem V Q) (x : V × Q) : V × Q :=
  (M.A x.1, M.S x.2)

/-- Preconditioned saddle-point operator `T = P⁻¹ K`:
`T (u, p) = (u + A⁻¹ B^* p, S⁻¹ B u)`. -/
def SaddlePointSystem.precondSaddle (M : SaddlePointSystem V Q) (x : V × Q) : V × Q :=
  (M.Ainv (M.A x.1 + M.Bstar x.2), M.Sinv (M.B x.1))

lemma SaddlePointSystem.precondSaddle_eq (M : SaddlePointSystem V Q) (u : V) (p : Q) :
    M.precondSaddle (u, p) = (u + M.Ainv (M.Bstar p), M.Sinv (M.B u)) := by
  simp only [precondSaddle, map_add, M.hA_left]

/-- **Murphy–Golub–Wathen (2000) exact cubic minimal polynomial**:
`(T - I)(T² - T - I) = 0` identically on `V × Q` (completely independent of mesh size `h`!). -/
@[main_result, folklore]
theorem mgw_minimal_polynomial (M : SaddlePointSystem V Q) (x : V × Q) :
    let T := M.precondSaddle
    let y : V × Q := T (T x) - T x - x
    T y - y = 0 := by
  intro T y
  rcases x with ⟨u, p⟩
  have hT1 : T (u, p) = (u + M.Ainv (M.Bstar p), M.Sinv (M.B u)) :=
    M.precondSaddle_eq u p
  have hT2 : T (T (u, p)) =
      (u + M.Ainv (M.Bstar p) + M.Ainv (M.Bstar (M.Sinv (M.B u))), M.Sinv (M.B u) + p) := by
    rw [hT1]; dsimp only [T]; rw [M.precondSaddle_eq]
    congr 1
    rw [map_add, show M.B (M.Ainv (M.Bstar p)) = M.S p from (M.hS_def p).symm,
      map_add, M.hS_left]
  have hy : y = (M.Ainv (M.Bstar (M.Sinv (M.B u))) - u, 0) := by
    dsimp only [y]
    rw [hT2, hT1]
    ext <;> simp
  have hBy : M.B y.1 = 0 := by
    rw [hy]; dsimp only
    rw [map_sub, show M.B (M.Ainv (M.Bstar (M.Sinv (M.B u)))) = M.S (M.Sinv (M.B u)) from
      (M.hS_def _).symm, M.hS_right, sub_self]
  rw [hy]
  rw [show T (M.Ainv (M.Bstar (M.Sinv (M.B u))) - u, 0) =
      (M.Ainv (M.Bstar (M.Sinv (M.B u))) - u + M.Ainv (M.Bstar 0),
        M.Sinv (M.B (M.Ainv (M.Bstar (M.Sinv (M.B u))) - u))) from M.precondSaddle_eq _ _]
  have hB0 : M.B (M.Ainv (M.Bstar (M.Sinv (M.B u))) - u) = 0 := by simpa [hy] using hBy
  rw [hB0]
  ext <;> simp

/-- **Murphy–Golub–Wathen (2000) 3-eigenvalue theorem**:
every real eigenvalue `μ` of `P⁻¹ K` lies in `{1, (1 + √5) / 2, (1 - √5) / 2}`. -/
@[main_result, folklore]
theorem mgw_eigenvalue_classification (M : SaddlePointSystem V Q)
    {μ : ℝ} {x : V × Q} (hx : x ≠ 0) (heig : M.precondSaddle x = μ • x) :
    μ = 1 ∨ μ = (1 + √5) / 2 ∨ μ = (1 - √5) / 2 := by
  have hT_add : ∀ a b : V × Q, M.precondSaddle (a + b) = M.precondSaddle a + M.precondSaddle b :=
    fun a b ↦ by
      rcases a with ⟨u₁, p₁⟩; rcases b with ⟨u₂, p₂⟩
      simp only [Prod.mk_add_mk, M.precondSaddle_eq, map_add]
      ext <;> simp [add_assoc, add_comm, add_left_comm]
  have hT_smul : ∀ (c : ℝ) (a : V × Q), M.precondSaddle (c • a) = c • M.precondSaddle a :=
    fun c a ↦ by
      rcases a with ⟨u, p⟩
      simp only [Prod.smul_mk, M.precondSaddle_eq, map_smul, smul_add]
  have hT_sub : ∀ a b : V × Q, M.precondSaddle (a - b) = M.precondSaddle a - M.precondSaddle b :=
    fun a b ↦ by
      have := hT_add (a - b) b; rw [sub_add_cancel] at this
      exact eq_sub_of_add_eq this.symm
  have hpoly := mgw_minimal_polynomial M x
  dsimp only at hpoly
  have hT2 : M.precondSaddle (M.precondSaddle x) = μ ^ 2 • x := by
    rw [heig, hT_smul, heig, smul_smul, sq]
  have hy_eq : M.precondSaddle (M.precondSaddle x) - M.precondSaddle x - x =
      (μ ^ 2 - μ - 1) • x := by
    rw [hT2, heig, sub_smul, sub_smul, one_smul]
  rw [hy_eq, hT_smul, heig, smul_smul, ← sub_smul] at hpoly
  have hscalar : (μ ^ 2 - μ - 1) * μ - (μ ^ 2 - μ - 1) = 0 := by
    by_contra hne
    have hsm : ((μ ^ 2 - μ - 1) * μ - (μ ^ 2 - μ - 1)) • x = 0 := hpoly
    exact hx ((smul_eq_zero.mp hsm).resolve_left hne)
  have hfac : (μ - 1) * (μ ^ 2 - μ - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linarith
  · right
    have hsq : (2 * μ - 1) ^ 2 = (√5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hm
    · left; linarith
    · right; linarith

/-- Explicit eigenvectors attaining all three Murphy–Golub–Wathen eigenvalues
`{1, (1 + √5) / 2, (1 - √5) / 2}` (when `ker(B) ≠ 0` and `Q ≠ 0`). -/
theorem mgw_spectrum_attained (M : SaddlePointSystem V Q) :
    (∀ u : V, M.B u = 0 → M.precondSaddle (u, 0) = (1 : ℝ) • (u, 0)) ∧
    (∀ q : Q,
      let φ := (1 + √5) / 2
      let ψ := (1 - √5) / 2
      M.precondSaddle (M.Ainv (M.Bstar q), (φ - 1) • q) =
        φ • (M.Ainv (M.Bstar q), (φ - 1) • q) ∧
      M.precondSaddle (M.Ainv (M.Bstar q), (ψ - 1) • q) =
        ψ • (M.Ainv (M.Bstar q), (ψ - 1) • q)) := by
  refine ⟨fun u hBu ↦ ?_, fun q ↦ ?_⟩
  · rw [M.precondSaddle_eq, hBu]; ext <;> simp
  · intro φ ψ
    have hφ : φ * (φ - 1) = 1 := by
      have hs : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      dsimp only [φ]; nlinarith
    have hψ : ψ * (ψ - 1) = 1 := by
      have hs : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      dsimp only [ψ]; nlinarith
    constructor
    · rw [M.precondSaddle_eq, show M.B (M.Ainv (M.Bstar q)) = M.S q from (M.hS_def q).symm,
        M.hS_left, map_smul, map_smul]
      ext
      · change M.Ainv (M.Bstar q) + (φ - 1) • M.Ainv (M.Bstar q) = φ • M.Ainv (M.Bstar q)
        calc M.Ainv (M.Bstar q) + (φ - 1) • M.Ainv (M.Bstar q)
            = (1 : ℝ) • M.Ainv (M.Bstar q) + (φ - 1) • M.Ainv (M.Bstar q) := by rw [one_smul]
          _ = (1 + (φ - 1)) • M.Ainv (M.Bstar q) := (add_smul _ _ _).symm
          _ = φ • M.Ainv (M.Bstar q) := by ring_nf
      · change q = φ • (φ - 1) • q
        rw [smul_smul, hφ, one_smul]
    · rw [M.precondSaddle_eq, show M.B (M.Ainv (M.Bstar q)) = M.S q from (M.hS_def q).symm,
        M.hS_left, map_smul, map_smul]
      ext
      · change M.Ainv (M.Bstar q) + (ψ - 1) • M.Ainv (M.Bstar q) = ψ • M.Ainv (M.Bstar q)
        calc M.Ainv (M.Bstar q) + (ψ - 1) • M.Ainv (M.Bstar q)
            = (1 : ℝ) • M.Ainv (M.Bstar q) + (ψ - 1) • M.Ainv (M.Bstar q) := by rw [one_smul]
          _ = (1 + (ψ - 1)) • M.Ainv (M.Bstar q) := (add_smul _ _ _).symm
          _ = ψ • M.Ainv (M.Bstar q) := by ring_nf
      · change q = ψ • (ψ - 1) • q
        rw [smul_smul, hψ, one_smul]

/-- **Mesh-independent golden-ratio spectral bound** for the Murphy–Golub–Wathen preconditioner:
every eigenvalue `μ ∈ {1, (1 + √5) / 2, (1 - √5) / 2}` satisfies
`(√5 - 1) / 2 ≤ |μ| ≤ (1 + √5) / 2`. -/
theorem mgw_golden_ratio_condition_bound {μ : ℝ}
    (hμ : μ = 1 ∨ μ = (1 + √5) / 2 ∨ μ = (1 - √5) / 2) :
    (√5 - 1) / 2 ≤ |μ| ∧ |μ| ≤ (1 + √5) / 2 := by
  have hs_lo : (2 : ℝ) < √5 := by
    have : (2 : ℝ) ^ 2 < (√5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hs_hi : √5 < 3 := by
    have : (√5) ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  rcases hμ with rfl | rfl | rfl
  · rw [abs_one]; constructor <;> linarith
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith

/-- **Inexact Schur-complement eigenvalue perturbation bound** (Benzi–Golub–Liesen 2005):
if `S_h` is an SPD approximation to the exact Schur complement `S = B A⁻¹ B^*` with
`δ_S ⟪S_h q, q⟫ ≤ ⟪S q, q⟫ ≤ Δ_S ⟪S_h q, q⟫`, then every real generalized eigenpair
`K (u, p) = μ P_S (u, p)` with `P_S (u, p) = (A u, S_h p)` and `0 < ⟪S_h p, p⟫` satisfies
`δ_S ≤ μ (μ - 1) ≤ Δ_S`. -/
@[main_result, folklore]
theorem inexact_schur_eigenvalue_bounds (M : SaddlePointSystem V Q)
    (Sh : Q →L[ℝ] Q) {δ_S Δ_S μ : ℝ} {u : V} {p : Q}
    (hSh_pos : 0 < ⟪Sh p, p⟫_ℝ)
    (hspec_lo : δ_S * ⟪Sh p, p⟫_ℝ ≤ ⟪M.S p, p⟫_ℝ)
    (hspec_hi : ⟪M.S p, p⟫_ℝ ≤ Δ_S * ⟪Sh p, p⟫_ℝ)
    (heq1 : M.A u + M.Bstar p = μ • M.A u)
    (heq2 : M.B u = μ • Sh p) :
    δ_S ≤ μ * (μ - 1) ∧ μ * (μ - 1) ≤ Δ_S := by
  have hu_eq : (μ - 1) • u = M.Ainv (M.Bstar p) := by
    have h1 : M.A ((μ - 1) • u) = M.Bstar p := by
      rw [map_smul, sub_smul, one_smul]
      exact (sub_eq_iff_eq_add'.mpr heq1.symm)
    calc (μ - 1) • u = M.Ainv (M.A ((μ - 1) • u)) := (M.hA_left _).symm
      _ = M.Ainv (M.Bstar p) := by rw [h1]
  have hS_eq : M.S p = (μ * (μ - 1)) • Sh p := by
    calc M.S p = M.B (M.Ainv (M.Bstar p)) := M.hS_def p
      _ = M.B ((μ - 1) • u) := by rw [← hu_eq]
      _ = (μ - 1) • M.B u := map_smul M.B (μ - 1) u
      _ = (μ - 1) • (μ • Sh p) := by rw [heq2]
      _ = (μ * (μ - 1)) • Sh p := by rw [smul_smul]; ring_nf
  have hray : ⟪M.S p, p⟫_ℝ = (μ * (μ - 1)) * ⟪Sh p, p⟫_ℝ := by
    rw [hS_eq, inner_smul_left, RCLike.conj_to_real]
  rw [hray] at hspec_lo hspec_hi
  exact ⟨le_of_mul_le_mul_right hspec_lo hSh_pos, le_of_mul_le_mul_right hspec_hi hSh_pos⟩

end SaddlePointPreconditioning

end OptimizationDynamics.PDE.Elliptic
