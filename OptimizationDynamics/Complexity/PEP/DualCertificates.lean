/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Interpolation.Gram
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Matrix.PosDef

/-!
# SDP dual certificates for performance estimation problems

On an arbitrary real inner product space `H`, any positive semidefinite matrix `S`
defines a nonnegative quadratic form `∑ i, ∑ j, S i j * ⟪z i, z j⟫_ℝ` over any finite
family of vectors `z : n → H`, with no finite-dimensionality restriction on `H`.

Combining this with nonnegative Lagrange multipliers over pairwise smooth-convex
or cocoercive interpolation constraints yields sound SDP dual certificates for
performance estimation problems (PEPs) in the sense of [drori2014] and [taylor2017],
together with an exact complementary-slackness tightness criterion.
-/

@[expose] public section

open Set Finset Matrix
open scoped InnerProductSpace

namespace OptimizationDynamics.Complexity.PEP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert-space quadratic form induced by a real matrix `S` on a finite family
of vectors `z : n → H`: `∑ i, ∑ j, S i j * ⟪z i, z j⟫_ℝ`. -/
def gramQuadForm {n : Type*} [Fintype n] (z : n → H) (S : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, S i j * ⟪z i, z j⟫_ℝ

/-- Relation between `gramQuadForm` and the matrix trace against `Matrix.gram ℝ z`. -/
theorem gram_quad_form_eq_trace_mul {n : Type*} [Fintype n]
    (z : n → H) (S : Matrix n n ℝ) :
    gramQuadForm z S = Matrix.trace (Sᵀ * Matrix.gram ℝ z) := by
  simp only [gramQuadForm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.gram_apply]
  exact Finset.sum_comm

/-- Exact weighted sum-of-squares identity for any factored symmetric matrix
`S = Bᵀ * diagonal d * B` on an arbitrary real inner product space `H`. -/
theorem gram_quad_form_eq_weighted_sum_sq {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (z : n → H) (B : Matrix r n ℝ) (d : r → ℝ) :
    gramQuadForm z (Bᵀ * Matrix.diagonal d * B) =
      ∑ k : r, d k * ‖∑ i : n, B k i • z i‖ ^ 2 := by
  have hentry (i j : n) :
      (Bᵀ * Matrix.diagonal d * B) i j = ∑ k : r, d k * (B k i * B k j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [gramQuadForm]
  calc ∑ i : n, ∑ j : n, (Bᵀ * Matrix.diagonal d * B) i j * ⟪z i, z j⟫_ℝ
      = ∑ i : n, ∑ j : n, ∑ k : r, d k * (B k i * B k j) * ⟪z i, z j⟫_ℝ := by
          simp_rw [hentry, Finset.sum_mul]
    _ = ∑ i : n, ∑ k : r, ∑ j : n, d k * (B k i * B k j) * ⟪z i, z j⟫_ℝ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : r, ∑ i : n, ∑ j : n, d k * (B k i * B k j) * ⟪z i, z j⟫_ℝ := Finset.sum_comm
    _ = ∑ k : r, d k * ‖∑ i : n, B k i • z i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- **Factored PSD Gram nonnegativity (`9.04`, `[drori2014]`).**
On any real inner product space `H`, if `S = Bᵀ * B` for a real matrix `B : Matrix r n ℝ`,
then `gramQuadForm z S = ∑ k, ‖∑ i, B k i • z i‖² ≥ 0` for every finite family `z : n → H`.
This differs from `[drori2014]` by working directly on arbitrary real inner product spaces
with no dimension bound on `H`. -/
@[main_result, cite drori2014 "Section 3, Gram matrix PSD factorization"
    (relation := adapted)]
theorem gram_quad_form_nonneg_of_factor {n r : Type*} [Fintype n] [Fintype r]
    (z : n → H) {S : Matrix n n ℝ} (B : Matrix r n ℝ) (hS : S = Bᵀ * B) :
    0 ≤ gramQuadForm z S := by
  classical
  have hfac : S = Bᵀ * Matrix.diagonal (fun _ : r ↦ (1 : ℝ)) * B := by
    rw [hS, Matrix.diagonal_one, Matrix.mul_one]
  rw [hfac, gram_quad_form_eq_weighted_sum_sq]
  exact Finset.sum_nonneg fun k _ ↦ by rw [one_mul]; exact sq_nonneg _

/-- **Spectral PSD Gram nonnegativity (`9.04`, `[taylor2017]`).**
On any real inner product space `H` (possibly infinite-dimensional), every real positive
semidefinite matrix `S : Matrix n n ℝ` induces a nonnegative quadratic form
`0 ≤ ∑ i, ∑ j, S i j * ⟪z i, z j⟫_ℝ` for every vector family `z : n → H`.
This differs from `[taylor2017]` by stating the lifting directly on an arbitrary real inner
product space `H` via Mathlib's real spectral theorem. -/
@[main_result, cite taylor2017 "Section 3, SDP Gram cone lifting" (relation := adapted)]
theorem gram_quad_form_nonneg_of_pos_semidef {n : Type*} [Fintype n]
    (z : n → H) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    0 ≤ gramQuadForm z S := by
  classical
  let U : Matrix n n ℝ := hS.isHermitian.eigenvectorUnitary.val
  let d : n → ℝ := hS.isHermitian.eigenvalues
  have hspec : S = U * Matrix.diagonal d * Uᵀ := by
    have h := hS.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hfac : S = (Uᵀ)ᵀ * Matrix.diagonal d * Uᵀ := by
    simpa [Matrix.transpose_transpose] using hspec
  rw [hfac, gram_quad_form_eq_weighted_sum_sq]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hS.eigenvalues_nonneg k) (sq_nonneg _)

private lemma gram_quad_form_sum {m ι : Type*} [Fintype m]
    (z : m → H) (s : Finset ι) (M : ι → Matrix m m ℝ) :
    gramQuadForm z (∑ k ∈ s, M k) = ∑ k ∈ s, gramQuadForm z (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramQuadForm]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, gramQuadForm, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib]
      exact congrArg (∑ i, ∑ j, M a i j * ⟪z i, z j⟫_ℝ + ·) ih

private lemma gram_quad_form_add {m : Type*} [Fintype m]
    (z : m → H) (A B : Matrix m m ℝ) :
    gramQuadForm z (A + B) = gramQuadForm z A + gramQuadForm z B := by
  simp only [gramQuadForm, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma gram_quad_form_smul {m : Type*} [Fintype m]
    (z : m → H) (c : ℝ) (A : Matrix m m ℝ) :
    gramQuadForm z (c • A) = c * gramQuadForm z A := by
  simp only [gramQuadForm, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The symmetric constraint matrix encoding the Gram part of the smooth-convex
interpolation inequality at pair `(i, j)` with inverse smoothness parameter `L⁻¹`.
Its quadratic form on `Sum.elim x g` equals
`⟪g i, x j - x i⟫_ℝ + L⁻¹ / 2 * ‖g j - g i‖ ^ 2`. -/
noncomputable def smoothInterpQuadMatrix {n : Type*} [DecidableEq n]
    (L : ℝ) (i j : n) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  let eL := fun a : n ↦ (Sum.inl a : n ⊕ n)
  let eR := fun a : n ↦ (Sum.inr a : n ⊕ n)
  Matrix.single (eR i) (eL j) (1 : ℝ) - Matrix.single (eR i) (eL i) (1 : ℝ) +
    (L⁻¹ / 2) • (Matrix.single (eR j) (eR j) (1 : ℝ) -
      Matrix.single (eR j) (eR i) (2 : ℝ) +
      Matrix.single (eR i) (eR i) (1 : ℝ))

/-- Evaluation of `gramQuadForm` on `smoothInterpQuadMatrix` recovers the exact pairwise
smooth-convex interpolation quadratic term. -/
theorem gram_quad_form_smooth_interp {n : Type*} [Fintype n] [DecidableEq n]
    (L : ℝ) (x g : n → H) (i j : n) :
    gramQuadForm (Sum.elim x g) (smoothInterpQuadMatrix L i j) =
      ⟪g i, x j - x i⟫_ℝ + L⁻¹ / 2 * ‖g j - g i‖ ^ 2 := by
  have hsingle (a b : n ⊕ n) (c : ℝ) :
      gramQuadForm (Sum.elim x g) (Matrix.single a b c) =
        c * ⟪Sum.elim x g a, Sum.elim x g b⟫_ℝ := by
    simp [gramQuadForm, Matrix.single_apply, ite_and]
  have hadd (A B : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
      gramQuadForm (Sum.elim x g) (A + B) =
        gramQuadForm (Sum.elim x g) A + gramQuadForm (Sum.elim x g) B := by
    simp only [gramQuadForm, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have hsub (A B : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
      gramQuadForm (Sum.elim x g) (A - B) =
        gramQuadForm (Sum.elim x g) A - gramQuadForm (Sum.elim x g) B := by
    simp only [gramQuadForm, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hsmul (c : ℝ) (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
      gramQuadForm (Sum.elim x g) (c • A) = c * gramQuadForm (Sum.elim x g) A := by
    simp only [gramQuadForm, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  simp only [smoothInterpQuadMatrix, hadd, hsub, hsmul, hsingle, Sum.elim_inl, Sum.elim_inr]
  rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (g i) (g j)]
  ring

/-- A dual SDP certificate for a smooth convex PEP over finite index set `n`.
It consists of nonnegative pairwise Lagrange multipliers `lam i j ≥ 0`, a target objective
vector `a : n → ℝ`, a target initial-geometry Gram matrix `Q`, and a PSD dual slack matrix `S`
satisfying exact value-balance and Gram-balance identities. -/
structure SmoothPEPDualCert (n : Type*) [Fintype n] [DecidableEq n] (L : ℝ) where
  /-- Pairwise nonnegative multipliers on interpolation constraints `(i, j)`. -/
  lam : n → n → ℝ
  /-- Multiplier nonnegativity. -/
  lam_nonneg : ∀ i j, 0 ≤ lam i j
  /-- Linear objective weights on function values `v i`. -/
  objWeights : n → ℝ
  /-- Upper-bound Gram matrix `Q` on `Sum.elim x g`. -/
  targetGram : Matrix (n ⊕ n) (n ⊕ n) ℝ
  /-- Dual positive semidefinite slack matrix `S`. -/
  slack : Matrix (n ⊕ n) (n ⊕ n) ℝ
  /-- Positive semidefiniteness of `slack`. -/
  slack_psd : slack.PosSemidef
  /-- Exact linear balance on function values. -/
  value_balance : ∀ i : n, objWeights i = ∑ j : n, (lam i j - lam j i)
  /-- Exact matrix balance on the Gram cone. -/
  gram_balance :
    targetGram + ∑ i : n, ∑ j : n, lam i j • smoothInterpQuadMatrix L i j = slack

/-- **SDP dual certificate soundness (weak duality) (`9.04`, `[taylor2017]`).**
Given any finite data `(x, g, v)` in an arbitrary real inner product space `H` satisfying the
pairwise Gram interpolation constraints `SmoothInterpolationGramConstraint L v (gram (x, g))`,
every `SmoothPEPDualCert n L` yields the unconditional upper bound
`∑ i, cert.objWeights i * v i ≤ gramQuadForm (Sum.elim x g) cert.targetGram`.
This differs from `[taylor2017]` by operating directly on arbitrary real inner product spaces
with no dimension cap on `H`. -/
@[main_result, cite taylor2017 "Section 3, SDP weak duality for smooth convex PEP"
    (relation := adapted)]
theorem pep_sdp_weak_duality_bound {n : Type*} [Fintype n] [DecidableEq n]
    {L : ℝ} (cert : SmoothPEPDualCert n L)
    (x g : n → H) (v : n → ℝ)
    (hfeas : ∀ i j, SmoothInterpolationGramConstraint L v (Matrix.gram ℝ (Sum.elim x g)) i j) :
    ∑ i : n, cert.objWeights i * v i ≤ gramQuadForm (Sum.elim x g) cert.targetGram := by
  have hval_sum :
      ∑ i : n, cert.objWeights i * v i =
        ∑ i : n, ∑ j : n, cert.lam i j * (v i - v j) := by
    calc ∑ i : n, cert.objWeights i * v i
        = ∑ i : n, (∑ j : n, (cert.lam i j - cert.lam j i)) * v i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [cert.value_balance i]
      _ = ∑ i : n, ∑ j : n, cert.lam i j * v i - ∑ i : n, ∑ j : n, cert.lam j i * v i := by
            simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
      _ = ∑ i : n, ∑ j : n, cert.lam i j * v i - ∑ i : n, ∑ j : n, cert.lam i j * v j := by
            congr 1; exact Finset.sum_comm
      _ = ∑ i : n, ∑ j : n, cert.lam i j * (v i - v j) := by
            simp only [← Finset.sum_sub_distrib, mul_sub]
  have hquad_sum :
      gramQuadForm (Sum.elim x g) cert.targetGram +
        ∑ i : n, ∑ j : n, cert.lam i j *
          gramQuadForm (Sum.elim x g) (smoothInterpQuadMatrix L i j) =
        gramQuadForm (Sum.elim x g) cert.slack := by
    rw [← cert.gram_balance, gram_quad_form_add, gram_quad_form_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gram_quad_form_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (gram_quad_form_smul _ _ _).symm
  have hslack_nn : 0 ≤ gramQuadForm (Sum.elim x g) cert.slack :=
    gram_quad_form_nonneg_of_pos_semidef (Sum.elim x g) cert.slack_psd
  have hinterp_nn :
      ∑ i : n, ∑ j : n, cert.lam i j * (v i - v j) +
        ∑ i : n, ∑ j : n, cert.lam i j *
          gramQuadForm (Sum.elim x g) (smoothInterpQuadMatrix L i j) ≤ 0 := by
    have hsum :
        ∑ i : n, ∑ j : n, cert.lam i j *
          ((v i - v j) + gramQuadForm (Sum.elim x g) (smoothInterpQuadMatrix L i j)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      refine mul_nonpos_of_nonneg_of_nonpos (cert.lam_nonneg i j) ?_
      rw [gram_quad_form_smooth_interp]
      have h := hfeas i j
      simp only [SmoothInterpolationGramConstraint, Matrix.gram_apply, Sum.elim_inl,
        Sum.elim_inr] at h
      have hrew : ⟪g j, g j⟫_ℝ - 2 * ⟪g j, g i⟫_ℝ + ⟪g i, g i⟫_ℝ = ‖g j - g i‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      rw [hrew, ← inner_sub_right] at h
      linarith
    simpa only [mul_add, Finset.sum_add_distrib] using hsum
  linarith [hval_sum, hquad_sum, hslack_nn, hinterp_nn]

/-- **SDP dual certificate applied to smooth convex functions (`9.04`, `[taylor2017]`).**
Every `SmoothPEPDualCert n L` yields an unconditional worst-case bound for any everywhere
differentiable convex function `f : H → ℝ` with `L`-Lipschitz gradient on an arbitrary real
inner product space `H`. This differs from `[taylor2017]` by avoiding any finite-dimensionality
assumption on `H`. -/
@[main_result, cite taylor2017 "Section 3, dual certificate soundness for smooth convex functions"
    (relation := adapted)]
theorem pep_sdp_dual_smooth_convex_bound {n : Type*} [Fintype n] [DecidableEq n]
    {L : NNReal} (hL : 0 < (L : ℝ)) (cert : SmoothPEPDualCert n (L : ℝ))
    {f : H → ℝ} {F : H → H} (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hLip : LipschitzWith L F)
    (x : n → H) :
    ∑ i : n, cert.objWeights i * f (x i) ≤
      gramQuadForm (Sum.elim x (fun i ↦ F (x i))) cert.targetGram := by
  refine pep_sdp_weak_duality_bound cert x (fun i ↦ F (x i)) (fun i ↦ f (x i)) fun i j ↦ ?_
  have h := smoothConvex_interpolationInequality hf hF hLip hL (x i) (x j)
  simp only [SmoothInterpolationGramConstraint, Matrix.gram_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← inner_sub_right]
  have hrew : ⟪F (x j), F (x j)⟫_ℝ - 2 * ⟪F (x j), F (x i)⟫_ℝ + ⟪F (x i), F (x i)⟫_ℝ =
      ‖F (x j) - F (x i)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [hrew]
  linarith

/-- **SDP dual certificate for `L⁻¹`-cocoercive operators (`9.04`, `[taylor2017]`).**
On any real inner product space `H`, let `(x i, g i)` satisfy pairwise `L⁻¹`-cocoercivity
`L⁻¹ * ‖g i - g j‖² ≤ ⟪g i - g j, x i - x j⟫_ℝ`. Any nonnegative multipliers `lam i j ≥ 0`
and PSD matrix `S` satisfying the cocoercive Gram balance yield an unconditional quadratic
upper bound `gramQuadForm (Sum.elim x g) P ≤ gramQuadForm (Sum.elim x g) Q`.
This differs from `[taylor2017]` by proving the cocoercive dual lemma directly on arbitrary
real inner product spaces `H`. -/
@[main_result, cite taylor2017 "Section 5, cocoercive operator PEP dual" (relation := adapted)]
theorem pep_sdp_dual_cocoercive_bound {n : Type*} [Fintype n]
    {L : ℝ} (x g : n → H) (P Q slack : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (lam : n → n → ℝ) (hlam : ∀ i j, 0 ≤ lam i j)
    (hslack : slack.PosSemidef)
    (hcoco : ∀ i j, L⁻¹ * ‖g i - g j‖ ^ 2 ≤ ⟪g i - g j, x i - x j⟫_ℝ)
    (hbal : ∀ (z : n → H) (w : n → H),
      gramQuadForm (Sum.elim z w) Q - gramQuadForm (Sum.elim z w) P =
        gramQuadForm (Sum.elim z w) slack +
          ∑ i : n, ∑ j : n, lam i j * (⟪w i - w j, z i - z j⟫_ℝ - L⁻¹ * ‖w i - w j‖ ^ 2)) :
    gramQuadForm (Sum.elim x g) P ≤ gramQuadForm (Sum.elim x g) Q := by
  have hb := hbal x g
  have h1 : 0 ≤ gramQuadForm (Sum.elim x g) slack :=
    gram_quad_form_nonneg_of_pos_semidef (Sum.elim x g) hslack
  have h2 : 0 ≤ ∑ i : n, ∑ j : n,
      lam i j * (⟪g i - g j, x i - x j⟫_ℝ - L⁻¹ * ‖g i - g j‖ ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hlam i j) (sub_nonneg.mpr (hcoco i j))
  linarith

/-- **Complementary slackness implies zero duality gap (`9.04`, `[drori2014]`).**
If a feasible primal point `(x, g, v)` and dual certificate `cert : SmoothPEPDualCert n L`
satisfy complementary slackness (`lam i j = 0` or constraint `(i, j)` is tight) and zero dual
quadratic slack (`gramQuadForm (Sum.elim x g) cert.slack = 0`), then the SDP dual upper bound
holds with exact equality, certifying optimality of both the primal instance and dual witness.
This differs from `[drori2014]` by stating the exact zero-gap criterion on arbitrary real
inner product spaces `H`. -/
@[main_result, cite drori2014 "Section 3, zero duality gap and tightness" (relation := adapted)]
theorem pep_sdp_dual_tightness_eq {n : Type*} [Fintype n] [DecidableEq n]
    {L : ℝ} (cert : SmoothPEPDualCert n L)
    (x g : n → H) (v : n → ℝ)
    (hcs : ∀ i j, cert.lam i j *
      ((v j - v i) - (⟪g i, x j - x i⟫_ℝ + L⁻¹ / 2 * ‖g j - g i‖ ^ 2)) = 0)
    (hslack_zero : gramQuadForm (Sum.elim x g) cert.slack = 0) :
    ∑ i : n, cert.objWeights i * v i = gramQuadForm (Sum.elim x g) cert.targetGram := by
  have hval_sum :
      ∑ i : n, cert.objWeights i * v i =
        ∑ i : n, ∑ j : n, cert.lam i j * (v i - v j) := by
    calc ∑ i : n, cert.objWeights i * v i
        = ∑ i : n, (∑ j : n, (cert.lam i j - cert.lam j i)) * v i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [cert.value_balance i]
      _ = ∑ i : n, ∑ j : n, cert.lam i j * v i - ∑ i : n, ∑ j : n, cert.lam j i * v i := by
            simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
      _ = ∑ i : n, ∑ j : n, cert.lam i j * v i - ∑ i : n, ∑ j : n, cert.lam i j * v j := by
            congr 1; exact Finset.sum_comm
      _ = ∑ i : n, ∑ j : n, cert.lam i j * (v i - v j) := by
            simp only [← Finset.sum_sub_distrib, mul_sub]
  have hquad_sum :
      gramQuadForm (Sum.elim x g) cert.targetGram +
        ∑ i : n, ∑ j : n, cert.lam i j *
          gramQuadForm (Sum.elim x g) (smoothInterpQuadMatrix L i j) =
        gramQuadForm (Sum.elim x g) cert.slack := by
    rw [← cert.gram_balance, gram_quad_form_add, gram_quad_form_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gram_quad_form_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (gram_quad_form_smul _ _ _).symm
  have heq_sum :
      ∑ i : n, ∑ j : n, cert.lam i j * (v i - v j) +
        ∑ i : n, ∑ j : n, cert.lam i j *
          gramQuadForm (Sum.elim x g) (smoothInterpQuadMatrix L i j) = 0 := by
    have h0 :
        ∑ i : n, ∑ j : n, cert.lam i j *
          ((v i - v j) + gramQuadForm (Sum.elim x g) (smoothInterpQuadMatrix L i j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [gram_quad_form_smooth_interp]
      have hc := hcs i j
      have : (v i - v j) + (⟪g i, x j - x i⟫_ℝ + L⁻¹ / 2 * ‖g j - g i‖ ^ 2) =
          -((v j - v i) - (⟪g i, x j - x i⟫_ℝ + L⁻¹ / 2 * ‖g j - g i‖ ^ 2)) := by ring
      rw [this, mul_neg, hc, neg_zero]
    simpa only [mul_add, Finset.sum_add_distrib] using h0
  linarith [hval_sum, hquad_sum, hslack_zero, heq_sum]

end OptimizationDynamics.Complexity.PEP
