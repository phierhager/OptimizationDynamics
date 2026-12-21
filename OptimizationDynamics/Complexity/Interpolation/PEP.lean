/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.Semidefinite
public import OptimizationDynamics.Complexity.Interpolation.GramRealization
public import OptimizationDynamics.Operator.Basic
import OptimizationDynamics.Complexity.Interpolation.StronglyConvex
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance

/-!
# Performance estimation problems (PEP) and SDP duality

This module formalizes the exact equivalence between the infinite-dimensional performance
estimation problem (PEP) for smooth convex / smooth strongly convex functions and its
finite-dimensional semidefinite program (SDP) over Gram matrices, following [taylor2017].

It also provides:
* Exact pairwise Gram interpolation inequalities for cocoercive and monotone Lipschitz operators,
  together with the Gram-level derivation of Baillon–Haddad `1/L`-cocoercivity from smooth convex
  interpolation.
* An unconditional weak SDP PEP duality certificate turning any nonnegative interpolation
  multipliers, affine multipliers, and a single PSD dual Gram witness `S` into a convergence bound
  on **every** real inner product space `H` (with no finite-dimension or completeness assumption).
* Strong SDP PEP duality under primal Slater via `sdp_ineq_strong_duality_of_slater`.
-/

@[expose] public section

open Set Matrix OptimizationDynamics.ConvexDuality
open scoped InnerProductSpace MatrixOrder

namespace OptimizationDynamics

section PEPDefinitions

variable {I K M : Type*} [Fintype I]

/-- Data specifying a finite-horizon performance estimation problem (PEP) in affine value-and-Gram
form: objective `(cVal, cGram)`, equality constraints `(eqVal k, eqGram k, eqRhs k)` (capturing
fixed-step algorithm updates `‖x_{k+1} - (x_k - ∑ h_{kj} g_j)‖² = 0`, optimality
`‖g_*‖² = 0`, and normalization), and inequality constraints
`(ineqVal m, ineqGram m, ineqRhs m)` (capturing `‖x_0 - x_*‖² ≤ R²`). -/
structure PEPProblem (I K M : Type*) where
  /-- Linear objective weights on function values `f(x_i)`. -/
  cVal : I → ℝ
  /-- Symmetric matrix objective weight on the Gram matrix `G`. -/
  cGram : SymMatrix (I ⊕ I)
  /-- Linear equality weights on function values. -/
  eqVal : K → I → ℝ
  /-- Symmetric matrix equality weights on the Gram matrix. -/
  eqGram : K → SymMatrix (I ⊕ I)
  /-- Equality right-hand sides. -/
  eqRhs : K → ℝ
  /-- Linear inequality weights on function values. -/
  ineqVal : M → I → ℝ
  /-- Symmetric matrix inequality weights on the Gram matrix. -/
  ineqGram : M → SymMatrix (I ⊕ I)
  /-- Inequality right-hand sides. -/
  ineqRhs : M → ℝ

/-- The linear PEP objective evaluated at function values `v` and Gram matrix `G`. -/
noncomputable def pepObjective (P : PEPProblem I K M) (v : I → ℝ)
    (G : SymMatrix (I ⊕ I)) : ℝ :=
  (∑ i : I, P.cVal i * v i) + ⟪P.cGram, G⟫_ℝ

/-- Functional feasibility of a point cloud `x : I → H` and an `L`-smooth convex function `(f, F)`
for a performance estimation problem `P`. -/
def PEPPrimalFeasible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PEPProblem I K M) (L : NNReal) (x : I → H) (f : H → ℝ) (F : H → H) : Prop :=
  ConvexOn ℝ univ f ∧
  (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
  LipschitzWith L F ∧
  (∀ k : K,
    (∑ i : I, P.eqVal k i * f (x i)) +
      ⟪P.eqGram k, ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩⟫_ℝ = P.eqRhs k) ∧
  (∀ m : M,
    (∑ i : I, P.ineqVal m i * f (x i)) +
      ⟪P.ineqGram m, ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩⟫_ℝ ≤ P.ineqRhs m)

/-- Functional feasibility of `(x, f, F)` for a `μ`-strongly convex `L`-smooth PEP. -/
def PEPStrongPrimalFeasible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PEPProblem I K M) (μ L : NNReal) (x : I → H) (f : H → ℝ) (F : H → H) : Prop :=
  StrongConvexOn univ (μ : ℝ) f ∧
  (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
  LipschitzWith L F ∧
  (∀ k : K,
    (∑ i : I, P.eqVal k i * f (x i)) +
      ⟪P.eqGram k, ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩⟫_ℝ = P.eqRhs k) ∧
  (∀ m : M,
    (∑ i : I, P.ineqVal m i * f (x i)) +
      ⟪P.ineqGram m, ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩⟫_ℝ ≤ P.ineqRhs m)

/-- Finite-dimensional SDP feasibility of `(v, G)` for the `L`-smooth convex PEP `P`. -/
def PEPSDPFeasible (P : PEPProblem I K M) (L : NNReal)
    (v : I → ℝ) (G : SymMatrix (I ⊕ I)) : Prop :=
  G.val.PosSemidef ∧
  (∀ i j : I, SmoothInterpolationGramConstraint L v G.val i j) ∧
  (∀ k : K, (∑ i : I, P.eqVal k i * v i) + ⟪P.eqGram k, G⟫_ℝ = P.eqRhs k) ∧
  (∀ m : M, (∑ i : I, P.ineqVal m i * v i) + ⟪P.ineqGram m, G⟫_ℝ ≤ P.ineqRhs m)

/-- Finite-dimensional SDP feasibility of `(v, G)` for the `μ`-strongly convex `L`-smooth PEP. -/
def PEPStrongSDPFeasible (P : PEPProblem I K M) (μ L : NNReal)
    (v : I → ℝ) (G : SymMatrix (I ⊕ I)) : Prop :=
  G.val.PosSemidef ∧
  (∀ i j : I, SmoothStronglyConvexGramConstraint μ L v G.val i j) ∧
  (∀ k : K, (∑ i : I, P.eqVal k i * v i) + ⟪P.eqGram k, G⟫_ℝ = P.eqRhs k) ∧
  (∀ m : M, (∑ i : I, P.ineqVal m i * v i) + ⟪P.ineqGram m, G⟫_ℝ ≤ P.ineqRhs m)

/-- The exact functional worst-case value of `P` over `L`-smooth convex functions on `H`,
taken in `EReal` so both infeasibility (`⊥`) and unboundedness (`⊤`) are represented
faithfully. -/
noncomputable def pepPrimalValue (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PEPProblem I K M) (L : NNReal) : EReal :=
  sSup {t : EReal | ∃ (x : I → H) (f : H → ℝ) (F : H → H),
    PEPPrimalFeasible P L x f F ∧
    t = (pepObjective P (f ∘ x)
      ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩ : EReal)}

/-- The exact SDP worst-case value of the `L`-smooth convex PEP `P`, taken in `EReal`. -/
noncomputable def pepSDPValue (P : PEPProblem I K M) (L : NNReal) : EReal :=
  sSup {t : EReal | ∃ (v : I → ℝ) (G : SymMatrix (I ⊕ I)),
    PEPSDPFeasible P L v G ∧ t = (pepObjective P v G : EReal)}

/-- The exact functional worst-case value of `P` over `μ`-strongly convex `L`-smooth functions
on `H`, taken in `EReal`. -/
noncomputable def pepStrongPrimalValue (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PEPProblem I K M) (μ L : NNReal) : EReal :=
  sSup {t : EReal | ∃ (x : I → H) (f : H → ℝ) (F : H → H),
    PEPStrongPrimalFeasible P μ L x f F ∧
    t = (pepObjective P (f ∘ x)
      ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩ : EReal)}

/-- The exact SDP worst-case value of the `μ`-strongly convex `L`-smooth PEP `P`, in `EReal`. -/
noncomputable def pepStrongSDPValue (P : PEPProblem I K M) (μ L : NNReal) : EReal :=
  sSup {t : EReal | ∃ (v : I → ℝ) (G : SymMatrix (I ⊕ I)),
    PEPStrongSDPFeasible P μ L v G ∧ t = (pepObjective P v G : EReal)}

end PEPDefinitions

section PEPEquivalence

variable {I K M : Type*} [Fintype I] [Nonempty I]

/-- **Exact SDP equivalence for smooth convex PEP.** Over any complete real inner product space `H`
that is either infinite-dimensional or has dimension at least `2 * Fintype.card I`, the set of
achievable objective values of the infinite-dimensional PEP equals that of the finite-dimensional
SDP, and therefore `pepPrimalValue H P L = pepSDPValue P L` in `EReal`.

This theorem differs from [taylor2017] Proposition 5 by formulating equality in `EReal` across
arbitrary sufficiently large or infinite-dimensional real Hilbert spaces with general affine
equality and inequality constraints. -/
@[main_result, cite taylor2017 "Section 3, Proposition 5, PEP-to-SDP equivalence"
  (relation := adapted)]
theorem pep_smooth_convex_sup_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 * Fintype.card I ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H)
    (P : PEPProblem I K M) {L : NNReal} (hL : 0 < (L : ℝ)) :
    pepPrimalValue H P L = pepSDPValue P L := by
  unfold pepPrimalValue pepSDPValue
  congr 1
  ext t
  constructor
  · rintro ⟨x, f, F, ⟨hconv, hd, hLip, heq, hineq⟩, rfl⟩
    let G : SymMatrix (I ⊕ I) :=
      ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩
    refine ⟨f ∘ x, G, ?_, rfl⟩
    refine ⟨Matrix.posSemidef_gram ℝ (Sum.elim x (F ∘ x)), ?_, heq, hineq⟩
    exact (smoothConvex_gramInterpolation_iff hL x (F ∘ x) (f ∘ x)).mp
      ⟨f, F, hconv, hd, hLip, fun _ ↦ ⟨rfl, rfl⟩⟩
  · rintro ⟨v, G, ⟨hpsd, hinterp, heq, hineq⟩, rfl⟩
    obtain ⟨x, g, f, F, hGeq, hconv, hd, hLip, hval⟩ :=
      (smooth_convex_hilbert_gram_realization_iff hdim hL v G.val).mp ⟨hpsd, hinterp⟩
    have hf_eq : f ∘ x = v := funext fun i ↦ (hval i).1
    have hg_eq : F ∘ x = g := funext fun i ↦ (hval i).2
    have hGram_eq : (⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩ : SymMatrix (I ⊕ I)) = G := by
      ext a b
      rw [hg_eq]
      exact congrFun (congrFun hGeq a) b
    refine ⟨x, f, F, ⟨hconv, hd, hLip, ?_, ?_⟩, ?_⟩
    · intro k; simp_rw [show ∀ i, f (x i) = v i from fun i ↦ (hval i).1, hGram_eq]; exact heq k
    · intro m; simp_rw [show ∀ i, f (x i) = v i from fun i ↦ (hval i).1, hGram_eq]; exact hineq m
    · rw [hf_eq, hGram_eq]

/-- **Exact SDP equivalence for smooth strongly convex PEP.** For `0 ≤ μ < L`, the worst-case
objective over all `μ`-strongly convex `L`-smooth functions on `EuclideanSpace ℝ (I ⊕ I)`
equals the finite-dimensional SDP value `pepStrongSDPValue P μ L` in `EReal`.

This theorem differs from [taylor2017] Proposition 5 by formulating the equality in `EReal` for
arbitrary finite index types `I` and general affine equality and inequality constraints. -/
@[main_result, cite taylor2017 "Section 3, Proposition 5, strongly convex PEP-to-SDP equivalence"
  (relation := adapted)]
theorem pep_smooth_strongly_convex_sup_eq
    (P : PEPProblem I K M) {μ L : NNReal} (hμL : μ < L) :
    pepStrongPrimalValue (EuclideanSpace ℝ (I ⊕ I)) P μ L = pepStrongSDPValue P μ L := by
  unfold pepStrongPrimalValue pepStrongSDPValue
  congr 1
  ext t
  constructor
  · rintro ⟨x, f, F, ⟨hconv, hd, hLip, heq, hineq⟩, rfl⟩
    let G : SymMatrix (I ⊕ I) :=
      ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩
    refine ⟨f ∘ x, G, ?_, rfl⟩
    refine ⟨Matrix.posSemidef_gram ℝ (Sum.elim x (F ∘ x)), ?_, heq, hineq⟩
    intro i j
    exact (smooth_strongly_convex_gram_constraint_iff μ L x (F ∘ x) (f ∘ x) i j).mpr
      ((smoothStronglyConvex_interpolation_iff hμL x (F ∘ x) (f ∘ x)).mp
        ⟨f, F, hconv, hd, hLip, fun _ ↦ ⟨rfl, rfl⟩⟩ i j)
  · rintro ⟨v, G, ⟨hpsd, hinterp, heq, hineq⟩, rfl⟩
    obtain ⟨x, g, f, F, hGeq, hconv, hd, hLip, hval⟩ :=
      (smooth_strongly_convex_gram_realization_iff hμL v G.val).mp ⟨hpsd, hinterp⟩
    have hf_eq : f ∘ x = v := funext fun i ↦ (hval i).1
    have hg_eq : F ∘ x = g := funext fun i ↦ (hval i).2
    have hGram_eq : (⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩ : SymMatrix (I ⊕ I)) = G := by
      ext a b
      rw [hg_eq]
      exact congrFun (congrFun hGeq a) b
    refine ⟨x, f, F, ⟨hconv, hd, hLip, ?_, ?_⟩, ?_⟩
    · intro k; simp_rw [show ∀ i, f (x i) = v i from fun i ↦ (hval i).1, hGram_eq]; exact heq k
    · intro m; simp_rw [show ∀ i, f (x i) = v i from fun i ↦ (hval i).1, hGram_eq]; exact hineq m
    · rw [hf_eq, hGram_eq]

omit [Nonempty I] in
/-- **Dimension-free relaxation bound.** On **every** real inner product space `H` (with zero
dimension or completeness assumption), the functional PEP value is bounded above by the SDP value.

This theorem differs from [taylor2017] Proposition 5 by isolating the unconditional upper bound
direction valid on arbitrary real inner product spaces. -/
@[main_result, cite taylor2017 "Section 3, Proposition 5, SDP upper bound on any Hilbert space"
  (relation := adapted)]
theorem pep_primal_value_le_sdp_value
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PEPProblem I K M) {L : NNReal} (hL : 0 < (L : ℝ)) :
    pepPrimalValue H P L ≤ pepSDPValue P L := by
  refine sSup_le ?_
  rintro t ⟨x, f, F, ⟨hconv, hd, hLip, heq, hineq⟩, rfl⟩
  refine le_sSup ?_
  let G : SymMatrix (I ⊕ I) :=
    ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)), Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩
  refine ⟨f ∘ x, G,
    ⟨Matrix.posSemidef_gram ℝ (Sum.elim x (F ∘ x)), ?_, heq, hineq⟩, rfl⟩
  intro i j
  have h := smoothConvex_interpolationInequality hconv hd hLip hL (x i) (x j)
  rw [norm_sub_sq_real (F (x j)) (F (x i)), ← real_inner_self_eq_norm_sq (F (x j)),
    ← real_inner_self_eq_norm_sq (F (x i)), inner_sub_right] at h
  simp only [SmoothInterpolationGramConstraint, G, Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl,
    Function.comp_apply]
  linarith only [h]

end PEPEquivalence

section OperatorGramConstraints

variable {I : Type*} [Fintype I]

/-- Pairwise Gram representation of the `β`-cocoercivity inequality
`β ‖g_j - g_i‖² ≤ ⟪g_j - g_i, x_j - x_i⟫`. -/
def CocoerciveGramConstraint (β : ℝ) (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) (i j : I) : Prop :=
  β * (G (.inr j) (.inr j) - 2 * G (.inr j) (.inr i) + G (.inr i) (.inr i)) ≤
    G (.inr j) (.inl j) - G (.inr j) (.inl i) - G (.inr i) (.inl j) + G (.inr i) (.inl i)

/-- **Cocoercive operator Gram constraint.** Any `β`-cocoercive operator on an arbitrary real inner
product space satisfies the pairwise Gram inequality `CocoerciveGramConstraint β` at every query
cloud `x : I → H`. -/
@[main_result, folklore]
theorem cocoercive_gram_constraint
    {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} {F : H → H} (hF : IsCocoerciveOn β (fun z ↦ innerSL ℝ (F z)) univ)
    (x : J → H) (i j : J) :
    CocoerciveGramConstraint β (Matrix.gram ℝ (Sum.elim x (F ∘ x))) i j := by
  have h := (isCocoerciveOn_innerSL_iff.mp hF) (mem_univ (x j)) (mem_univ (x i))
  rw [norm_sub_sq_real (F (x j)) (F (x i))] at h
  simp only [CocoerciveGramConstraint, Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl,
    Function.comp_apply, inner_sub_left, inner_sub_right, ← real_inner_self_eq_norm_sq] at h ⊢
  linarith only [h]

/-- **Monotone Lipschitz operator Gram constraints.** Any `L`-Lipschitz monotone operator on an
arbitrary real inner product space satisfies both the pairwise monotonicity and squared-Lipschitz
Gram inequalities. -/
@[main_result, folklore]
theorem monotone_lipschitz_gram_constraints
    {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : NNReal} {F : H → H}
    (hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (F z)) univ)
    (hLip : LipschitzWith L F) (x : J → H) (i j : J) :
    let G := Matrix.gram ℝ (Sum.elim x (F ∘ x))
    0 ≤ G (.inr j) (.inl j) - G (.inr j) (.inl i) - G (.inr i) (.inl j) + G (.inr i) (.inl i) ∧
    G (.inr j) (.inr j) - 2 * G (.inr j) (.inr i) + G (.inr i) (.inr i) ≤
      (L : ℝ) ^ 2 * (G (.inl j) (.inl j) - 2 * G (.inl j) (.inl i) + G (.inl i) (.inl i)) := by
  constructor
  · have h := hmono (mem_univ (x j)) (mem_univ (x i))
    simp only [← map_sub, innerSL_apply_apply, Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl,
      Function.comp_apply, inner_sub_left, inner_sub_right] at h ⊢
    linarith only [h]
  · have hd := hLip.dist_le_mul (x j) (x i)
    rw [dist_eq_norm, dist_eq_norm] at hd
    have hsq : ‖F (x j) - F (x i)‖ ^ 2 ≤ ((L : ℝ) * ‖x j - x i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow, norm_sub_sq_real (F (x j)) (F (x i)), norm_sub_sq_real (x j) (x i)] at hsq
    simp only [Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
      ← real_inner_self_eq_norm_sq] at hsq ⊢
    linarith only [hsq]

/-- **Gram-level Baillon–Haddad implication.** Adding the `(i, j)` and `(j, i)` smooth convex
interpolation Gram inequalities directly yields `1/L`-cocoercivity in Gram form. -/
@[main_result, folklore]
theorem smooth_convex_gram_implies_cocoercive_gram
    {J : Type*} {L : ℝ} {v : J → ℝ} {G : Matrix (J ⊕ J) (J ⊕ J) ℝ} (hSymm : G.IsSymm)
    (hC : ∀ i j : J, SmoothInterpolationGramConstraint L v G i j) (i j : J) :
    CocoerciveGramConstraint L⁻¹ G i j := by
  have hij := hC i j
  have hji := hC j i
  have h1 : G (.inr i) (.inr j) = G (.inr j) (.inr i) := hSymm.apply (.inr j) (.inr i)
  unfold SmoothInterpolationGramConstraint at hij hji
  rw [h1] at hji
  unfold CocoerciveGramConstraint
  linarith only [hij, hji]

end OperatorGramConstraints

section PEPDuality

variable {I K M : Type*} [Fintype I] [Fintype K] [Fintype M]

/-- Symmetric basis matrix `½ (e_{a₀} e_{b₀}ᵀ + e_{b₀} e_{a₀}ᵀ)` in `SymMatrix (I ⊕ I)`. -/
noncomputable def symBasisPair [DecidableEq I] (a₀ b₀ : I ⊕ I) : SymMatrix (I ⊕ I) :=
  ⟨Matrix.of fun a b ↦
    (if a = a₀ ∧ b = b₀ then (1 : ℝ) / 2 else 0) +
    (if a = b₀ ∧ b = a₀ then (1 : ℝ) / 2 else 0), by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (if b = a₀ ∧ a = b₀ then (1 : ℝ) / 2 else 0) =
        (if a = b₀ ∧ b = a₀ then (1 : ℝ) / 2 else 0) := if_congr and_comm rfl rfl
    have h2 : (if b = b₀ ∧ a = a₀ then (1 : ℝ) / 2 else 0) =
        (if a = a₀ ∧ b = b₀ then (1 : ℝ) / 2 else 0) := if_congr and_comm rfl rfl
    rw [h1, h2, add_comm]⟩

/-- Frobenius inner product against `symBasisPair a₀ b₀` extracts the entry `G a₀ b₀`. -/
theorem inner_sym_basis_pair [DecidableEq I] (a₀ b₀ : I ⊕ I) (G : SymMatrix (I ⊕ I)) :
    ⟪symBasisPair a₀ b₀, G⟫_ℝ = G.val a₀ b₀ := by
  rw [SymMatrix.inner_def]
  have hsingle (p q : I ⊕ I) :
      (∑ a : I ⊕ I, ∑ b : I ⊕ I,
          (if a = p ∧ b = q then (1 : ℝ) / 2 else 0) * G.val a b) =
        (1 : ℝ) / 2 * G.val p q := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_eq_single p]
    · simp [Finset.sum_ite_eq']
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ p)).elim
  simp_rw [show ∀ a b, (symBasisPair a₀ b₀).val a b * G.val a b =
      (if a = a₀ ∧ b = b₀ then (1 : ℝ) / 2 else 0) * G.val a b +
      (if a = b₀ ∧ b = a₀ then (1 : ℝ) / 2 else 0) * G.val a b
    from fun a b ↦ by simp only [symBasisPair, Matrix.of_apply, add_mul]]
  simp_rw [Finset.sum_add_distrib]
  rw [hsingle a₀ b₀, hsingle b₀ a₀, G.symm.apply a₀ b₀]
  ring

/-- Symmetric matrix encoding the Gram part of the pairwise smooth convex interpolation inequality
`SmoothInterpolationGramConstraint L v G i j`:
`⟪smoothInterpGramMatrix L i j, G⟫_ℝ + v i - v j ≤ 0`. -/
noncomputable def smoothInterpGramMatrix [DecidableEq I] (L : ℝ) (i j : I) :
    SymMatrix (I ⊕ I) :=
  symBasisPair (.inr i) (.inl j) - symBasisPair (.inr i) (.inl i) +
    (L⁻¹ / 2) • (symBasisPair (.inr j) (.inr j) - (2 : ℝ) • symBasisPair (.inr j) (.inr i) +
      symBasisPair (.inr i) (.inr i))

/-- Inner product of `smoothInterpGramMatrix L i j` with any symmetric matrix `G` reproduces the
exact Gram term of `SmoothInterpolationGramConstraint`. -/
theorem inner_smooth_interp_gram_matrix [DecidableEq I] (L : ℝ) (i j : I)
    (G : SymMatrix (I ⊕ I)) :
    ⟪smoothInterpGramMatrix L i j, G⟫_ℝ =
      (G.val (.inr i) (.inl j) - G.val (.inr i) (.inl i)) +
        L⁻¹ / 2 * (G.val (.inr j) (.inr j) - 2 * G.val (.inr j) (.inr i) +
          G.val (.inr i) (.inr i)) := by
  simp only [smoothInterpGramMatrix, inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_sym_basis_pair]

/-- `SmoothInterpolationGramConstraint` expressed as a Frobenius inner product inequality against
`smoothInterpGramMatrix`. -/
theorem smooth_interpolation_gram_constraint_iff_inner [DecidableEq I] (L : ℝ) (v : I → ℝ)
    (G : SymMatrix (I ⊕ I)) (i j : I) :
    SmoothInterpolationGramConstraint L v G.val i j ↔
      v i - v j + ⟪smoothInterpGramMatrix L i j, G⟫_ℝ ≤ 0 := by
  rw [inner_smooth_interp_gram_matrix, SmoothInterpolationGramConstraint]
  constructor <;> intro h <;> linarith only [h]

/-- **Weak SDP PEP duality certificate (SDP form).** Any nonnegative interpolation multipliers
`lam`, equality multipliers `nu`, nonnegative inequality multipliers `eta`, and PSD dual Gram
matrix `S` matching the objective coefficients upper-bound every SDP-feasible pair `(v, G)`.

This theorem differs from [taylor2017] Section 3 by isolating the algebraic SDP weak duality
inequality for arbitrary finite affine constraints before lifting to Hilbert-space data. -/
@[main_result, cite taylor2017 "Section 3, dual SDP performance estimation bound"
  (relation := adapted)]
theorem pep_smooth_convex_weak_duality_sdp_le [DecidableEq I]
    (P : PEPProblem I K M) {L : NNReal}
    (lam : I → I → ℝ) (hlam : ∀ i j, 0 ≤ lam i j)
    (nu : K → ℝ) (eta : M → ℝ) (heta : ∀ m, 0 ≤ eta m)
    (S : SymMatrix (I ⊕ I)) (hS : S.val.PosSemidef)
    (hval : ∀ i : I,
      P.cVal i =
        (∑ j : I, (lam i j - lam j i)) +
        (∑ k : K, nu k * P.eqVal k i) +
        (∑ m : M, eta m * P.ineqVal m i))
    (hgram :
      P.cGram =
        (∑ i : I, ∑ j : I, lam i j • smoothInterpGramMatrix (L : ℝ) i j) +
        (∑ k : K, nu k • P.eqGram k) +
        (∑ m : M, eta m • P.ineqGram m) - S)
    {v : I → ℝ} {G : SymMatrix (I ⊕ I)} (hfeas : PEPSDPFeasible P L v G) :
    pepObjective P v G ≤
      (∑ k : K, nu k * P.eqRhs k) + ∑ m : M, eta m * P.ineqRhs m := by
  obtain ⟨hpsd, hinterp0, heq, hineq⟩ := hfeas
  have hinterp (i j : I) : v i - v j + ⟪smoothInterpGramMatrix (L : ℝ) i j, G⟫_ℝ ≤ 0 :=
    (smooth_interpolation_gram_constraint_iff_inner (L : ℝ) v G i j).mp (hinterp0 i j)
  have hSG_nn : 0 ≤ ⟪S, G⟫_ℝ := by
    have hdual : G ∈ ProperCone.innerDual (psdCone (I ⊕ I) : Set (SymMatrix (I ⊕ I))) := by
      rw [(isSelfDualCone_psdCone (n := I ⊕ I)).innerDual_eq]
      exact hpsd
    exact ProperCone.mem_innerDual.mp hdual hS
  have hval_sum : ∑ i : I, P.cVal i * v i =
      (∑ i : I, ∑ j : I, lam i j * (v i - v j)) +
      (∑ k : K, nu k * ∑ i : I, P.eqVal k i * v i) +
      (∑ m : M, eta m * ∑ i : I, P.ineqVal m i * v i) := by
    calc ∑ i : I, P.cVal i * v i
        = ∑ i : I, ((∑ j : I, (lam i j - lam j i)) * v i +
            (∑ k : K, nu k * P.eqVal k i) * v i +
            (∑ m : M, eta m * P.ineqVal m i) * v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hval i]; ring
      _ = (∑ i : I, ∑ j : I, (lam i j - lam j i) * v i) +
          (∑ i : I, ∑ k : K, nu k * (P.eqVal k i * v i)) +
          (∑ i : I, ∑ m : M, eta m * (P.ineqVal m i * v i)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      _ = _ := by
          congr 1
          · congr 1
            · simp only [sub_mul, Finset.sum_sub_distrib]
              rw [Finset.sum_comm (f := fun i j ↦ lam j i * v i)]
              simp only [mul_sub, Finset.sum_sub_distrib]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
  have hgram_sum : ⟪P.cGram, G⟫_ℝ =
      (∑ i : I, ∑ j : I, lam i j * ⟪smoothInterpGramMatrix (L : ℝ) i j, G⟫_ℝ) +
      (∑ k : K, nu k * ⟪P.eqGram k, G⟫_ℝ) +
      (∑ m : M, eta m * ⟪P.ineqGram m, G⟫_ℝ) - ⟪S, G⟫_ℝ := by
    rw [hgram, inner_sub_left, inner_add_left, inner_add_left, sum_inner, sum_inner, sum_inner]
    simp_rw [sum_inner, real_inner_smul_left]
  change (∑ i : I, P.cVal i * v i) + ⟪P.cGram, G⟫_ℝ ≤ _
  rw [hval_sum, hgram_sum]
  have hlam_term : (∑ i : I, ∑ j : I, lam i j * (v i - v j)) +
      (∑ i : I, ∑ j : I,
        lam i j * ⟪smoothInterpGramMatrix (L : ℝ) i j, G⟫_ℝ) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (hlam i j) (hinterp i j)
  have hnu_term : (∑ k : K, nu k * ∑ i : I, P.eqVal k i * v i) +
      (∑ k : K, nu k * ⟪P.eqGram k, G⟫_ℝ) = ∑ k : K, nu k * P.eqRhs k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_add, heq k]
  have heta_term : (∑ m : M, eta m * ∑ i : I, P.ineqVal m i * v i) +
      (∑ m : M, eta m * ⟪P.ineqGram m, G⟫_ℝ) ≤ ∑ m : M, eta m * P.ineqRhs m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hineq m) (heta m)
  linarith only [hlam_term, hnu_term, heta_term, hSG_nn]

/-- **Weak SDP PEP duality certificate.** Given nonnegative multipliers `lam i j ≥ 0`,
equality multipliers `nu k`, nonnegative inequality multipliers `eta m ≥ 0`, and a single PSD dual
Gram witness `S` (`S.val.PosSemidef`) matching the objective's value and Gram coefficients, the
bound `pepObjective P v G ≤ ∑ k, nu k * P.eqRhs k + ∑ m, eta m * P.ineqRhs m` holds
unconditionally on **every** real inner product space `H`.

This theorem differs from [taylor2017] Section 3 by packaging the dual PSD Gram certificate as an
explicit algebraic witness yielding an unconditional convergence bound on any real inner product
space without finite-dimension or completeness assumptions. -/
@[main_result, cite taylor2017 "Section 3, dual SDP performance estimation certificate"
  (relation := adapted)]
theorem pep_smooth_convex_weak_duality_certificate [DecidableEq I]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PEPProblem I K M) {L : NNReal} (hL : 0 < (L : ℝ))
    (lam : I → I → ℝ) (hlam : ∀ i j, 0 ≤ lam i j)
    (nu : K → ℝ) (eta : M → ℝ) (heta : ∀ m, 0 ≤ eta m)
    (S : SymMatrix (I ⊕ I)) (hS : S.val.PosSemidef)
    (hval : ∀ i : I,
      P.cVal i =
        (∑ j : I, (lam i j - lam j i)) +
        (∑ k : K, nu k * P.eqVal k i) +
        (∑ m : M, eta m * P.ineqVal m i))
    (hgram :
      P.cGram =
        (∑ i : I, ∑ j : I, lam i j • smoothInterpGramMatrix (L : ℝ) i j) +
        (∑ k : K, nu k • P.eqGram k) +
        (∑ m : M, eta m • P.ineqGram m) - S)
    {x : I → H} {f : H → ℝ} {F : H → H} (hfeas : PEPPrimalFeasible P L x f F) :
    pepObjective P (f ∘ x)
      ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)),
        Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩ ≤
      (∑ k : K, nu k * P.eqRhs k) + ∑ m : M, eta m * P.ineqRhs m := by
  let G : SymMatrix (I ⊕ I) :=
    ⟨Matrix.gram ℝ (Sum.elim x (F ∘ x)), Matrix.isHermitian_gram ℝ (Sum.elim x (F ∘ x))⟩
  obtain ⟨hconv, hd, hLip, heq, hineq⟩ := hfeas
  have hfeas_sdp : PEPSDPFeasible P L (f ∘ x) G := by
    refine ⟨Matrix.posSemidef_gram ℝ (Sum.elim x (F ∘ x)), fun i j ↦ ?_, heq, hineq⟩
    have h := smoothConvex_interpolationInequality hconv hd hLip hL (x i) (x j)
    rw [norm_sub_sq_real (F (x j)) (F (x i)), ← real_inner_self_eq_norm_sq (F (x j)),
      ← real_inner_self_eq_norm_sq (F (x i)), inner_sub_right] at h
    simp only [SmoothInterpolationGramConstraint, G, Matrix.gram_apply, Sum.elim_inr,
      Sum.elim_inl, Function.comp_apply]
    linarith only [h]
  exact pep_smooth_convex_weak_duality_sdp_le P lam hlam nu eta heta S hS hval hgram hfeas_sdp

/-- The affine constraint set for the smooth convex PEP (all interpolation, equality, and
inequality constraints excluding the PSD cone constraint on `G`). -/
def pepAffineSet (P : PEPProblem I K M) (L : NNReal) :
    Set ((I → ℝ) × SymMatrix (I ⊕ I)) :=
  {p | (∀ i j : I, SmoothInterpolationGramConstraint L p.1 p.2.val i j) ∧
       (∀ k : K, (∑ i : I, P.eqVal k i * p.1 i) + ⟪P.eqGram k, p.2⟫_ℝ = P.eqRhs k) ∧
       (∀ m : M,
         (∑ i : I, P.ineqVal m i * p.1 i) + ⟪P.ineqGram m, p.2⟫_ℝ ≤ P.ineqRhs m)}

omit [Fintype K] [Fintype M] in
/-- **Strong SDP PEP duality under Slater's condition.** Reformulating the smooth convex PEP as a
conic program over `p ∈ pepAffineSet P L` with PSD Gram constraint `p.2.val.PosSemidef`,
if there exists a strictly positive definite feasible Gram matrix `p₀.2.val.PosDef` with
`p₀ ∈ pepAffineSet P L`, then a PSD dual matrix `Z` attains exact zero duality gap.

This theorem differs from [taylor2017] Section 3 by encoding the exact affine PEP constraint set
`pepAffineSet P L` directly inside the abstract conic Slater theorem
`sdp_ineq_strong_duality_of_slater`. -/
@[main_result, cite taylor2017 "Section 3, strong SDP duality of PEP under Slater"
  (relation := adapted)]
theorem pep_smooth_convex_strong_duality
    (P : PEPProblem I K M) {L : NNReal}
    (hSlater : ∃ p₀ ∈ pepAffineSet P L, p₀.2.val.PosDef) :
    ∃ Z : SymMatrix (I ⊕ I), Z.val.PosSemidef ∧
      let A : ((I → ℝ) × SymMatrix (I ⊕ I)) →L[ℝ] SymMatrix (I ⊕ I) :=
        -(ContinuousLinearMap.snd ℝ (I → ℝ) (SymMatrix (I ⊕ I)))
      conicIneqDualValue (fun p : (I → ℝ) × SymMatrix (I ⊕ I) ↦ -pepObjective P p.1 p.2)
        (pepAffineSet P L) A 0 Z =
      conicIneqPrimalValue (fun p : (I → ℝ) × SymMatrix (I ⊕ I) ↦ -pepObjective P p.1 p.2)
        (pepAffineSet P L) (psdCone (I ⊕ I)) A 0 := by
  have hlin (w : I → ℝ) (p q : (I → ℝ) × SymMatrix (I ⊕ I)) (a b : ℝ) :
      ∑ i : I, w i * (a * p.1 i + b * q.1 i) =
        a * (∑ i : I, w i * p.1 i) + b * (∑ i : I, w i * q.1 i) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hs : Convex ℝ (pepAffineSet P L) := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun i j ↦ ?_, fun k ↦ ?_, fun m ↦ ?_⟩
    · have hpij := hp.1 i j
      have hqij := hq.1 i j
      unfold SmoothInterpolationGramConstraint at hpij hqij ⊢
      have hm1 := mul_le_mul_of_nonneg_left hpij ha
      have hm2 := mul_le_mul_of_nonneg_left hqij hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, SymMatrix.add_val, SymMatrix.smul_val, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      linarith only [hm1, hm2]
    · have hpk := hp.2.1 k
      have hqk := hq.2.1 k
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
      rw [hlin (P.eqVal k) p q a b]
      linear_combination a * hpk + b * hqk + P.eqRhs k * hab
    · have hpm := hp.2.2 m
      have hqm := hq.2.2 m
      have hm1 := mul_le_mul_of_nonneg_left hpm ha
      have hm2 := mul_le_mul_of_nonneg_left hqm hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
      rw [hlin (P.ineqVal m) p q a b]
      linarith only [hm1, hm2, congrArg (fun t ↦ P.ineqRhs m * t) hab]
  have hconv :
      ConvexOn ℝ (pepAffineSet P L)
        (fun p : (I → ℝ) × SymMatrix (I ⊕ I) ↦ -pepObjective P p.1 p.2) := by
    refine ⟨hs, fun p _ q _ a b _ _ _ ↦ ?_⟩
    simp only [pepObjective, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
    rw [hlin P.cVal p q a b]
    linarith
  let A : ((I → ℝ) × SymMatrix (I ⊕ I)) →L[ℝ] SymMatrix (I ⊕ I) :=
    -(ContinuousLinearMap.snd ℝ (I → ℝ) (SymMatrix (I ⊕ I)))
  obtain ⟨p₀, hp₀, hpd⟩ := hSlater
  have hpd' : ((0 : SymMatrix (I ⊕ I)) - A p₀).val.PosDef := by
    simpa only [A, _root_.neg_apply, ContinuousLinearMap.coe_snd',
      sub_neg_eq_add, zero_add] using hpd
  exact sdp_ineq_strong_duality_of_slater hconv A 0 hp₀ hpd'

end PEPDuality

end OptimizationDynamics
