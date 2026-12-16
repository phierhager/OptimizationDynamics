/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5

Adapted from ConvexAnalysis/CyclicMonotone.lean in math-convex-analysis,
commit 2b5509fe205cf49a95efe7923a92336dd9cae091 (see [schilly2026b]).
Changes: existing operator and effective-domain subdifferential APIs; direct real epigraph
proofs instead of a separate extended-real convex-function calculus; imports, namespaces,
Lean/mathlib v4.34.1, and provenance annotations.
-/

module

public import OptimizationDynamics.Operator.CyclicMonotone
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Prox.Existence
import OptimizationDynamics.Prox.PotentialUniqueness
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Rockafellar antiderivatives

The supremum of affine chain sums constructs a proper closed convex potential for every
cyclically monotone graph. Its finite values and effective domain use the existing
`subdifferentialOn` representation; no second subdifferential interface is introduced.
The chain construction is adapted from [schilly2026b]. The characterization is the
Hilbert-space form of the cyclic monotonicity theorem in [rockafellar1970b], Section 24.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : SetValuedOperator H} {n : ℕ} {x₀ u₀ : H}

/-- The sum along a chain `x 0, …, x n` with vectors `u i` (in the applications `u i ∈ T (x i)`),
continued to `y`: `∑ i < n, ⟪x (i + 1) - x i, u i⟫ + ⟪y - x n, u n⟫`. -/
def rockafellarChainSum (x u : Fin (n + 1) → H) (y : H) : ℝ :=
  ∑ i : Fin n, ⟪x i.succ - x i.castSucc, u i.castSucc⟫_ℝ + ⟪y - x (Fin.last n), u (Fin.last n)⟫_ℝ

/-- Appending a point `(z, w)` to a chain: the chain sum at `y` is the chain sum at `z` plus
`⟪y - z, w⟫`. -/
theorem rockafellarChainSum_snoc (x u : Fin (n + 1) → H) (z w y : H) :
    rockafellarChainSum (Fin.snoc x z : Fin (n + 2) → H) (Fin.snoc u w) y =
      rockafellarChainSum x u z + ⟪y - z, w⟫_ℝ := by
  simp only [rockafellarChainSum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.succ_castSucc, Fin.succ_last]

/-- Removing the last point of a chain. -/
theorem rockafellarChainSum_eq_init (x u : Fin (n + 2) → H) (y : H) :
    rockafellarChainSum x u y = rockafellarChainSum (Fin.init x) (Fin.init u) (x (Fin.last _)) +
      ⟪y - x (Fin.last _), u (Fin.last _)⟫_ℝ := by
  have h := rockafellarChainSum_snoc (Fin.init x) (Fin.init u) (x (Fin.last _)) (u (Fin.last _)) y
  rwa [Fin.snoc_init_self, Fin.snoc_init_self] at h

/-- Chain sums at two points differ by the last term. -/
theorem rockafellarChainSum_sub_rockafellarChainSum (x u : Fin (n + 1) → H) (y z : H) :
    rockafellarChainSum x u y - rockafellarChainSum x u z = ⟪y - z, u (Fin.last n)⟫_ℝ := by
  simp only [rockafellarChainSum, inner_sub_left]
  ring

/-- The cyclic sum of a family indexed by `Fin (n + 1)` is the chain sum continued to the first
point: the chain `∑ i < n, ⟪x (i + 1) - x i, u i⟫` and the closing term `⟪x 0 - x n, u n⟫`. -/
theorem sum_inner_finRotate_eq_rockafellarChainSum (x u : Fin (n + 1) → H) :
    ∑ i, ⟪x (finRotate (n + 1) i) - x i, u i⟫_ℝ = rockafellarChainSum x u (x 0) := by
  rw [rockafellarChainSum, Fin.sum_univ_castSucc, finRotate_last]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 3
  exact Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]; simp)

/-- Repeating the final point reduces the length of a cyclic monotonicity test. -/
theorem IsNCyclicallyMonotone.of_succ (hA : A.IsNCyclicallyMonotone (n + 1)) :
    A.IsNCyclicallyMonotone n := by
  rcases n with _ | n
  · exact isNCyclicallyMonotone_zero A
  intro x u hu
  have h := @hA (Fin.snoc x (x (Fin.last n))) (Fin.snoc u (u (Fin.last n))) fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hu (Fin.last n)
    · simpa using hu j
  rw [sum_inner_finRotate_eq_rockafellarChainSum, rockafellarChainSum_snoc] at h
  have hzero : (Fin.snoc x (x (Fin.last n)) : Fin (n + 2) → H) 0 = x 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  rw [hzero] at h
  rw [sum_inner_finRotate_eq_rockafellarChainSum]
  simpa [rockafellarChainSum] using h

/-- Cyclic monotonicity at a given length implies it at every shorter length. -/
theorem IsNCyclicallyMonotone.of_le {m : ℕ} (hA : A.IsNCyclicallyMonotone n) (hmn : m ≤ n) :
    A.IsNCyclicallyMonotone m := by
  induction n, hmn using Nat.le_induction with
  | base => exact hA
  | succ k _ ih => exact ih hA.of_succ


/-- The supremum of affine chain sums starting at the fixed graph point `(x₀, u₀)`.
The value may be `+∞`; at a graph base point it is never `-∞`. -/
noncomputable def rockafellarFunction (A : SetValuedOperator H) (x₀ u₀ : H) (y : H) : EReal :=
  ⨆ (n : ℕ) (x : Fin (n + 1) → H) (u : Fin (n + 1) → H)
    (_ : x 0 = x₀ ∧ u 0 = u₀ ∧ ∀ i, u i ∈ A (x i)), (rockafellarChainSum x u y : EReal)

/-- Every admissible affine chain sum lies below the constructed function. -/
theorem rockafellarChainSum_le_rockafellarFunction {x u : Fin (n + 1) → H} (hx : x 0 = x₀)
    (hu : u 0 = u₀) (hA : ∀ i, u i ∈ A (x i)) (y : H) :
    (rockafellarChainSum x u y : EReal) ≤ A.rockafellarFunction x₀ u₀ y :=
  le_iSup_of_le n <| le_iSup_of_le x <| le_iSup_of_le u <| le_iSup_of_le ⟨hx, hu, hA⟩ le_rfl

/-- The length-zero chain supplies an affine minorant everywhere. -/
theorem inner_le_rockafellarFunction (h₀ : u₀ ∈ A x₀) (y : H) :
    ((⟪y - x₀, u₀⟫_ℝ : ℝ) : EReal) ≤ A.rockafellarFunction x₀ u₀ y := by
  have h := rockafellarChainSum_le_rockafellarFunction (n := 0) (x := fun _ ↦ x₀)
    (u := fun _ ↦ u₀) rfl rfl (fun _ ↦ h₀) (A := A) y
  simpa [rockafellarChainSum] using h

/-- In particular, the antiderivative is never negative infinity at a graph base point. -/
theorem rockafellarFunction_ne_bot (h₀ : u₀ ∈ A x₀) (y : H) :
    A.rockafellarFunction x₀ u₀ y ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (inner_le_rockafellarFunction h₀ y)).ne'

/-- Cyclic monotonicity normalizes the antiderivative to zero at its base point. -/
theorem IsCyclicallyMonotone.rockafellarFunction_self (hA : A.IsCyclicallyMonotone)
    (h₀ : u₀ ∈ A x₀) : A.rockafellarFunction x₀ u₀ x₀ = 0 := by
  refine le_antisymm (iSup_le fun n ↦ iSup_le fun x ↦ iSup_le fun u ↦ iSup_le fun h ↦ ?_) ?_
  · have hc := hA (n + 1) h.2.2
    rw [sum_inner_finRotate_eq_rockafellarChainSum, h.1] at hc
    exact EReal.coe_nonpos.mpr hc
  · simpa using inner_le_rockafellarFunction h₀ x₀

/-- Each chain contributes a continuous affine function, hence a convex epigraph. -/
theorem convexOn_rockafellarChainSum (x u : Fin (n + 1) → H) :
    ConvexOn ℝ univ (rockafellarChainSum x u) := by
  refine ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [rockafellarChainSum, smul_eq_mul]
  have he : a • y + b • z - x (Fin.last n) =
      a • (y - x (Fin.last n)) + b • (z - x (Fin.last n)) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination (-∑ i : Fin n, ⟪x i.succ - x i.castSucc, u i.castSucc⟫_ℝ) * hab

/-- The epigraph of the finite-valued representation is the intersection of the affine
chain epigraphs. This identity allows a nonclosed effective domain. -/
theorem rockafellarFunction_epigraph (h₀ : u₀ ∈ A x₀) :
    {p : H × ℝ | A.rockafellarFunction x₀ u₀ p.1 < ⊤ ∧
      (A.rockafellarFunction x₀ u₀ p.1).toReal ≤ p.2} =
    ⋂ (n : ℕ) (x : Fin (n + 1) → H) (u : Fin (n + 1) → H)
      (_ : x 0 = x₀ ∧ u 0 = u₀ ∧ ∀ i, u i ∈ A (x i)),
      {p : H × ℝ | rockafellarChainSum x u p.1 ≤ p.2} := by
  ext p
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨hfin, hle⟩ n x u h
    apply EReal.coe_le_coe_iff.mp
    have hc := rockafellarChainSum_le_rockafellarFunction h.1 h.2.1 h.2.2 p.1
    rw [← EReal.coe_toReal hfin.ne (rockafellarFunction_ne_bot h₀ p.1)] at hc
    exact hc.trans (EReal.coe_le_coe_iff.mpr hle)
  · intro h
    have hle : A.rockafellarFunction x₀ u₀ p.1 ≤ (p.2 : EReal) :=
      iSup_le fun n ↦ iSup_le fun x ↦ iSup_le fun u ↦ iSup_le fun hxu ↦
        EReal.coe_le_coe_iff.mpr (h n x u hxu)
    have hfin : A.rockafellarFunction x₀ u₀ p.1 < ⊤ := hle.trans_lt (EReal.coe_lt_top _)
    refine ⟨hfin, EReal.coe_le_coe_iff.mp ?_⟩
    rwa [EReal.coe_toReal hfin.ne (rockafellarFunction_ne_bot h₀ p.1)]

/-- The constructed effective-domain representation is convex. -/
theorem convexOn_rockafellarFunction (h₀ : u₀ ∈ A x₀) :
    ConvexOn ℝ {y | A.rockafellarFunction x₀ u₀ y < ⊤}
      (fun y ↦ (A.rockafellarFunction x₀ u₀ y).toReal) := by
  apply convexOn_of_convex_epigraph
  change Convex ℝ {p : H × ℝ | A.rockafellarFunction x₀ u₀ p.1 < ⊤ ∧
    (A.rockafellarFunction x₀ u₀ p.1).toReal ≤ p.2}
  rw [rockafellarFunction_epigraph h₀]
  refine convex_iInter fun n ↦ convex_iInter fun x ↦ convex_iInter fun u ↦
    convex_iInter fun _ ↦ ?_
  simpa only [mem_univ, true_and] using (convexOn_rockafellarChainSum x u).convex_epigraph

/-- The full epigraph is closed, including across boundaries of the effective domain. -/
theorem isClosed_epigraph_rockafellarFunction (h₀ : u₀ ∈ A x₀) :
    IsClosed {p : H × ℝ | A.rockafellarFunction x₀ u₀ p.1 < ⊤ ∧
      (A.rockafellarFunction x₀ u₀ p.1).toReal ≤ p.2} := by
  rw [rockafellarFunction_epigraph h₀]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun x ↦ isClosed_iInter fun u ↦
    isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_snd
  unfold rockafellarChainSum
  fun_prop

/-- Appending a graph point to every chain gives its subgradient inequality at that point. -/
theorem IsCyclicallyMonotone.mem_subdifferentialOn_rockafellarFunction
    (hA : A.IsCyclicallyMonotone) (h₀ : u₀ ∈ A x₀) {x u : H} (hu : u ∈ A x) :
    u ∈ subdifferentialOn (fun y ↦ (A.rockafellarFunction x₀ u₀ y).toReal)
      {y | A.rockafellarFunction x₀ u₀ y < ⊤} x := by
  let F := A.rockafellarFunction x₀ u₀
  have key (y : H) : F x + ((⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ F y := by
    have hb : ((⟪y - x, u⟫_ℝ : ℝ) : EReal) ≠ ⊥ ∨ F y ≠ ⊥ := .inl (EReal.coe_ne_bot _)
    have ht : ((⟪y - x, u⟫_ℝ : ℝ) : EReal) ≠ ⊤ ∨ F y ≠ ⊤ := .inl (EReal.coe_ne_top _)
    refine (EReal.le_sub_iff_add_le hb ht).mp ?_
    refine iSup_le fun n ↦ iSup_le fun c ↦ iSup_le fun d ↦ iSup_le fun h ↦ ?_
    refine (EReal.le_sub_iff_add_le hb ht).mpr ?_
    rw [← EReal.coe_add, ← rockafellarChainSum_snoc]
    refine rockafellarChainSum_le_rockafellarFunction ?_ ?_ (fun i ↦ ?_) y
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h.1
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h.2.1
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hu
      · simpa using h.2.2 j
  have hbase := key x₀
  rw [show F x₀ = 0 from hA.rockafellarFunction_self h₀] at hbase
  have hx : F x < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, EReal.top_add_coe, top_le_iff] at hbase
    exact EReal.zero_ne_top hbase
  refine ⟨hx, fun y hy ↦ ?_⟩
  have h := key y
  have hcoe (z : H) (hz : F z < ⊤) : F z = ((F z).toReal : EReal) :=
    (EReal.coe_toReal hz.ne (rockafellarFunction_ne_bot h₀ z)).symm
  rw [hcoe x hx, hcoe y hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rwa [real_inner_comm] at h

/-- The explicit antiderivative constructs a normalized proper closed convex potential.
This differs from [schilly2026b] by using real values on their effective domain and the
repository's existing subdifferential, rather than a separate extended-real function calculus. -/
@[main_result, cite schilly2026b (relation := adapted)]
theorem IsCyclicallyMonotone.rockafellar_spec (hA : A.IsCyclicallyMonotone)
    (h₀ : u₀ ∈ A x₀) :
    let F := A.rockafellarFunction x₀ u₀
    let s := {y | F y < ⊤}
    let f := fun y ↦ (F y).toReal
    x₀ ∈ s ∧ f x₀ = 0 ∧ ConvexOn ℝ s f ∧
      IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} ∧ A ≤ subdifferentialOn f s := by
  have hzero := hA.rockafellarFunction_self h₀
  exact ⟨by simp [hzero], by simp [hzero], convexOn_rockafellarFunction h₀,
    isClosed_epigraph_rockafellarFunction h₀,
    fun _ _ hu ↦ hA.mem_subdifferentialOn_rockafellarFunction h₀ hu⟩

/-- Rockafellar containment constructs a proper closed convex potential for every cyclically
monotone graph, including the empty graph. This differs from [rockafellar1970b], Section 24,
by allowing arbitrary real inner product spaces and using the existing effective-domain API. -/
@[main_result, cite rockafellar1970b "Section 24" (relation := adapted)]
theorem IsCyclicallyMonotone.exists_subset_subdifferentialOn (hA : A.IsCyclicallyMonotone) :
    ∃ (f : H → ℝ) (s : Set H), ConvexOn ℝ s f ∧ s.Nonempty ∧
      IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} ∧ A ≤ subdifferentialOn f s := by
  by_cases hne : ∃ x, (A x).Nonempty
  · obtain ⟨x₀, u₀, h₀⟩ := hne
    obtain ⟨hx, -, hc, hepi, hsub⟩ := hA.rockafellar_spec h₀
    exact ⟨_, _, hc, ⟨x₀, hx⟩, hepi, hsub⟩
  · push Not at hne
    refine ⟨fun _ ↦ 0, univ, convexOn_const _ convex_univ, univ_nonempty, ?_, ?_⟩
    · simpa only [mem_univ, true_and] using isClosed_le continuous_const continuous_snd
    · intro x u hu
      simp only [hne x, mem_empty_iff_false] at hu

/-- Cyclic monotonicity is exactly containment in a proper closed convex subdifferential.
This differs from [rockafellar1970b], Section 24, by using arbitrary real inner product spaces
and representing extended-real functions by their finite values and effective domains. -/
@[main_result, cite rockafellar1970b "Section 24" (relation := adapted)]
theorem isCyclicallyMonotone_iff_exists_subset_subdifferentialOn :
    A.IsCyclicallyMonotone ↔ ∃ (f : H → ℝ) (s : Set H), ConvexOn ℝ s f ∧ s.Nonempty ∧
      IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} ∧ A ≤ subdifferentialOn f s :=
  ⟨IsCyclicallyMonotone.exists_subset_subdifferentialOn, fun ⟨f, s, _, _, _, h⟩ ↦
    (isCyclicallyMonotone_subdifferentialOn f s).mono h⟩

/-- A maximally cyclically monotone graph is the constructed proper closed convex
subdifferential. No completeness is needed in this direction. -/
@[main_result, folklore]
theorem IsMaximallyCyclicallyMonotone.exists_eq_subdifferentialOn
    (hA : A.IsMaximallyCyclicallyMonotone) :
    ∃ (f : H → ℝ) (s : Set H), ConvexOn ℝ s f ∧ s.Nonempty ∧
      IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} ∧ A = subdifferentialOn f s := by
  obtain ⟨f, s, hf, hne, hepi, hsub⟩ := hA.1.exists_subset_subdifferentialOn
  exact ⟨f, s, hf, hne, hepi, le_antisymm hsub
    (hA.2 hsub (isCyclicallyMonotone_subdifferentialOn f s))⟩

/-- An arbitrary maximal monotone graph is a proper closed convex subdifferential whenever
it additionally satisfies cyclic monotonicity. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.exists_eq_subdifferentialOn (hA : A.IsMaximallyMonotone)
    (hc : A.IsCyclicallyMonotone) :
    ∃ (f : H → ℝ) (s : Set H), ConvexOn ℝ s f ∧ s.Nonempty ∧
      IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} ∧ A = subdifferentialOn f s :=
  (hA.isMaximallyCyclicallyMonotone hc).exists_eq_subdifferentialOn

/-- On a Hilbert space, a proper closed convex subdifferential is maximally cyclically
monotone, using the existing proximal attainment theorem. -/
@[main_result, folklore]
theorem isMaximallyCyclicallyMonotone_subdifferentialOn [CompleteSpace H]
    {f : H → ℝ} {s : Set H} (hf : ConvexOn ℝ s f) (hne : s.Nonempty)
    (hepi : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2}) :
    (subdifferentialOn f s).IsMaximallyCyclicallyMonotone :=
  (isMaximallyMonotone_subdifferentialOn hf hne hepi).isMaximallyCyclicallyMonotone
    (isCyclicallyMonotone_subdifferentialOn f s)

/-- Rockafellar's graph characterization on an arbitrary real Hilbert space. This differs from
[rockafellar1970b], Section 24, by its Hilbert-space generality and effective-domain
representation; the witness is constructed by chain sums, and the converse uses proximal
attainment. No antiderivative or resolvent is an input. -/
@[main_result, cite rockafellar1970b "Section 24" (relation := adapted)]
theorem isMaximallyCyclicallyMonotone_iff_exists_eq_subdifferentialOn [CompleteSpace H] :
    A.IsMaximallyCyclicallyMonotone ↔
      ∃ (f : H → ℝ) (s : Set H), ConvexOn ℝ s f ∧ s.Nonempty ∧
        IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} ∧ A = subdifferentialOn f s :=
  ⟨IsMaximallyCyclicallyMonotone.exists_eq_subdifferentialOn,
    fun ⟨_, _, hf, hne, hepi, he⟩ ↦ he ▸
      isMaximallyCyclicallyMonotone_subdifferentialOn hf hne hepi⟩

/-- Rockafellar's antiderivative of a proper closed convex subdifferential recovers both the
effective domain and the objective normalized at the base point. This differs from
[schilly2026b] by expressing recovery through the existing effective-domain representation.
Outside that domain the constructed function is positive infinity. -/
@[main_result, cite schilly2026b (relation := adapted)]
theorem rockafellarFunction_subdifferentialOn [CompleteSpace H]
    {f : H → ℝ} {s : Set H} (hf : ConvexOn ℝ s f) (hs : s.Nonempty)
    (hepi : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2})
    (h₀ : u₀ ∈ subdifferentialOn f s x₀) :
    let F := (subdifferentialOn f s).rockafellarFunction x₀ u₀
    {y | F y < ⊤} = s ∧ ∀ y ∈ s, F y = ((f y - f x₀ : ℝ) : EReal) := by
  have hA := isCyclicallyMonotone_subdifferentialOn f s
  obtain ⟨hx0, hzero, hc, hclosed, hsub⟩ := hA.rockafellar_spec h₀
  obtain ⟨c, hdom, hval⟩ := Prox.exists_eq_add_const_of_subdifferentialOn_subset
    hf hs hepi hc ⟨x₀, hx0⟩ hclosed hsub
  have hcval : c = f x₀ := by
    have h := hval x₀ h₀.1
    change ((subdifferentialOn f s).rockafellarFunction x₀ u₀ x₀).toReal = 0 at hzero
    rw [hzero] at h
    linarith
  refine ⟨hdom.symm, fun y hy ↦ ?_⟩
  have hfin : (subdifferentialOn f s).rockafellarFunction x₀ u₀ y < ⊤ := by
    have hmem : y ∈ {z | (subdifferentialOn f s).rockafellarFunction x₀ u₀ z < ⊤} :=
      hdom ▸ hy
    exact hmem
  have hreal : ((subdifferentialOn f s).rockafellarFunction x₀ u₀ y).toReal = f y - f x₀ := by
    have h := hval y hy
    rw [hcval] at h
    linarith
  rw [← EReal.coe_toReal hfin.ne (rockafellarFunction_ne_bot h₀ y), hreal]

end OptimizationDynamics.SetValuedOperator
