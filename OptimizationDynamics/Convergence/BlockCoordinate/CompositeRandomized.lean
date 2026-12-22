/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.BlockGradient
public import OptimizationDynamics.Dynamics.GradientDescent
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import OptimizationDynamics.Convergence.BlockCoordinate.Gradient
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.BlockSmoothGradient
import OptimizationDynamics.Prox.Existence

/-!
# Composite randomized block-coordinate descent, importance sampling, and adaptive restarts (`5.11`)

Formalizes the remaining randomized block-coordinate descent theory on `PiLp 2 E` over arbitrary
finite products of arbitrary real Hilbert spaces `E i` (no finite dimension required):

- **Importance sampling**: `importanceWeights L α i = L i ^ α / ∑ j, L j ^ α`, the corresponding
  `importancePMF`, and exact optimality of `α = 1` (`sum_le_of_weighted_bound`).
- **Composite proximal BCD (`[richtarik2014]`)**: handles `Φ(x) = f(x) + ∑ i, ψ i (x i)` over
  product constraints `∀ i, x i ∈ C i` with convex (possibly nonsmooth) `ψ i`. Reuses
  `OptimizationDynamics.Prox.proximalPoints_nonempty` to construct exact block-prox maps on
  complete Hilbert blocks (`exists_blockProxStep`).
- **Sharper weighted-radius convex and linear rates (`[richtarik2014]`)**: proves
  `𝔼[Φ(x_k) - Φ x*] ≤ 2 * max ((Φ x₀ - Φ x*) / p_min) R_w² / (k + 2 / p_min)` using the weighted
  distance `R_w² = ∑ i, (L i / p_i) * ‖x_i - x*_i‖²` (`composite_randomized_bcd_convex_rate`),
  geometric linear convergence `(1 - min p_min μ_w)^k` under weighted strong convexity
  (`composite_randomized_bcd_strong_convex_rate`), and the optimal `α = 1` importance-sampled rate
  `(1 - μ / ∑ L_j)^k` (`composite_randomized_bcd_importance_strong_convex_rate`).
- **History-dependent adaptive restart (`[fercoq2019]`)**: defines `adaptiveBlockEpochStop` and
  `adaptiveBlockRestartPath` driven by an arbitrary computable history-dependent trigger predicate
  (requiring no PL modulus `μ`), proves finite-prefix adaptedness, and establishes the exact
  optional-stopping discounted contraction
  `𝔼[(1 - μ / C)⁻¹ ^ τ * (f(x_τ) - fmin)] ≤ f(x₀) - fmin`
  (`adaptive_block_restart_discounted_pl_le`) and multi-epoch geometric decay
  (`adaptive_block_restart_pl_rate`).
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics

/-! ### Importance sampling distributions -/

section ImportanceSampling

variable {ι : Type*} [Fintype ι]

/-- Parametric importance-sampling weights `p_i(α) = L_i^α / ∑_j L_j^α`. -/
noncomputable def importanceWeights (L : ι → ℝ) (α : ℝ) (i : ι) : ℝ :=
  L i ^ α / ∑ j, L j ^ α

@[original, nolint taxonomy]
theorem importanceWeights_pos [Nonempty ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) (i : ι) :
    0 < importanceWeights L α i := by
  refine div_pos (Real.rpow_pos_of_pos (hL i) α) ?_
  exact Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hL j) α) Finset.univ_nonempty

@[original, nolint taxonomy]
theorem importanceWeights_sum_one [Nonempty ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) :
    ∑ i, importanceWeights L α i = 1 := by
  have hsum : 0 < ∑ j, L j ^ α :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hL j) α) Finset.univ_nonempty
  simp only [importanceWeights, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Exact ratio `L_i / p_i(α) = (∑_j L_j^α) * L_i^(1 - α)` for importance sampling. -/
@[original, nolint taxonomy]
theorem importanceWeights_ratio_eq [Nonempty ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) (i : ι) :
    L i / importanceWeights L α i = (∑ j, L j ^ α) * L i ^ (1 - α) := by
  have hsum : (∑ j, L j ^ α) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hL j) α) Finset.univ_nonempty).ne'
  have hp : L i ^ α ≠ 0 := (Real.rpow_pos_of_pos (hL i) α).ne'
  have hpow : L i = L i ^ α * L i ^ (1 - α) := by
    rw [← Real.rpow_add (hL i)]; simp
  dsimp only [importanceWeights]
  field_simp [hsum, hp]
  exact hpow

/-- The `α`-importance sampling probability mass function `p_i = L_i^α / ∑_j L_j^α`. -/
noncomputable def importancePMF [Nonempty ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (α : ℝ) : PMF ι :=
  ⟨fun i ↦ ENNReal.ofReal (importanceWeights L α i), by
    have hsum : ∑ i, ENNReal.ofReal (importanceWeights L α i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (importanceWeights_pos hL α i).le),
        importanceWeights_sum_one hL α, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp, original, nolint taxonomy]
theorem importancePMF_toReal [Nonempty ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (α : ℝ) (i : ι) :
    (importancePMF L hL α i).toReal = importanceWeights L α i := by
  change (ENNReal.ofReal (importanceWeights L α i)).toReal = importanceWeights L α i
  exact ENNReal.toReal_ofReal (importanceWeights_pos hL α i).le

@[original, nolint taxonomy]
theorem importancePMF_toReal_pos [Nonempty ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (α : ℝ) (i : ι) :
    0 < (importancePMF L hL α i).toReal := by
  rw [importancePMF_toReal]
  exact importanceWeights_pos hL α i

/-- **Optimality of `α = 1` importance sampling.** For any PMF `p` and constant `C` with
`L_i ≤ C * p_i` for every block `i`, we have `∑_i L_i ≤ C`, with equality attained by
`importancePMF L hL 1`. -/
@[original, nolint taxonomy]
theorem sum_le_of_weighted_bound {L : ι → ℝ} (p : PMF ι) {C : ℝ}
    (hweight : ∀ i, L i ≤ C * (p i).toReal) : ∑ i, L i ≤ C := by
  have hp : ∑ i, (p i).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun i _ ↦ (p.apply_lt_top i).ne), h, ENNReal.toReal_one]
  calc ∑ i, L i ≤ ∑ i, C * (p i).toReal := Finset.sum_le_sum fun i _ ↦ hweight i
    _ = C * ∑ i, (p i).toReal := by rw [← Finset.mul_sum]
    _ = C := by rw [hp, mul_one]

@[original, nolint taxonomy]
theorem importancePMF_one_weighted_eq [Nonempty ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) (i : ι) :
    L i = (∑ j, L j) * (importancePMF L hL 1 i).toReal := by
  have hsum : (∑ j, L j) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ hL j) Finset.univ_nonempty).ne'
  simp only [importancePMF_toReal, importanceWeights, Real.rpow_one]
  field_simp [hsum]

end ImportanceSampling

/-! ### Composite block-proximal operator and existence -/

section CompositeBCD

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Separable composite objective `Φ(x) = f(x) + ∑_i ψ_i(x_i)` on `PiLp 2 E`. -/
def compositeObj (f : PiLp 2 E → ℝ) (ψ : ∀ i, E i → ℝ) (x : PiLp 2 E) : ℝ :=
  f x + ∑ i, ψ i (x i)

/-- Single-block proximal-gradient update replacing block `i` of `x` with `T i x`. -/
noncomputable def blockProxStep (T : ∀ i, PiLp 2 E → E i) (i : ι) (x : PiLp 2 E) : PiLp 2 E :=
  x + PiLp.single 2 i (T i x - x i)

omit [Fintype ι] [(i : ι) → InnerProductSpace ℝ (E i)] in
@[simp, original, nolint taxonomy]
lemma blockProxStep_apply_same (T : ∀ i, PiLp 2 E → E i) (i : ι) (x : PiLp 2 E) :
    blockProxStep T i x i = T i x := by
  simp [blockProxStep]

omit [Fintype ι] [(i : ι) → InnerProductSpace ℝ (E i)] in
@[original, nolint taxonomy]
lemma blockProxStep_apply_ne (T : ∀ i, PiLp 2 E → E i) (i : ι) (x : PiLp 2 E)
    {j : ι} (hji : j ≠ i) : blockProxStep T i x j = x j := by
  simp [blockProxStep, PiLp.single_eq_of_ne 2 hji]

omit [Fintype ι] [(i : ι) → InnerProductSpace ℝ (E i)] in
@[original, nolint taxonomy]
lemma blockProxStep_mem {C : ∀ i, Set (E i)} {T : ∀ i, PiLp 2 E → E i}
    (hmem : ∀ i x, (∀ j, x j ∈ C j) → T i x ∈ C i)
    (i : ι) {x : PiLp 2 E} (hx : ∀ j, x j ∈ C j) (j : ι) :
    blockProxStep T i x j ∈ C j := by
  by_cases hj : j = i
  · subst hj; simpa [blockProxStep_apply_same] using hmem j x hx
  · simpa [blockProxStep_apply_ne T i x hj] using hx j

/-- Random block-proximal trajectory driven by a sequence of sampled blocks `ω : ℕ → ι`. -/
noncomputable def blockProxPath (T : ∀ i, PiLp 2 E → E i) (x₀ : PiLp 2 E) (ω : ℕ → ι)
    (n : ℕ) : PiLp 2 E :=
  Nat.rec x₀ (fun k prev ↦ blockProxStep T (ω k) prev) n

omit [Fintype ι] [(i : ι) → InnerProductSpace ℝ (E i)] in
private lemma blockProxPath_zero (T : ∀ i, PiLp 2 E → E i) (x₀ : PiLp 2 E) (ω : ℕ → ι) :
    blockProxPath T x₀ ω 0 = x₀ := rfl

omit [Fintype ι] [(i : ι) → InnerProductSpace ℝ (E i)] in
private lemma blockProxPath_succ (T : ∀ i, PiLp 2 E → E i) (x₀ : PiLp 2 E) (ω : ℕ → ι) (n : ℕ) :
    blockProxPath T x₀ ω (n + 1) = blockProxStep T (ω n) (blockProxPath T x₀ ω n) := rfl

private noncomputable def blockProxPrefix (T : ∀ i, PiLp 2 E → E i) (x₀ : PiLp 2 E) :
    (n : ℕ) → (Fin n → ι) → PiLp 2 E
  | 0, _ => x₀
  | n + 1, u => blockProxStep T (u (Fin.last n)) (blockProxPrefix T x₀ n (Fin.init u))

omit [Fintype ι] [(i : ι) → InnerProductSpace ℝ (E i)] in
private lemma blockProxPath_eq_prefix (T : ∀ i, PiLp 2 E → E i) (x₀ : PiLp 2 E)
    (ω : ℕ → ι) (n : ℕ) :
    blockProxPath T x₀ ω n = blockProxPrefix T x₀ n (ω ∘ Fin.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockProxPath_succ, blockProxPrefix, ih]
    rfl

/-- Exact composite block-prox optimality specification: for each block `i` and feasible `x`,
`T i x ∈ C i` minimizes `y ↦ ⟪g x i, y - x i⟫ + (L i / 2) ‖y - x i‖² + ψ i y` over `C i`. -/
def IsBlockProxMap (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E) (ψ : ∀ i, E i → ℝ)
    (C : ∀ i, Set (E i)) (T : ∀ i, PiLp 2 E → E i) : Prop :=
  (∀ i x, (∀ j, x j ∈ C j) → T i x ∈ C i) ∧
  (∀ i x, (∀ j, x j ∈ C j) → ∀ y ∈ C i,
    ⟪g x i, T i x - x i⟫_ℝ + L i / 2 * ‖T i x - x i‖ ^ 2 + ψ i (T i x) ≤
      ⟪g x i, y - x i⟫_ℝ + L i / 2 * ‖y - x i‖ ^ 2 + ψ i y)

omit [Fintype ι] [DecidableEq ι] in
/-- **Existence of composite block-proximal operators (`5.11`, `[richtarik2014]`).** On any finite
product of complete real Hilbert spaces `E i`, proper closed convex `ψ i` on nonempty closed convex
`C i` with `L i > 0` admit an exact block-prox operator, constructed directly from
`OptimizationDynamics.Prox.proximalPoints_nonempty`. -/
@[original, nolint taxonomy]
theorem exists_blockProxMap [∀ i, CompleteSpace (E i)]
    {L : ι → ℝ} (hL : ∀ i, 0 < L i) (g : PiLp 2 E → PiLp 2 E)
    {ψ : ∀ i, E i → ℝ} {C : ∀ i, Set (E i)}
    (hψ : ∀ i, ConvexOn ℝ (C i) (ψ i)) (hne : ∀ i, (C i).Nonempty)
    (hepi : ∀ i, IsClosed {p : E i × ℝ | p.1 ∈ C i ∧ ψ i p.1 ≤ p.2}) :
    ∃ T : ∀ i, PiLp 2 E → E i, IsBlockProxMap L g ψ C T := by
  have hpoint : ∀ i x, ∃ y ∈ C i, ∀ u ∈ C i,
      ⟪g x i, y - x i⟫_ℝ + L i / 2 * ‖y - x i‖ ^ 2 + ψ i y ≤
        ⟪g x i, u - x i⟫_ℝ + L i / 2 * ‖u - x i‖ ^ 2 + ψ i u := by
    intro i x
    let z : E i := x i - (L i)⁻¹ • g x i
    obtain ⟨y, hyC, hymin⟩ := Prox.proximalPoints_nonempty (hψ i) (hne i) (hepi i)
      (inv_pos.2 (hL i)) (z := z)
    refine ⟨y, hyC, fun u hu ↦ ?_⟩
    have hcomp : ∀ w : E i, Prox.proximalObjective (L i)⁻¹ (ψ i) z w =
        ⟪g x i, w - x i⟫_ℝ + L i / 2 * ‖w - x i‖ ^ 2 + ψ i w +
          (2 * L i)⁻¹ * ‖g x i‖ ^ 2 := fun w ↦ by
      have hdiff : w - z = (w - x i) + (L i)⁻¹ • g x i := by dsimp [z]; abel
      have hLi : L i ≠ 0 := (hL i).ne'
      have hsq : L i / 2 * ‖w - z‖ ^ 2 =
          L i / 2 * ‖w - x i‖ ^ 2 + ⟪g x i, w - x i⟫_ℝ + (2 * L i)⁻¹ * ‖g x i‖ ^ 2 := by
        rw [hdiff, norm_add_sq_real, inner_smul_right, real_inner_comm (w - x i) (g x i),
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hL i)), mul_pow]
        field_simp [hLi]
      change ψ i w + ((L i)⁻¹)⁻¹ * ‖w - z‖ ^ 2 / 2 = _
      rw [inv_inv]
      have : L i * ‖w - z‖ ^ 2 / 2 = L i / 2 * ‖w - z‖ ^ 2 := by ring
      rw [this, hsq]
      ring
    have hle : Prox.proximalObjective (L i)⁻¹ (ψ i) z y ≤
        Prox.proximalObjective (L i)⁻¹ (ψ i) z u := isMinOn_iff.mp hymin u hu
    rw [hcomp y, hcomp u] at hle
    linarith
  choose T hTmem hTmin using hpoint
  exact ⟨T, fun i x _ ↦ hTmem i x, fun i x _ u hu ↦ hTmin i x u hu⟩

/-- Pathwise objective descent of one composite block-proximal step. -/
@[original, nolint taxonomy]
theorem blockProxStep_composite_le {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : ι → ℝ} {ψ : ∀ i, E i → ℝ} {C : ∀ i, Set (E i)} {T : ∀ i, PiLp 2 E → E i}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hT : IsBlockProxMap L g ψ C T) (i : ι) {x : PiLp 2 E} (hx : ∀ j, x j ∈ C j) :
    compositeObj f ψ (blockProxStep T i x) ≤ compositeObj f ψ x := by
  have hs := blockGradient_slice_objective_le hF (fun j ↦ (hL j).le) hLip i x (T i x - x i)
  have hsum : ∑ j, ψ j (blockProxStep T i x j) - ∑ j, ψ j (x j) =
      ψ i (T i x) - ψ i (x i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [blockProxStep_apply_same]
    · intro j _ hji; simp [blockProxStep_apply_ne T i x hji]
    · simp
  have hopt := hT.2 i x hx (x i) (hx i)
  simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add] at hopt
  dsimp only [compositeObj, blockProxStep] at hsum ⊢
  linarith

/-- One-step expected composite decrease parameterized by any `t ∈ [0, p_min]` and comparator
`xStar`, using the exact weighted squared distance `∑_i (L_i / p_i) ‖x_i - x*_i‖²`. -/
private theorem expected_blockProxStep_le {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : ι → ℝ} {ψ : ∀ i, E i → ℝ} {C : ∀ i, Set (E i)} {T : ∀ i, PiLp 2 E → E i}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hψ : ∀ i, ConvexOn ℝ (C i) (ψ i)) (hT : IsBlockProxMap L g ψ C T)
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal) {t : ℝ} (ht0 : 0 ≤ t)
    (htp : ∀ i, t ≤ (p i).toReal)
    {x xStar : PiLp 2 E} (hx : ∀ j, x j ∈ C j) (hxs : ∀ j, xStar j ∈ C j) :
    ∑ i, (p i).toReal * (compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ xStar) ≤
      (compositeObj f ψ x - compositeObj f ψ xStar) +
        t * (⟪g x, xStar - x⟫_ℝ + ∑ i, (ψ i (xStar i) - ψ i (x i))) +
        t ^ 2 / 2 * ∑ i, (L i / (p i).toReal) * ‖xStar i - x i‖ ^ 2 := by
  have hp_sum : ∑ i, (p i).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun i _ ↦ (p.apply_lt_top i).ne), h, ENNReal.toReal_one]
  have hcomp : ∀ i : ι,
      compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ x ≤
        (t / (p i).toReal) * (⟪g x i, xStar i - x i⟫_ℝ + (ψ i (xStar i) - ψ i (x i))) +
          L i / 2 * (t / (p i).toReal) ^ 2 * ‖xStar i - x i‖ ^ 2 := by
    intro i
    let ti : ℝ := t / (p i).toReal
    have hti0 : 0 ≤ ti := div_nonneg ht0 (hp i).le
    have hti1 : ti ≤ 1 := (div_le_one (hp i)).2 (htp i)
    let u : E i := (1 - ti) • x i + ti • xStar i
    have hu : u ∈ C i := (hψ i).1 (hx i) (hxs i) (sub_nonneg.2 hti1) hti0 (by ring)
    have hs := blockGradient_slice_objective_le hF (fun j ↦ (hL j).le) hLip i x (T i x - x i)
    have hsum_ψ : ∑ j, ψ j (blockProxStep T i x j) - ∑ j, ψ j (x j) =
        ψ i (T i x) - ψ i (x i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [blockProxStep_apply_same]
      · intro j _ hji; simp [blockProxStep_apply_ne T i x hji]
      · simp
    have hopt := hT.2 i x hx u hu
    have hdu : u - x i = ti • (xStar i - x i) := by
      dsimp only [u]; rw [sub_smul, one_smul, smul_sub]; abel
    have hcv : ψ i u ≤ (1 - ti) * ψ i (x i) + ti * ψ i (xStar i) := by
      simpa only [smul_eq_mul] using (hψ i).2 (hx i) (hxs i) (sub_nonneg.2 hti1) hti0 (by ring)
    have hnorm_u : ‖u - x i‖ ^ 2 = ti ^ 2 * ‖xStar i - x i‖ ^ 2 := by
      rw [hdu, norm_smul, Real.norm_of_nonneg hti0, mul_pow]
    have hin_u : ⟪g x i, u - x i⟫_ℝ = ti * ⟪g x i, xStar i - x i⟫_ℝ := by
      rw [hdu, inner_smul_right]
    dsimp only [compositeObj, blockProxStep] at hsum_ψ ⊢
    rw [hin_u, hnorm_u] at hopt
    nlinarith
  have hweighted :
      ∑ i, (p i).toReal * (compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ x) ≤
        t * (⟪g x, xStar - x⟫_ℝ + ∑ i, (ψ i (xStar i) - ψ i (x i))) +
          t ^ 2 / 2 * ∑ i, (L i / (p i).toReal) * ‖xStar i - x i‖ ^ 2 := by
    calc ∑ i, (p i).toReal * (compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ x)
        ≤ ∑ i, (p i).toReal *
            ((t / (p i).toReal) * (⟪g x i, xStar i - x i⟫_ℝ + (ψ i (xStar i) - ψ i (x i))) +
              L i / 2 * (t / (p i).toReal) ^ 2 * ‖xStar i - x i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcomp i) (hp i).le
      _ = ∑ i, (t * (⟪g x i, xStar i - x i⟫_ℝ + (ψ i (xStar i) - ψ i (x i))) +
            t ^ 2 / 2 * ((L i / (p i).toReal) * ‖xStar i - x i‖ ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hpi : (p i).toReal ≠ 0 := (hp i).ne'
            field_simp [hpi]
      _ = t * (⟪g x, xStar - x⟫_ℝ + ∑ i, (ψ i (xStar i) - ψ i (x i))) +
            t ^ 2 / 2 * ∑ i, (L i / (p i).toReal) * ‖xStar i - x i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            PiLp.inner_apply]
          rfl
  have hshift :
      ∑ i, (p i).toReal * (compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ xStar) =
        (compositeObj f ψ x - compositeObj f ψ xStar) +
          ∑ i, (p i).toReal * (compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ x) := by
    have : ∀ i, compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ xStar =
        (compositeObj f ψ x - compositeObj f ψ xStar) +
          (compositeObj f ψ (blockProxStep T i x) - compositeObj f ψ x) := fun i ↦ by ring
    simp_rw [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  linarith

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Sharper weighted-radius convex rate for composite randomized block-coordinate descent
(`5.11`, `[richtarik2014]`).** For any separable convex composite objective
`Φ(x) = f(x) + ∑_i ψ_i(x_i)` over product constraints `∀ i, x i ∈ C i` on arbitrary finite
products of real Hilbert spaces, any fixed positive sampling PMF `p` with `0 < p_min ≤ p_i`, and
any weighted sublevel radius bound `∑_i (L_i / p_i) ‖x_i - x*_i‖² ≤ R_w²`, the actual sampled
block-proximal path satisfies
`𝔼[Φ(x_k) - Φ(x*)] ≤ 2 * max ((Φ(x₀) - Φ(x*)) / p_min) R_w² / (k + 2 / p_min)`.
In particular, `α = 1` importance sampling replaces `m * L_max` by `∑_i L_i`. This differs from
`[richtarik2014]` by working on arbitrary (possibly infinite-dimensional) real Hilbert blocks with
the repo's finite-prefix product law `Measure.infinitePi`. -/
@[main_result, cite richtarik2014 "Theorem 1 (Convex composite randomized BCD rate)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "O(R_w^2 / (k + 2/p_min)) composite expected gap with weighted radius R_w")]
theorem composite_randomized_bcd_convex_rate
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    {ψ : ∀ i, E i → ℝ} {C : ∀ i, Set (E i)} {T : ∀ i, PiLp 2 E → E i}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hψ : ∀ i, ConvexOn ℝ (C i) (ψ i))
    (hT : IsBlockProxMap L g ψ C T)
    (p : PMF ι) {p_min R_w : ℝ} (hpmin : 0 < p_min) (hp_lb : ∀ i, p_min ≤ (p i).toReal)
    {x₀ xStar : PiLp 2 E} (hx₀ : ∀ j, x₀ j ∈ C j) (hxs : ∀ j, xStar j ∈ C j)
    (hRw : ∀ x, (∀ j, x j ∈ C j) → compositeObj f ψ x ≤ compositeObj f ψ x₀ →
      ∑ i, (L i / (p i).toReal) * ‖x i - xStar i‖ ^ 2 ≤ R_w ^ 2)
    (k : ℕ) :
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    ∫ ω, (compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) ∂ν ≤
      2 * max ((compositeObj f ψ x₀ - compositeObj f ψ xStar) / p_min) (R_w ^ 2) /
        ((k : ℝ) + 2 / p_min) := by
  intro ν
  have hp : ∀ i, 0 < (p i).toReal := fun i ↦ hpmin.trans_le (hp_lb i)
  have hpmin_le_one : p_min ≤ 1 := by
    have hsum : ∑ i, (p i).toReal = 1 := by
      simpa using (PMF.integral_eq_sum p (fun _ ↦ (1 : ℝ))).symm
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum
    obtain ⟨i₀, _⟩ := hne
    have hle : (p i₀).toReal ≤ ∑ i, (p i).toReal :=
      Finset.single_le_sum (fun i _ ↦ (hp i).le) (Finset.mem_univ i₀)
    linarith [hp_lb i₀]
  have hmem : ∀ ω n j, blockProxPath T x₀ ω n j ∈ C j := fun ω n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih => exact blockProxStep_mem hT.1 (ω n) ih
  have hmono : ∀ ω n, compositeObj f ψ (blockProxPath T x₀ ω n) ≤ compositeObj f ψ x₀ := by
    intro ω n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (blockProxStep_composite_le hF hL hLip hT (ω n) (hmem ω n)).trans ih
  let B : ℝ := max ((compositeObj f ψ x₀ - compositeObj f ψ xStar) / p_min) (R_w ^ 2)
  have hB_nn : 0 ≤ B := (sq_nonneg R_w).trans (le_max_right _ _)
  induction k with
  | zero =>
    have h0 : ∫ _, (compositeObj f ψ x₀ - compositeObj f ψ xStar) ∂ν =
        compositeObj f ψ x₀ - compositeObj f ψ xStar := by simp [ν]
    simp only [blockProxPath_zero, h0, Nat.cast_zero, zero_add]
    have heq : 2 * B / (2 / p_min) = p_min * B := by field_simp [hpmin.ne']
    rw [heq]
    have hle := le_max_left ((compositeObj f ψ x₀ - compositeObj f ψ xStar) / p_min) (R_w ^ 2)
    have hmul := mul_le_mul_of_nonneg_left hle hpmin.le
    rwa [mul_div_cancel₀ _ hpmin.ne'] at hmul
  | succ k ih =>
    set d : ℝ := (k : ℝ) + 2 / p_min
    have hd_pos : 0 < d := by positivity
    have hd_ge : 2 / p_min ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k]
    set t : ℝ := 2 / d
    have ht0 : 0 ≤ t := by positivity
    have htp : ∀ i, t ≤ (p i).toReal := fun i ↦ by
      have ht_le : t ≤ p_min := by
        dsimp [t]
        rw [div_le_iff₀ hd_pos]
        have := mul_le_mul_of_nonneg_left hd_ge hpmin.le
        rwa [mul_div_cancel₀ _ hpmin.ne'] at this
      exact ht_le.trans (hp_lb i)
    have hstep_int :
        ∫ ω, (compositeObj f ψ (blockProxPath T x₀ ω (k + 1)) - compositeObj f ψ xStar) ∂ν =
          ∫ ω, (∑ i, (p i).toReal *
            (compositeObj f ψ (blockProxStep T i (blockProxPath T x₀ ω k)) -
              compositeObj f ψ xStar)) ∂ν := by
      have hh := integral_infinitePi_finPrefix_step (fun _ : ℕ ↦ p) k
        (fun u i ↦ compositeObj f ψ (blockProxStep T i (blockProxPrefix T x₀ k u)) -
          compositeObj f ψ xStar)
      simpa only [smul_eq_mul, blockProxPath_succ, blockProxPath_eq_prefix] using hh
    have hint1 : Integrable (fun ω ↦ ∑ i, (p i).toReal *
        (compositeObj f ψ (blockProxStep T i (blockProxPath T x₀ ω k)) -
          compositeObj f ψ xStar)) ν := by
      have := integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) k
        (fun u ↦ ∑ i, (p i).toReal *
          (compositeObj f ψ (blockProxStep T i (blockProxPrefix T x₀ k u)) -
            compositeObj f ψ xStar))
      simpa only [blockProxPath_eq_prefix] using this
    have hint2 : Integrable
        (fun ω ↦ compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) ν := by
      have := integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) k
        (fun u ↦ compositeObj f ψ (blockProxPrefix T x₀ k u) - compositeObj f ψ xStar)
      simpa only [blockProxPath_eq_prefix] using this
    have hpt : ∀ ω,
        ∑ i, (p i).toReal *
          (compositeObj f ψ (blockProxStep T i (blockProxPath T x₀ ω k)) -
            compositeObj f ψ xStar) ≤
          (1 - t) * (compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) +
            t ^ 2 / 2 * R_w ^ 2 := fun ω ↦ by
      have h1 := expected_blockProxStep_le hF hL hLip hψ hT p hp ht0 htp (hmem ω k) hxs
      have hcv := hf.fderiv_apply_sub_le (mem_univ (blockProxPath T x₀ ω k)) (mem_univ xStar)
        (hF (blockProxPath T x₀ ω k))
      change ⟪g (blockProxPath T x₀ ω k), xStar - blockProxPath T x₀ ω k⟫_ℝ ≤
        f xStar - f (blockProxPath T x₀ ω k) at hcv
      have hgap_cv : ⟪g (blockProxPath T x₀ ω k), xStar - blockProxPath T x₀ ω k⟫_ℝ +
          ∑ i, (ψ i (xStar i) - ψ i (blockProxPath T x₀ ω k i)) ≤
          -(compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) := by
        dsimp only [compositeObj]; rw [Finset.sum_sub_distrib]; linarith
      have hrw := hRw (blockProxPath T x₀ ω k) (hmem ω k) (hmono ω k)
      have hrw' : ∑ i, (L i / (p i).toReal) * ‖xStar i - blockProxPath T x₀ ω k i‖ ^ 2 ≤
          R_w ^ 2 := by simpa only [norm_sub_rev] using hrw
      have ht_gap := mul_le_mul_of_nonneg_left hgap_cv ht0
      have ht_rw := mul_le_mul_of_nonneg_left hrw' (by positivity : 0 ≤ t ^ 2 / 2)
      linarith
    rw [hstep_int]
    have hle1 :
        ∫ ω, (∑ i, (p i).toReal *
            (compositeObj f ψ (blockProxStep T i (blockProxPath T x₀ ω k)) -
              compositeObj f ψ xStar)) ∂ν ≤
          (1 - t) * ∫ ω, (compositeObj f ψ (blockProxPath T x₀ ω k) -
            compositeObj f ψ xStar) ∂ν + t ^ 2 / 2 * R_w ^ 2 := by
      calc _ ≤ ∫ ω, ((1 - t) * (compositeObj f ψ (blockProxPath T x₀ ω k) -
              compositeObj f ψ xStar) + t ^ 2 / 2 * R_w ^ 2) ∂ν :=
            integral_mono hint1 ((hint2.const_mul _).add (integrable_const _)) hpt
        _ = _ := by
            rw [integral_add (hint2.const_mul _) (integrable_const _), integral_const_mul,
              integral_const]
            simp [ν]
    have h1t_nn : 0 ≤ 1 - t := by
      have : t ≤ p_min := by
        dsimp [t]; rw [div_le_iff₀ hd_pos]
        have := mul_le_mul_of_nonneg_left hd_ge hpmin.le
        rwa [mul_div_cancel₀ _ hpmin.ne'] at this
      linarith
    have hRwB : R_w ^ 2 ≤ B := le_max_right _ _
    have hnext : (1 - t) * (2 * B / d) + t ^ 2 / 2 * R_w ^ 2 ≤ 2 * B / (d + 1) := by
      have h1 : t ^ 2 / 2 * R_w ^ 2 ≤ t ^ 2 / 2 * B := by nlinarith [sq_nonneg t]
      have h2 : (1 - t) * (2 * B / d) + t ^ 2 / 2 * B = 2 * B * (d - 1) / d ^ 2 := by
        dsimp [t]; field_simp; ring
      have h3 : 2 * B * (d - 1) / d ^ 2 ≤ 2 * B / (d + 1) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
        have : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
        nlinarith [hB_nn]
      linarith
    have hd_eq : ((k + 1 : ℕ) : ℝ) + 2 / p_min = d + 1 := by dsimp [d]; push_cast; ring
    rw [hd_eq]
    exact hle1.trans ((add_le_add (mul_le_mul_of_nonneg_left ih h1t_nn) le_rfl).trans hnext)

/-- **Geometric linear convergence of composite randomized BCD under weighted strong convexity
(`5.11`, `[richtarik2014]`).** When `f` is `μ_w`-strongly convex in the weighted norm
`∑_i (L_i / p_i) ‖d_i‖²` and `0 < p_min ≤ p_i`, the actual sampled block-proximal path satisfies
`𝔼[Φ(x_k) - Φ(x*)] ≤ (1 - min p_min μ_w)^k * (Φ(x₀) - Φ(x*))` on arbitrary finite products of
real Hilbert spaces. This differs from `[richtarik2014]` by working on arbitrary (possibly
infinite-dimensional) real Hilbert blocks with `Measure.infinitePi`. -/
@[main_result, cite richtarik2014 "Theorem 2 (Linear rate of strongly convex composite BCD)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Global linear rate (1 - min p_min mu_w)^k under weighted strong convexity")]
theorem composite_randomized_bcd_strong_convex_rate
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    {ψ : ∀ i, E i → ℝ} {C : ∀ i, Set (E i)} {T : ∀ i, PiLp 2 E → E i}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hψ : ∀ i, ConvexOn ℝ (C i) (ψ i)) (hT : IsBlockProxMap L g ψ C T)
    (p : PMF ι) {p_min μ_w : ℝ} (hpmin : 0 < p_min) (hp_lb : ∀ i, p_min ≤ (p i).toReal)
    (hμ : 0 < μ_w)
    {x₀ xStar : PiLp 2 E} (hx₀ : ∀ j, x₀ j ∈ C j) (hxs : ∀ j, xStar j ∈ C j)
    (hstrong : ∀ x, (∀ j, x j ∈ C j) →
      f x + ⟪g x, xStar - x⟫_ℝ + μ_w / 2 * ∑ i, (L i / (p i).toReal) * ‖xStar i - x i‖ ^ 2 ≤
        f xStar)
    (k : ℕ) :
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    ∫ ω, (compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) ∂ν ≤
      (1 - min p_min μ_w) ^ k * (compositeObj f ψ x₀ - compositeObj f ψ xStar) := by
  intro ν
  have hp : ∀ i, 0 < (p i).toReal := fun i ↦ hpmin.trans_le (hp_lb i)
  have hpmin_le_one : p_min ≤ 1 := by
    have hsum : ∑ i, (p i).toReal = 1 := by
      simpa using (PMF.integral_eq_sum p (fun _ ↦ (1 : ℝ))).symm
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum
    obtain ⟨i₀, _⟩ := hne
    have hle : (p i₀).toReal ≤ ∑ i, (p i).toReal :=
      Finset.single_le_sum (fun i _ ↦ (hp i).le) (Finset.mem_univ i₀)
    linarith [hp_lb i₀]
  have hmem : ∀ ω n j, blockProxPath T x₀ ω n j ∈ C j := fun ω n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih => exact blockProxStep_mem hT.1 (ω n) ih
  let t : ℝ := min p_min μ_w
  have ht0 : 0 ≤ t := le_min hpmin.le hμ.le
  have ht_le_μ : t ≤ μ_w := min_le_right _ _
  have htp : ∀ i, t ≤ (p i).toReal := fun i ↦ (min_le_left _ _).trans (hp_lb i)
  have h1t_nn : 0 ≤ 1 - t := by linarith [min_le_left p_min μ_w]
  induction k with
  | zero => simp [blockProxPath_zero, ν]
  | succ k ih =>
    have hstep_int :
        ∫ ω, (compositeObj f ψ (blockProxPath T x₀ ω (k + 1)) - compositeObj f ψ xStar) ∂ν =
          ∫ ω, (∑ i, (p i).toReal *
            (compositeObj f ψ (blockProxStep T i (blockProxPath T x₀ ω k)) -
              compositeObj f ψ xStar)) ∂ν := by
      have hh := integral_infinitePi_finPrefix_step (fun _ : ℕ ↦ p) k
        (fun u i ↦ compositeObj f ψ (blockProxStep T i (blockProxPrefix T x₀ k u)) -
          compositeObj f ψ xStar)
      simpa only [smul_eq_mul, blockProxPath_succ, blockProxPath_eq_prefix] using hh
    have hint1 : Integrable (fun ω ↦ ∑ i, (p i).toReal *
        (compositeObj f ψ (blockProxStep T i (blockProxPath T x₀ ω k)) -
          compositeObj f ψ xStar)) ν := by
      have := integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) k
        (fun u ↦ ∑ i, (p i).toReal *
          (compositeObj f ψ (blockProxStep T i (blockProxPrefix T x₀ k u)) -
            compositeObj f ψ xStar))
      simpa only [blockProxPath_eq_prefix] using this
    have hint2 : Integrable
        (fun ω ↦ compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) ν := by
      have := integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) k
        (fun u ↦ compositeObj f ψ (blockProxPrefix T x₀ k u) - compositeObj f ψ xStar)
      simpa only [blockProxPath_eq_prefix] using this
    have hpt : ∀ ω,
        ∑ i, (p i).toReal *
          (compositeObj f ψ (blockProxStep T i (blockProxPath T x₀ ω k)) -
            compositeObj f ψ xStar) ≤
          (1 - t) * (compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) :=
      fun ω ↦ by
      have h1 := expected_blockProxStep_le hF hL hLip hψ hT p hp ht0 htp (hmem ω k) hxs
      have hsc := hstrong (blockProxPath T x₀ ω k) (hmem ω k)
      have hW_nn : 0 ≤ ∑ i, (L i / (p i).toReal) * ‖xStar i - blockProxPath T x₀ ω k i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hL i).le (hp i).le) (sq_nonneg _)
      have hgap_sc :
          ⟪g (blockProxPath T x₀ ω k), xStar - blockProxPath T x₀ ω k⟫_ℝ +
            ∑ i, (ψ i (xStar i) - ψ i (blockProxPath T x₀ ω k i)) ≤
            -(compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) -
              μ_w / 2 * ∑ i, (L i / (p i).toReal) * ‖xStar i - blockProxPath T x₀ ω k i‖ ^ 2 := by
        dsimp only [compositeObj]; rw [Finset.sum_sub_distrib]; linarith
      have ht_gap := mul_le_mul_of_nonneg_left hgap_sc ht0
      have hcoef_np : t ^ 2 / 2 - t * (μ_w / 2) ≤ 0 := by nlinarith
      have hW_np : (t ^ 2 / 2 - t * (μ_w / 2)) *
          ∑ i, (L i / (p i).toReal) * ‖xStar i - blockProxPath T x₀ ω k i‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef_np hW_nn
      linarith
    rw [hstep_int, pow_succ']
    calc _ ≤ ∫ ω, (1 - t) * (compositeObj f ψ (blockProxPath T x₀ ω k) -
              compositeObj f ψ xStar) ∂ν :=
            integral_mono hint1 (hint2.const_mul _) hpt
      _ = (1 - t) * ∫ ω, (compositeObj f ψ (blockProxPath T x₀ ω k) -
              compositeObj f ψ xStar) ∂ν := integral_const_mul _ _
      _ ≤ (1 - t) * ((1 - t) ^ k * (compositeObj f ψ x₀ - compositeObj f ψ xStar)) :=
            mul_le_mul_of_nonneg_left ih h1t_nn
      _ = (1 - t) * (1 - t) ^ k * (compositeObj f ψ x₀ - compositeObj f ψ xStar) := by ring

/-- **Optimal `α = 1` importance-sampled linear rate `(1 - μ / ∑ L_j)^k` (`5.11`,
`[richtarik2014]`).** Specializes `composite_randomized_bcd_strong_convex_rate` to
`p_i = L_i / ∑_j L_j` under ordinary Euclidean `μ`-strong convexity (`μ ≤ L_i`). This differs from
`[richtarik2014]` by working on arbitrary real Hilbert blocks with `Measure.infinitePi`. -/
@[main_result, cite richtarik2014 "Theorem 2 (Importance-sampled linear rate)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Optimal importance-sampled linear rate (1 - mu / sum L_j)^k")]
theorem composite_randomized_bcd_importance_strong_convex_rate [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    {ψ : ∀ i, E i → ℝ} {C : ∀ i, Set (E i)} {T : ∀ i, PiLp 2 E → E i}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hψ : ∀ i, ConvexOn ℝ (C i) (ψ i)) (hT : IsBlockProxMap L g ψ C T)
    {μ : ℝ} (hμ : 0 < μ) (hμ_le : ∀ i, μ ≤ L i)
    {x₀ xStar : PiLp 2 E} (hx₀ : ∀ j, x₀ j ∈ C j) (hxs : ∀ j, xStar j ∈ C j)
    (hstrong : ∀ x, (∀ j, x j ∈ C j) →
      f x + ⟪g x, xStar - x⟫_ℝ + μ / 2 * ‖xStar - x‖ ^ 2 ≤ f xStar)
    (k : ℕ) :
    let p := importancePMF L hL 1
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    ∫ ω, (compositeObj f ψ (blockProxPath T x₀ ω k) - compositeObj f ψ xStar) ∂ν ≤
      (1 - μ / ∑ j, L j) ^ k * (compositeObj f ψ x₀ - compositeObj f ψ xStar) := by
  intro p ν
  let S : ℝ := ∑ j, L j
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hL j) Finset.univ_nonempty
  have hlb : ∀ i, μ / S ≤ (p i).toReal := fun i ↦ by
    have heq := importancePMF_one_weighted_eq hL i
    have : μ ≤ S * (p i).toReal := (hμ_le i).trans_eq heq
    exact (div_le_iff₀ hS).2 (by linarith)
  have hstrong_w : ∀ x, (∀ j, x j ∈ C j) →
      f x + ⟪g x, xStar - x⟫_ℝ + (μ / S) / 2 * ∑ i, (L i / (p i).toReal) * ‖xStar i - x i‖ ^ 2 ≤
        f xStar := fun x hx ↦ by
    have heq : ∑ i, (L i / (p i).toReal) * ‖xStar i - x i‖ ^ 2 = S * ‖xStar - x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp_pos : 0 < (p i).toReal := importancePMF_toReal_pos L hL 1 i
      have hrat : L i / (p i).toReal = S := by
        rw [div_eq_iff hp_pos.ne']
        exact importancePMF_one_weighted_eq hL i
      rw [hrat]; rfl
    rw [heq]
    have hmul : (μ / S) / 2 * (S * ‖xStar - x‖ ^ 2) = μ / 2 * ‖xStar - x‖ ^ 2 := by
      field_simp [hS.ne']
    rw [hmul]; exact hstrong x hx
  have hres := composite_randomized_bcd_strong_convex_rate hF hL hLip hψ hT p
    (div_pos hμ hS) hlb (div_pos hμ hS) hx₀ hxs hstrong_w k
  simpa only [min_self] using hres

end CompositeBCD

/-! ### History-dependent adaptive restart rule (`[fercoq2019]`) -/

section AdaptiveRestart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Scan `t = 1, 2, ..., K` and return the first step where `trigger x₀ (blockGradient ... t)`
holds, or `K` if never triggered (capped history-dependent stopping time). -/
noncomputable def adaptiveBlockEpochStop (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ trigger x₀ (blockGradient L g x₀ ω t) then
    Nat.find h
  else
    K

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
@[original, nolint taxonomy]
lemma adaptiveBlockEpochStop_le (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) :
    adaptiveBlockEpochStop L g trigger K x₀ ω ≤ K := by
  classical
  dsimp only [adaptiveBlockEpochStop]
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact le_rfl

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
@[original, nolint taxonomy]
lemma one_le_adaptiveBlockEpochStop (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) {K : ℕ} (hK : 1 ≤ K) (x₀ : PiLp 2 E) (ω : ℕ → ι) :
    1 ≤ adaptiveBlockEpochStop L g trigger K x₀ ω := by
  classical
  dsimp only [adaptiveBlockEpochStop]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact hK

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma blockGradient_congr_prefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (x₀ : PiLp 2 E) {ω ω' : ℕ → ι} {n : ℕ} (h : ∀ j < n, ω j = ω' j) :
    blockGradient L g x₀ ω n = blockGradient L g x₀ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockGradient_succ, blockGradient_succ, h n (Nat.lt_succ_self n),
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- `adaptiveBlockEpochStop` is adapted to the finite-prefix filtration: the event `τ > k` depends
only on the first `k` sampled blocks `(ω 0, ..., ω (k - 1))`. -/
@[original, nolint taxonomy]
theorem adaptiveBlockEpochStop_gt_congr_prefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E)
    {k : ℕ} {ω ω' : ℕ → ι} (h : ∀ j < k, ω j = ω' j) :
    adaptiveBlockEpochStop L g trigger K x₀ ω > k ↔
      adaptiveBlockEpochStop L g trigger K x₀ ω' > k := by
  classical
  have hiff : ∀ t ≤ k, trigger x₀ (blockGradient L g x₀ ω t) ↔
      trigger x₀ (blockGradient L g x₀ ω' t) := fun t ht ↦ by
    rw [blockGradient_congr_prefix L g x₀ fun j hj ↦ h j (hj.trans_le ht)]
  have hdir : ∀ a b : ℕ → ι, (∀ t ≤ k, trigger x₀ (blockGradient L g x₀ a t) ↔
      trigger x₀ (blockGradient L g x₀ b t)) →
      k < adaptiveBlockEpochStop L g trigger K x₀ a →
      k < adaptiveBlockEpochStop L g trigger K x₀ b := by
    intro a b hab hka
    dsimp only [adaptiveBlockEpochStop] at hka ⊢
    by_cases ha : ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ trigger x₀ (blockGradient L g x₀ a t)
    · rw [dite_eq_left ha] at hka
      by_cases hb : ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ trigger x₀ (blockGradient L g x₀ b t)
      · rw [dite_eq_left hb]
        by_contra hle; push Not at hle
        have hspec := Nat.find_spec hb
        have hta : trigger x₀ (blockGradient L g x₀ a (Nat.find hb)) :=
          (hab (Nat.find hb) hle).2 hspec.2.2
        have hmin : Nat.find ha ≤ Nat.find hb := Nat.find_min' ha ⟨hspec.1, hspec.2.1, hta⟩
        omega
      · rw [dite_eq_right hb]
        have hleK : Nat.find ha ≤ K := (Nat.find_spec ha).2.1
        omega
    · rw [dite_eq_right ha] at hka
      by_cases hb : ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ trigger x₀ (blockGradient L g x₀ b t)
      · rw [dite_eq_left hb]
        by_contra hle; push Not at hle
        have hspec := Nat.find_spec hb
        exact ha ⟨Nat.find hb, hspec.1, hspec.2.1, (hab (Nat.find hb) hle).2 hspec.2.2⟩
      · rw [dite_eq_right hb]
        exact hka
  exact ⟨hdir ω ω' hiff, hdir ω' ω fun t ht ↦ (hiff t ht).symm⟩

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma adaptiveBlockEpochStop_congr_prefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E)
    {ω ω' : ℕ → ι} (h : ∀ j < K, ω j = ω' j) :
    adaptiveBlockEpochStop L g trigger K x₀ ω =
      adaptiveBlockEpochStop L g trigger K x₀ ω' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hltK : adaptiveBlockEpochStop L g trigger K x₀ ω < K :=
      hlt.trans_le (adaptiveBlockEpochStop_le L g trigger K x₀ ω')
    have hgt := (adaptiveBlockEpochStop_gt_congr_prefix L g trigger K x₀
      (k := adaptiveBlockEpochStop L g trigger K x₀ ω)
      fun j hj ↦ h j (hj.trans hltK)).2 hlt
    exact (lt_irrefl _ hgt)
  · have hltK : adaptiveBlockEpochStop L g trigger K x₀ ω' < K :=
      hlt.trans_le (adaptiveBlockEpochStop_le L g trigger K x₀ ω)
    have hgt := (adaptiveBlockEpochStop_gt_congr_prefix L g trigger K x₀
      (k := adaptiveBlockEpochStop L g trigger K x₀ ω')
      fun j hj ↦ h j (hj.trans hltK)).1 hlt
    exact (lt_irrefl _ hgt)

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma exists_prefix_factor_of_congr [Nonempty ι] {A : Type*} (n : ℕ) (T : (ℕ → ι) → A)
    (hT : ∀ ω ω', (∀ j < n, ω j = ω' j) → T ω = T ω') :
    ∃ F : (Fin n → ι) → A, ∀ ω, T ω = F (ω ∘ Fin.val) := by
  classical
  let extend (u : Fin n → ι) (j : ℕ) : ι :=
    if hj : j < n then u ⟨j, hj⟩ else Classical.choice (inferInstance : Nonempty ι)
  refine ⟨fun u ↦ T (extend u), fun ω ↦ hT ω (extend (ω ∘ Fin.val)) fun j hj ↦ ?_⟩
  simp [extend, hj]

/-- **Discounted optional-stopping contraction for history-dependent adaptive restarts (`5.11`,
`[fercoq2019]`).** For any computable trigger predicate `trigger` (taking NO PL modulus `μ`),
horizon cap `K`, and fixed PMF `p` with `L_i ≤ C * p_i`, the stopped randomized block-gradient
epoch satisfies the exact discounted supermartingale bound
`∫ ω, (1 - μ / C)⁻¹ ^ τ(ω) * (f(x_{τ(ω)}) - fmin) ∂ν ≤ f(x₀) - fmin`
on arbitrary finite products of real Hilbert spaces. This differs from `[fercoq2019]` by proving
exact finite-horizon optional stopping on the repo's product law `Measure.infinitePi` for any
history-dependent stopping rule without supplying `μ` to the algorithm. -/
@[main_result, cite fercoq2019 "Adaptive restart under unknown error-bound / PL modulus"
    (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Exact discounted optional-stopping bound for history-dependent adaptive restarts")]
theorem adaptive_block_restart_discounted_pl_le [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C μ fmin : ℝ} (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (hμ : 0 < μ) (hμC : μ < C) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E) :
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    let τ := adaptiveBlockEpochStop L g trigger K x₀
    ∫ ω, (1 - μ / C)⁻¹ ^ (τ ω) * (f (blockGradient L g x₀ ω (τ ω)) - fmin) ∂ν ≤
      f x₀ - fmin := by
  classical
  intro ν τ
  have hC : 0 < C := hμ.trans hμC
  let ρ : ℝ := 1 - μ / C
  have hρ_pos : 0 < ρ := sub_pos.2 ((div_lt_one hC).2 hμC)
  let M (k : ℕ) (ω : ℕ → ι) : ℝ := ρ⁻¹ ^ k * (f (blockGradient L g x₀ ω k) - fmin)
  have hM_pref : ∀ k, ∃ F : (Fin k → ι) → ℝ, ∀ ω, M k ω = F (ω ∘ Fin.val) := fun k ↦
    exists_prefix_factor_of_congr k (M k) fun ω ω' hh ↦ by
      dsimp only [M]; rw [blockGradient_congr_prefix L g x₀ hh]
  have hind_pref : ∀ k, ∃ G : (Fin k → ι) → ℝ,
      ∀ ω, (if k < τ ω then (1 : ℝ) else 0) = G (ω ∘ Fin.val) := fun k ↦
    exists_prefix_factor_of_congr k (fun ω ↦ if k < τ ω then (1 : ℝ) else 0) fun ω ω' hh ↦ by
      have hiff := adaptiveBlockEpochStop_gt_congr_prefix L g trigger K x₀ hh
      change k < τ ω ↔ k < τ ω' at hiff
      simp [hiff]
  have htel : ∀ ω, M (τ ω) ω = M 0 ω +
      ∑ k ∈ Finset.range K, (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) := by
    intro ω
    have hτle : τ ω ≤ K := adaptiveBlockEpochStop_le L g trigger K x₀ ω
    have hsum : ∑ k ∈ Finset.range K, (if k < τ ω then M (k + 1) ω - M k ω else 0) =
        ∑ k ∈ Finset.range (τ ω), (M (k + 1) ω - M k ω) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hcongr : ∑ k ∈ Finset.range K,
          (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) =
        ∑ k ∈ Finset.range K, (if k < τ ω then M (k + 1) ω - M k ω else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hcongr, hsum, Finset.sum_range_sub (fun k ↦ M k ω) (τ ω)]
    ring
  have hterm_int : ∀ k, Integrable
      (fun ω ↦ (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω)) ν := fun k ↦ by
    obtain ⟨G, hG⟩ := hind_pref k
    obtain ⟨F, hF_eq⟩ := exists_prefix_factor_of_congr (k + 1)
      (fun ω ↦ M (k + 1) ω - M k ω) fun ω ω' hh ↦ by
        dsimp only [M]
        rw [blockGradient_congr_prefix L g x₀ hh,
          blockGradient_congr_prefix L g x₀ fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)]
    have hcongr : (fun ω ↦ (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω)) =
        fun ω ↦ (G (Fin.init (ω ∘ Fin.val))) * F (ω ∘ Fin.val) := by
      funext ω; rw [hG, hF_eq]; rfl
    rw [hcongr]
    exact integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) (k + 1)
      (fun u ↦ G (Fin.init u) * F u)
  have hterm_le : ∀ k,
      ∫ ω, (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) ∂ν ≤ 0 := by
    intro k
    obtain ⟨G, hG⟩ := hind_pref k
    obtain ⟨X, hX⟩ := exists_prefix_factor_of_congr k
      (fun ω ↦ blockGradient L g x₀ ω k) fun ω ω' hh ↦
        blockGradient_congr_prefix L g x₀ hh
    have hstep := integral_infinitePi_finPrefix_step (fun _ : ℕ ↦ p) k
      (fun u i ↦ G u * (ρ⁻¹ ^ (k + 1) * (f (blockGradientStep L g i (X u)) - fmin) -
        ρ⁻¹ ^ k * (f (X u) - fmin)))
    have hlhs : (fun ω ↦ (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω)) =
        fun ω ↦ G (ω ∘ Fin.val) * (ρ⁻¹ ^ (k + 1) *
          (f (blockGradientStep L g (ω k) (X (ω ∘ Fin.val))) - fmin) -
          ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin)) := by
      funext ω; rw [hG]; dsimp only [M]; rw [blockGradient_succ, hX]
    rw [hlhs, hstep]
    refine integral_nonpos fun ω ↦ ?_
    simp only [smul_eq_mul, Pi.zero_apply]
    have hfactor : ∑ i, (p i).toReal * (G (ω ∘ Fin.val) *
          (ρ⁻¹ ^ (k + 1) * (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin) -
            ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin))) =
        G (ω ∘ Fin.val) * ∑ i, (p i).toReal *
          (ρ⁻¹ ^ (k + 1) * (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin) -
            ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor]
    have hGnn : 0 ≤ G (ω ∘ Fin.val) := by rw [← hG]; split_ifs <;> norm_num
    refine mul_nonpos_of_nonneg_of_nonpos hGnn ?_
    have hp_sum : ∑ i, (p i).toReal = 1 := by
      simpa using (PMF.integral_eq_sum p (fun _ ↦ (1 : ℝ))).symm
    have hdec : ∑ i, (p i).toReal * (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin) ≤
        ρ * (f (X (ω ∘ Fin.val)) - fmin) := by
      have hp_eq : ∀ i, f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin ≤
          (f (X (ω ∘ Fin.val)) - fmin) - (2 * L i)⁻¹ * ‖g (X (ω ∘ Fin.val)) i‖ ^ 2 := fun i ↦ by
        linarith only [blockGradientStep_objective_le hF hL hLip i (X (ω ∘ Fin.val))]
      have hcoef : ∀ i, (2 * C)⁻¹ ≤ (p i).toReal * (2 * L i)⁻¹ := fun i ↦ by
        have hh : 1 / (2 * C) ≤ (p i).toReal / (2 * L i) :=
          (div_le_div_iff₀ (mul_pos zero_lt_two hC) (mul_pos zero_lt_two (hL i))).2
            (by nlinarith [hweight i])
        simpa only [one_div, div_eq_mul_inv, one_mul] using hh
      have hsq_lb : (2 * C)⁻¹ * ‖g (X (ω ∘ Fin.val))‖ ^ 2 ≤
          ∑ i, (p i).toReal * ((2 * L i)⁻¹ * ‖g (X (ω ∘ Fin.val)) i‖ ^ 2) := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hcoef i) (sq_nonneg _)
      have hpl := hPL (X (ω ∘ Fin.val))
      calc ∑ i, (p i).toReal * (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin)
          ≤ ∑ i, (p i).toReal * ((f (X (ω ∘ Fin.val)) - fmin) -
              (2 * L i)⁻¹ * ‖g (X (ω ∘ Fin.val)) i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp_eq i) ENNReal.toReal_nonneg
        _ = (f (X (ω ∘ Fin.val)) - fmin) -
              ∑ i, (p i).toReal * ((2 * L i)⁻¹ * ‖g (X (ω ∘ Fin.val)) i‖ ^ 2) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
        _ ≤ (f (X (ω ∘ Fin.val)) - fmin) - (2 * C)⁻¹ * ‖g (X (ω ∘ Fin.val))‖ ^ 2 := by linarith
        _ ≤ (f (X (ω ∘ Fin.val)) - fmin) - (2 * C)⁻¹ * (2 * μ * (f (X (ω ∘ Fin.val)) - fmin)) := by
            linarith [mul_le_mul_of_nonneg_left hpl (inv_nonneg.2 (mul_pos zero_lt_two hC).le)]
        _ = ρ * (f (X (ω ∘ Fin.val)) - fmin) := by dsimp [ρ]; field_simp [hC.ne']
    have hsplit : ∑ i, (p i).toReal *
          (ρ⁻¹ ^ (k + 1) * (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin) -
            ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin)) =
        ρ⁻¹ ^ (k + 1) * ∑ i, (p i).toReal *
          (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin) -
          ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin) := by
      calc ∑ i, (p i).toReal *
            (ρ⁻¹ ^ (k + 1) * (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin) -
              ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin))
          = ∑ i, ρ⁻¹ ^ (k + 1) *
              ((p i).toReal * (f (blockGradientStep L g i (X (ω ∘ Fin.val))) - fmin)) -
              ∑ i, (p i).toReal * (ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left hdec (pow_nonneg (inv_nonneg.2 hρ_pos.le) (k + 1))
    have hcancel : ρ⁻¹ ^ (k + 1) * (ρ * (f (X (ω ∘ Fin.val)) - fmin)) =
        ρ⁻¹ ^ k * (f (X (ω ∘ Fin.val)) - fmin) := by
      rw [pow_succ, mul_assoc, ← mul_assoc ρ⁻¹ ρ, inv_mul_cancel₀ hρ_pos.ne', one_mul]
    linarith
  have heq_int : ∫ ω, M (τ ω) ω ∂ν = M 0 (fun _ ↦ Classical.choice inferInstance) +
      ∑ k ∈ Finset.range K, ∫ ω, (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) ∂ν := by
    have hm0 : M 0 = fun _ ↦ f x₀ - fmin := by
      funext ω; simp [M, blockGradient_zero]
    calc ∫ ω, M (τ ω) ω ∂ν
        = ∫ ω, (M 0 ω + ∑ k ∈ Finset.range K,
            (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω)) ∂ν := by
          congr 1; funext ω; exact htel ω
      _ = ∫ ω, M 0 ω ∂ν + ∑ k ∈ Finset.range K,
            ∫ ω, (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) ∂ν := by
          rw [integral_add (by rw [hm0]; exact integrable_const _)
            (integrable_finsetSum _ fun k _ ↦ hterm_int k),
            integral_finsetSum _ fun k _ ↦ hterm_int k]
      _ = M 0 (fun _ ↦ Classical.choice inferInstance) + ∑ k ∈ Finset.range K,
            ∫ ω, (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) ∂ν := by
          rw [hm0]; simp [M, ν]
  have hsum_nonpos : ∑ k ∈ Finset.range K,
      ∫ ω, (if k < τ ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) ∂ν ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ hterm_le k
  have hm0_eq : M 0 (fun _ ↦ Classical.choice inferInstance) = f x₀ - fmin := by
    simp [M, blockGradient_zero]
  change ∫ ω, M (τ ω) ω ∂ν ≤ f x₀ - fmin
  linarith

/-- One-epoch expected geometric decay of a history-dependent adaptive restart epoch with
positive cap `K ≥ 1`. -/
@[original, nolint taxonomy]
theorem adaptive_block_restart_epoch_pl_le [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C μ fmin : ℝ} (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (hμ : 0 < μ) (hμC : μ < C) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) {K : ℕ} (hK : 1 ≤ K) (x₀ : PiLp 2 E) :
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    let τ := adaptiveBlockEpochStop L g trigger K x₀
    ∫ ω, (f (blockGradient L g x₀ ω (τ ω)) - fmin) ∂ν ≤ (1 - μ / C) * (f x₀ - fmin) := by
  classical
  intro ν τ
  have hC : 0 < C := hμ.trans hμC
  let ρ : ℝ := 1 - μ / C
  have hρ_pos : 0 < ρ := sub_pos.2 ((div_lt_one hC).2 hμC)
  have hρ_le_one : ρ ≤ 1 := sub_le_self 1 (div_nonneg hμ.le hC.le)
  have hdisc := adaptive_block_restart_discounted_pl_le hF hL hLip p hweight hμ hμC hPL
    trigger K x₀
  have hgap_int : Integrable (fun ω ↦ f (blockGradient L g x₀ ω (τ ω)) - fmin) ν := by
    obtain ⟨F, hF_eq⟩ := exists_prefix_factor_of_congr K
      (fun ω ↦ f (blockGradient L g x₀ ω (τ ω)) - fmin) fun ω ω' hh ↦ by
        have hτ : τ ω = τ ω' := adaptiveBlockEpochStop_congr_prefix L g trigger K x₀ hh
        rw [hτ, blockGradient_congr_prefix L g x₀
          fun j hj ↦ hh j (hj.trans_le (adaptiveBlockEpochStop_le L g trigger K x₀ ω'))]
    simp_rw [hF_eq]
    exact integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) K F
  have hdisc_int : Integrable
      (fun ω ↦ ρ⁻¹ ^ (τ ω) * (f (blockGradient L g x₀ ω (τ ω)) - fmin)) ν := by
    obtain ⟨F, hF_eq⟩ := exists_prefix_factor_of_congr K
      (fun ω ↦ ρ⁻¹ ^ (τ ω) * (f (blockGradient L g x₀ ω (τ ω)) - fmin)) fun ω ω' hh ↦ by
        have hτ : τ ω = τ ω' := adaptiveBlockEpochStop_congr_prefix L g trigger K x₀ hh
        rw [hτ, blockGradient_congr_prefix L g x₀
          fun j hj ↦ hh j (hj.trans_le (adaptiveBlockEpochStop_le L g trigger K x₀ ω'))]
    simp_rw [hF_eq]
    exact integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) K F
  have hpt : ∀ ω, ρ⁻¹ * (f (blockGradient L g x₀ ω (τ ω)) - fmin) ≤
      ρ⁻¹ ^ (τ ω) * (f (blockGradient L g x₀ ω (τ ω)) - fmin) := fun ω ↦ by
    have h1 : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ_pos |>.2 hρ_le_one
    have hpow : ρ⁻¹ ≤ ρ⁻¹ ^ (τ ω) := by
      simpa only [pow_one] using pow_le_pow_right₀ h1
        (one_le_adaptiveBlockEpochStop L g trigger hK x₀ ω)
    exact mul_le_mul_of_nonneg_right hpow (sub_nonneg.2 (hlower _))
  have hmono : ρ⁻¹ * ∫ ω, (f (blockGradient L g x₀ ω (τ ω)) - fmin) ∂ν ≤ f x₀ - fmin := by
    rw [← integral_const_mul]
    exact (integral_mono (hgap_int.const_mul _) hdisc_int hpt).trans hdisc
  have hmul := mul_le_mul_of_nonneg_left hmono hρ_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at hmul

/-- Multi-epoch history-dependent adaptive restart trajectory using disjoint length-`K` fresh
sample blocks; epoch `r` stops early at the first step `1 ≤ t ≤ K` satisfying `trigger x_r x_t`
(or at `K` if not triggered). -/
noncomputable def adaptiveBlockRestartPath (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι)
    (r : ℕ) : PiLp 2 E :=
  Nat.rec x₀ (fun k xr ↦
    let η : ℕ → ι := fun j ↦ ω (k * K + j)
    blockGradient L g xr η (adaptiveBlockEpochStop L g trigger K xr η)) r

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma adaptiveBlockRestartPath_zero (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) :
    adaptiveBlockRestartPath L g trigger K x₀ ω 0 = x₀ := rfl

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma adaptiveBlockRestartPath_succ (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) (r : ℕ) :
    adaptiveBlockRestartPath L g trigger K x₀ ω (r + 1) =
      let xr := adaptiveBlockRestartPath L g trigger K x₀ ω r
      let η : ℕ → ι := fun j ↦ ω (r * K + j)
      blockGradient L g xr η (adaptiveBlockEpochStop L g trigger K xr η) := rfl

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma adaptiveBlockRestartPath_congr_prefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) (K : ℕ) (x₀ : PiLp 2 E)
    {r : ℕ} {ω ω' : ℕ → ι} (h : ∀ j < r * K, ω j = ω' j) :
    adaptiveBlockRestartPath L g trigger K x₀ ω r =
      adaptiveBlockRestartPath L g trigger K x₀ ω' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hxr := ih fun j hj ↦ h j (by nlinarith)
    have hη : ∀ j < K, ω (r * K + j) = ω' (r * K + j) := fun j hj ↦
      h (r * K + j) (by nlinarith)
    rw [adaptiveBlockRestartPath_succ, adaptiveBlockRestartPath_succ]
    dsimp only
    rw [hxr]
    set xr := adaptiveBlockRestartPath L g trigger K x₀ ω' r
    let η : ℕ → ι := fun j ↦ ω (r * K + j)
    let η' : ℕ → ι := fun j ↦ ω' (r * K + j)
    have hτ : adaptiveBlockEpochStop L g trigger K xr η =
        adaptiveBlockEpochStop L g trigger K xr η' :=
      adaptiveBlockEpochStop_congr_prefix L g trigger K xr hη
    rw [hτ]
    exact blockGradient_congr_prefix L g xr fun j hj ↦
      hη j (hj.trans_le (adaptiveBlockEpochStop_le L g trigger K xr η'))

/-- **Multi-epoch geometric convergence of history-dependent adaptive restarts (`5.11`,
`[fercoq2019]`).** Running `R` disjoint fresh epochs of `adaptiveBlockRestartPath` with any
computable trigger predicate `trigger` (requiring no PL modulus `μ`) and horizon cap `K ≥ 1`
satisfies `𝔼[f(x_R) - fmin] ≤ (1 - μ / C)^R * (f(x₀) - fmin)` on arbitrary finite products of real
Hilbert spaces. This differs from `[fercoq2019]` by using disjoint product-law blocks on
`Measure.infinitePi` without supplying `μ` to the restart rule. -/
@[main_result, cite fercoq2019 "Multi-epoch adaptive restart linear convergence"
    (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Global geometric decay (1 - mu / C)^R for history-dependent adaptive restarts")]
theorem adaptive_block_restart_pl_rate [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C μ fmin : ℝ} (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (hμ : 0 < μ) (hμC : μ < C) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x)
    (trigger : PiLp 2 E → PiLp 2 E → Prop) {K : ℕ} (hK : 1 ≤ K)
    (x₀ : PiLp 2 E) (R : ℕ) :
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    ∫ ω, (f (adaptiveBlockRestartPath L g trigger K x₀ ω R) - fmin) ∂ν ≤
      (1 - μ / C) ^ R * (f x₀ - fmin) := by
  intro ν
  have hρ_nn : 0 ≤ 1 - μ / C := sub_nonneg.2 ((div_lt_one (hμ.trans hμC)).2 hμC).le
  induction R with
  | zero => simp [adaptiveBlockRestartPath, ν]
  | succ R ih =>
    obtain ⟨X, hX⟩ := exists_prefix_factor_of_congr (R * K)
      (fun ω ↦ adaptiveBlockRestartPath L g trigger K x₀ ω R)
      fun ω ω' hh ↦ adaptiveBlockRestartPath_congr_prefix L g trigger K x₀ hh
    choose A hA using fun x : PiLp 2 E ↦ exists_prefix_factor_of_congr K
      (fun η ↦ f (blockGradient L g x η (adaptiveBlockEpochStop L g trigger K x η)) - fmin)
      fun η η' hh ↦ by
        have hτ : adaptiveBlockEpochStop L g trigger K x η =
            adaptiveBlockEpochStop L g trigger K x η' :=
          adaptiveBlockEpochStop_congr_prefix L g trigger K x hh
        rw [hτ, blockGradient_congr_prefix L g x
          fun j hj ↦ hh j (hj.trans_le (adaptiveBlockEpochStop_le L g trigger K x η'))]
    have hsplit :
        (fun ω ↦ f (adaptiveBlockRestartPath L g trigger K x₀ ω (R + 1)) - fmin) =
          fun ω ↦ A (X (ω ∘ Fin.val)) (fun j : Fin K ↦ ω (R * K + j.1)) := by
      funext ω
      rw [adaptiveBlockRestartPath_succ]
      dsimp only
      rw [hX, hA]
      rfl
    have hblock := integral_infinitePi_finPrefix_block_iid (p := p) (R * K) K
      (fun u v ↦ A (X u) v)
    rw [hsplit, hblock, pow_succ']
    have hinner : ∀ ω,
        ∫ η, A (X (ω ∘ Fin.val)) (η ∘ Fin.val) ∂ν ≤
          (1 - μ / C) * (f (adaptiveBlockRestartPath L g trigger K x₀ ω R) - fmin) := by
      intro ω
      have heq : (fun η ↦ A (X (ω ∘ Fin.val)) (η ∘ Fin.val)) =
          fun η ↦ f (blockGradient L g (adaptiveBlockRestartPath L g trigger K x₀ ω R) η
            (adaptiveBlockEpochStop L g trigger K
              (adaptiveBlockRestartPath L g trigger K x₀ ω R) η)) - fmin := by
        funext η; rw [← hA, ← hX]
      rw [heq]
      exact adaptive_block_restart_epoch_pl_le hF hL hLip p hweight hμ hμC hPL hlower trigger hK _
    have hintL : Integrable (fun ω ↦ ∫ η, A (X (ω ∘ Fin.val)) (η ∘ Fin.val) ∂ν) ν :=
      integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) (R * K)
        (fun u ↦ ∫ η, A (X u) (η ∘ Fin.val) ∂ν)
    have hintR : Integrable
        (fun ω ↦ (1 - μ / C) * (f (adaptiveBlockRestartPath L g trigger K x₀ ω R) - fmin)) ν := by
      have := integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) (R * K)
        (fun u ↦ (1 - μ / C) * (f (X u) - fmin))
      simpa only [← hX] using this
    calc ∫ ω, (∫ η, A (X (ω ∘ Fin.val)) (η ∘ Fin.val) ∂ν) ∂ν
        ≤ ∫ ω, (1 - μ / C) * (f (adaptiveBlockRestartPath L g trigger K x₀ ω R) - fmin) ∂ν :=
          integral_mono hintL hintR hinner
      _ = (1 - μ / C) * ∫ ω, (f (adaptiveBlockRestartPath L g trigger K x₀ ω R) - fmin) ∂ν :=
          integral_const_mul _ _
      _ ≤ (1 - μ / C) * ((1 - μ / C) ^ R * (f x₀ - fmin)) :=
          mul_le_mul_of_nonneg_left ih hρ_nn
      _ = (1 - μ / C) * (1 - μ / C) ^ R * (f x₀ - fmin) := by ring

end AdaptiveRestart

end OptimizationDynamics
