/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Quasiconvex
public import OptimizationDynamics.Game.GeneralizedNash
public import OptimizationDynamics.VI.CoerciveExistence
import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.Existence
import OptimizationDynamics.VI.StrongMonotone
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Prox.Projection

/-!
# Quasi-Variational Inequalities, Non-Shared GNEs, and Coercive/Tikhonov VE (`10.06`, `10.08`)

This module deepens `OptimizationDynamics.Game.GeneralizedNash` along two axes:

1. **General non-shared coupled constraints (`10.06`, `[harker1991]`, `[facchinei2007]`):**
   * `IsQVISolution` and `IsNonsmoothQVISolution` for set-valued feasibility maps `K : E → Set E`.
   * Implications `qvi_isGeneralizedNashEquilibrium` and
     `nonsmoothQVI_isGeneralizedNashEquilibrium` for arbitrary non-shared `GeneralizedGame`s.
   * `exists_isQVISolution_of_compact` (Chan–Pang / Harker QVI existence via Kakutani fixed point
     with no monotonicity assumption).
   * `exists_generalizedNash_of_compact_coupled` (non-shared coupled-constraint GNE existence for
     own-quasiconvex continuous losses via the joint best-response correspondence).
   * `existsUnique_isQVISolution_movingSet_hilbert` and
     `existsUnique_generalizedNash_movingSet_hilbert` (infinite-dimensional complete real Hilbert
     spaces with moving-set constraints `K(x) = C + m(x)`, no compactness or finite dimension).

2. **Noncompact coercive variational equilibria and Tikhonov selection (`10.08`):**
   * `exists_isVariationalEquilibrium_coercive_reflexive` (unbounded closed convex feasible sets
     in reflexive real Banach spaces, pseudomonotone hemicontinuous pairing-coercive operators).
   * `exists_isVariationalEquilibrium_coercive_proper` (unbounded nonmonotone continuous VEs in
     proper real normed spaces).
   * `existsUnique_minNorm_variationalEquilibrium` (unique minimum-norm variational equilibrium
     `P_{Sol(S)}(0)` on arbitrary complete real Hilbert spaces).
   * `existsUnique_tikhonov_variationalEquilibrium` and
     `tikhonov_variationalEquilibrium_strong_convergence` (strong Hilbert-space convergence of
     Tikhonov-regularized variational equilibria `F + ε_k • id` to the unique minimum-norm VE as
     `ε_k → 0⁺`, with no separability or compactness assumptions).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

section QVI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution `x` to the *quasi-variational inequality* (`QVI(F, K)`): `x ∈ K x` and
`0 ≤ F x (y - x)` for every `y ∈ K x`. -/
def IsQVISolution (F : E → StrongDual ℝ E) (K : E → Set E) (x : E) : Prop :=
  x ∈ K x ∧ ∀ y ∈ K x, 0 ≤ F x (y - x)

/-- A solution `x` to the nonsmooth quasi-variational inequality `Ψ x y ≤ 0` for all `y ∈ K x`. -/
def IsNonsmoothQVISolution (Ψ : E → E → ℝ) (K : E → Set E) (x : E) : Prop :=
  x ∈ K x ∧ ∀ y ∈ K x, Ψ x y ≤ 0

/-- **Chan–Pang / Harker QVI existence (`10.06`, [harker1991]).**
On a nonempty compact convex set `s` in a finite-dimensional real normed space, if `F` is
continuous on `s` (no monotonicity required) and `K : E → Set E` has nonempty convex values in `s`,
closed graph on `s × E`, and sequential lower hemicontinuity on `s`, then `QVI(F, K)` admits a
solution in `s`. This differs from [harker1991] Section 2 by stating sequential lower
hemicontinuity directly for `kakutani_fixedPoint`. -/
@[main_result, cite harker1991 "Section 2, quasi-variational inequality existence"
    (relation := adapted)]
theorem exists_isQVISolution_of_compact [FiniteDimensional ℝ E] {s : Set E}
    (hconv : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)
    {F : E → StrongDual ℝ E} (hF : ContinuousOn F s) {K : E → Set E}
    (hmaps : ∀ x ∈ s, K x ⊆ s)
    (hKconv : ∀ x ∈ s, Convex ℝ (K x))
    (hKne : ∀ x ∈ s, (K x).Nonempty)
    (hKclosed : IsClosed {z : s × E | z.2 ∈ K z.1})
    (hKlhc : ∀ x ∈ s, ∀ y ∈ K x, ∀ u : ℕ → E, (∀ k, u k ∈ s) →
      Tendsto u atTop (𝓝 x) → ∃ v : ℕ → E, (∀ k, v k ∈ K (u k)) ∧ Tendsto v atTop (𝓝 y)) :
    ∃ x ∈ s, IsQVISolution F K x := by
  let S : E → Set E := fun x ↦ {y ∈ K x | ∀ z ∈ K x, 0 ≤ F x (z - y)}
  have hgraph : IsClosed {p : s × E | p.2 ∈ S p.1} := by
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hlim
    have h1 : Tendsto (fun k ↦ ((u k).1 : E)) atTop (𝓝 (p.1 : E)) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun k ↦ (u k).2) atTop (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have hpK : p.2 ∈ K p.1 :=
      hKclosed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ (hu k).1)
    refine ⟨hpK, fun z hz ↦ ?_⟩
    obtain ⟨v, hvK, hvlim⟩ := hKlhc p.1 p.1.2 z hz (fun k ↦ ((u k).1 : E))
      (fun k ↦ (u k).1.2) h1
    have hFlim : Tendsto (fun k ↦ F ((u k).1 : E)) atTop (𝓝 (F (p.1 : E))) :=
      (hF.continuousWithinAt p.1.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
          (Eventually.of_forall fun k ↦ (u k).1.2))
    have hpair : Tendsto (fun k ↦ F ((u k).1 : E) (v k - (u k).2)) atTop
        (𝓝 (F (p.1 : E) (z - p.2))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (hFlim.prodMk_nhds (hvlim.sub h2))
    exact ge_of_tendsto hpair (Eventually.of_forall fun k ↦ (hu k).2 (v k) (hvK k))
  have hSmaps : ∀ x ∈ s, S x ⊆ s := fun x hx _ hy ↦ hmaps x hx hy.1
  have hSconv : ∀ x ∈ s, Convex ℝ (S x) := by
    intro x hx y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨hKconv x hx hy₁.1 hy₂.1 ha hb hab, fun z hz ↦ ?_⟩
    have hsub : z - (a • y₁ + b • y₂) = a • (z - y₁) + b • (z - y₂) := by
      have hz1 : (a + b) • z = z := by rw [hab, one_smul]
      calc z - (a • y₁ + b • y₂)
        _ = (a + b) • z - (a • y₁ + b • y₂) := by rw [hz1]
        _ = (a • z - a • y₁) + (b • z - b • y₂) := by rw [add_smul]; abel
        _ = a • (z - y₁) + b • (z - y₂) := by rw [smul_sub, smul_sub]
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hy₁.2 z hz, hy₂.2 z hz]
  have hSne : ∀ x ∈ s, (S x).Nonempty := by
    intro x hx
    have hKx_closed : IsClosed (K x) := by
      have hcont : Continuous (fun y : E ↦ ((⟨x, hx⟩ : s), y)) :=
        continuous_const.prodMk continuous_id
      exact hKclosed.preimage hcont
    have hKx_comp : IsCompact (K x) := hcomp.of_isClosed_subset hKx_closed (hmaps x hx)
    obtain ⟨y, hy⟩ := VI.exists_isVISolution_of_continuousOn
      (hKconv x hx) hKx_comp (hKne x hx)
      (continuous_const.continuousOn : ContinuousOn (fun _ : E ↦ F x) (K x))
    exact ⟨y, hy.1, hy.2⟩
  obtain ⟨x, hx, hxS⟩ := kakutani_fixedPoint hconv hcomp hne hgraph hSmaps hSconv hSne
  exact ⟨x, hx, hxS.1, hxS.2⟩

/-- **Infinite-dimensional Hilbert-space moving-set QVI existence and uniqueness (`10.06`,
[harker1991]).** On any complete real Hilbert space `H` (no finite dimension or compactness), if
`K x = (m x + ·) '' C` with nonempty closed convex `C`, `F` is `μ`-strongly monotone and
`L`-Lipschitz, `m` is `κ`-Lipschitz, and `2 * κ + ρ < 1` where `ρ = √(1 - 2αμ + α²L²)` for `α > 0`,
then `QVI(F, K)` admits a unique solution in `H`. This differs from [harker1991] Section 2 by
working on arbitrary complete real Hilbert spaces via Banach contraction for moving-set
projections. -/
@[main_result, cite harker1991 "Section 2, strongly monotone QVI contraction" (relation := adapted)]
theorem existsUnique_isQVISolution_movingSet_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {F : H → H} {m : H → H} {μ L κ α : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ)
    (hmono : ∀ x y, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hFlip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hmlip : ∀ x y, ‖m x - m y‖ ≤ κ * ‖x - y‖)
    (hL2 : 0 ≤ 1 - 2 * α * μ + α ^ 2 * L ^ 2)
    (hcontr : 2 * κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) < 1) :
    ∃! x : H, IsQVISolution (fun u ↦ innerSL ℝ (F u)) (fun u ↦ (m u + ·) '' C) x := by
  let P := metricProjection C
  have hP : IsMetricProjection C P :=
    isMetricProjection_metricProjection hCne hCclosed.isComplete hCconv
  let T : H → H := fun x ↦ m x + P (x - α • F x - m x)
  have hPne : ∀ u v, ‖P u - P v‖ ≤ ‖u - v‖ := fun u v ↦ by
    have h1 := hP.firmlyNonexpansive u v
    have h2 : ⟪P u - P v, u - v⟫_ℝ ≤ ‖P u - P v‖ * ‖u - v‖ := real_inner_le_norm _ _
    by_cases h0 : ‖P u - P v‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hp : 0 < ‖P u - P v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hstep : ∀ x y, ‖(x - α • F x) - (y - α • F y)‖ ≤
      Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) * ‖x - y‖ := by
    intro x y
    have hsq : ‖(x - α • F x) - (y - α • F y)‖ ^ 2 ≤
        (1 - 2 * α * μ + α ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
      have hre : (x - α • F x) - (y - α • F y) = (x - y) - α • (F x - F y) := by
        rw [smul_sub]; abel
      rw [hre, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le,
        mul_pow]
      have hf2 : ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
        have h1 := hFlip x y
        nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
      have hm1 : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, F x - F y⟫_ℝ := by
        rw [real_inner_comm]; exact hmono x y
      nlinarith [sq_nonneg α]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hL2, Real.sqrt_sq (norm_nonneg _)] at hs
  have hTlip : ∀ x y, ‖T x - T y‖ ≤ (2 * κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2)) *
      ‖x - y‖ := by
    intro x y
    have hre : T x - T y = (m x - m y) + (P (x - α • F x - m x) - P (y - α • F y - m y)) := by
      dsimp only [T]; abel
    rw [hre]
    calc ‖(m x - m y) + (P (x - α • F x - m x) - P (y - α • F y - m y))‖
      _ ≤ ‖m x - m y‖ + ‖P (x - α • F x - m x) - P (y - α • F y - m y)‖ := norm_add_le _ _
      _ ≤ ‖m x - m y‖ + ‖(x - α • F x - m x) - (y - α • F y - m y)‖ := by
          gcongr; exact hPne _ _
      _ ≤ ‖m x - m y‖ + (‖(x - α • F x) - (y - α • F y)‖ + ‖m x - m y‖) := by
          have he : (x - α • F x - m x) - (y - α • F y - m y) =
              ((x - α • F x) - (y - α • F y)) - (m x - m y) := by abel
          rw [he]; gcongr; exact norm_sub_le _ _
      _ = 2 * ‖m x - m y‖ + ‖(x - α • F x) - (y - α • F y)‖ := by ring
      _ ≤ 2 * (κ * ‖x - y‖) + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) * ‖x - y‖ := by
          gcongr; exacts [hmlip x y, hstep x y]
      _ = (2 * κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2)) * ‖x - y‖ := by ring
  let q : NNReal := ⟨2 * κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2), by positivity⟩
  have hq : q < 1 := by exact_mod_cast hcontr
  have hc : ContractingWith q T :=
    ⟨hq, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hTlip x y⟩
  have hiff : ∀ x,
      IsQVISolution (fun u ↦ innerSL ℝ (F u)) (fun u ↦ (m u + ·) '' C) x ↔ T x = x := by
    intro x
    constructor
    · rintro ⟨⟨c, hcC, hxc⟩, hvi⟩
      have hxc' : c = x - m x := eq_sub_of_add_eq' hxc
      have hpc : P (x - α • F x - m x) = c := by
        refine hP.eq_of_inner_le_zero (a := x - α • F x - m x) hcC fun u hu ↦ ?_
        have hmem : m x + u ∈ (m x + ·) '' C := ⟨u, hu, rfl⟩
        have hv := hvi (m x + u) hmem
        simp only [innerSL_apply_apply] at hv
        have he1 : x - α • F x - m x - c = -(α • F x) := by rw [hxc']; abel
        have he2 : m x + u - x = u - c := by rw [hxc']; abel
        rw [he2] at hv
        rw [he1, inner_neg_left, real_inner_smul_left]
        nlinarith
      dsimp only [T]
      rw [hpc]
      exact hxc
    · intro hfix
      have hmem : x ∈ (m x + ·) '' C :=
        ⟨P (x - α • F x - m x), (hP _).1, hfix⟩
      refine ⟨hmem, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hpr := (hP (x - α • F x - m x)).2 hu
      have hpx : P (x - α • F x - m x) = x - m x := eq_sub_of_add_eq' hfix
      rw [hpx] at hpr
      have he1 : x - α • F x - m x - (x - m x) = -(α • F x) := by abel
      have he2 : u - (x - m x) = (m x + u) - x := by abel
      rw [he1, he2, inner_neg_left, real_inner_smul_left] at hpr
      simp only [innerSL_apply_apply]
      nlinarith
  refine ⟨hc.fixedPoint T, (hiff _).mpr hc.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  exact hc.fixedPoint_unique ((hiff y).mp hy)

end QVI

section NonSharedGeneralizedGame

variable {ι : Type*} {E : ι → Type*}

/-- The product of all players' opponent-dependent feasible sets at profile `x`. -/
def GeneralizedGame.productFeasible (G : GeneralizedGame ι E) (x : ∀ i, E i) : Set (∀ i, E i) :=
  Set.univ.pi fun i ↦ G.feasible i x

/-- Player `i`'s individual gradient in a `GeneralizedGame`. -/
noncomputable def GeneralizedGame.individualGradient (G : GeneralizedGame ι E) [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (i : ι) (x : ∀ j, E j) : StrongDual ℝ (E i) :=
  fderiv ℝ (fun y ↦ G.loss i (Game.deviate x i y)) (x i)

/-- The pseudo-gradient operator of a `GeneralizedGame`. -/
noncomputable def GeneralizedGame.operator (G : GeneralizedGame ι E) [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (x : ∀ j, E j) : StrongDual ℝ (∀ j, E j) :=
  ∑ i, (G.individualGradient i x).comp (ContinuousLinearMap.proj i)

/-- A smooth QVI equilibrium of a non-shared `GeneralizedGame`. -/
def GeneralizedGame.IsQVIEquilibrium (G : GeneralizedGame ι E) [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (x : ∀ i, E i) : Prop :=
  IsQVISolution G.operator G.productFeasible x

/-- A nonsmooth Nikaido–Isoda QVI equilibrium of a non-shared `GeneralizedGame`. -/
def GeneralizedGame.IsNonsmoothQVIEquilibrium (G : GeneralizedGame ι E) [Fintype ι] [DecidableEq ι]
    (x : ∀ i, E i) : Prop :=
  x ∈ G.productFeasible x ∧
    ∀ y ∈ G.productFeasible x, ∑ i, (G.loss i x - G.loss i (Game.deviate x i (y i))) ≤ 0

/-- **Every smooth QVI equilibrium is a GNE (`10.06`, arbitrary non-shared constraints).** -/
@[main_result, folklore]
theorem qvi_isGeneralizedNashEquilibrium (G : GeneralizedGame ι E) [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {x : ∀ i, E i}
    (hqvi : G.IsQVIEquilibrium x)
    (hloss : ∀ i, ConvexOn ℝ (G.feasible i x) (fun z ↦ G.loss i (Game.deviate x i z)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ G.loss i (Game.deviate x i z)) (x i)) :
    G.IsGeneralizedNashEquilibrium x := by
  have hx : ∀ i, x i ∈ G.feasible i x := fun i ↦ hqvi.1 i (mem_univ i)
  refine ⟨hx, fun i y hy ↦ ?_⟩
  have hdev : Game.deviate x i y ∈ G.productFeasible x := fun j _ ↦ by
    by_cases hj : j = i
    · subst hj; simpa [Game.deviate_same] using hy
    · simpa [Game.deviate_of_ne _ hj] using hx j
  have hvi := hqvi.2 (Game.deviate x i y) hdev
  have hsum : G.operator x (Game.deviate x i y - x) = G.individualGradient i x (y - x i) := by
    simp only [GeneralizedGame.operator, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp [Game.deviate_same]
    · intro j _ hj; simp [Game.deviate_of_ne _ hj]
    · simp
  rw [hsum] at hvi
  have htan := (hloss i).fderiv_apply_sub_le (hx i) hy (DifferentiableAt.hasFDerivAt (hdiff i))
  simp only [Game.deviate_self] at htan
  exact sub_nonneg.mp (hvi.trans htan)

/-- **Every nonsmooth Nikaido–Isoda QVI equilibrium is a GNE (`10.06`, non-shared constraints).** -/
@[main_result, folklore]
theorem nonsmoothQVI_isGeneralizedNashEquilibrium (G : GeneralizedGame ι E) [Fintype ι]
    [DecidableEq ι] {x : ∀ i, E i} (hqvi : G.IsNonsmoothQVIEquilibrium x) :
    G.IsGeneralizedNashEquilibrium x := by
  have hx : ∀ i, x i ∈ G.feasible i x := fun i ↦ hqvi.1 i (mem_univ i)
  refine ⟨hx, fun i y hy ↦ ?_⟩
  have hdev : Game.deviate x i y ∈ G.productFeasible x := fun j _ ↦ by
    by_cases hj : j = i
    · subst hj; simpa [Game.deviate_same] using hy
    · simpa [Game.deviate_of_ne _ hj] using hx j
  have hni := hqvi.2 (Game.deviate x i y) hdev
  have hsum : ∑ j, (G.loss j x - G.loss j (Game.deviate x j (Game.deviate x i y j))) =
      G.loss i x - G.loss i (Game.deviate x i y) := by
    rw [Finset.sum_eq_single i]
    · simp [Game.deviate_same]
    · intro j _ hj; simp [Game.deviate_of_ne _ hj]
    · simp
  rw [hsum, sub_nonpos] at hni
  exact hni

/-- **Arrow–Debreu / Facchinei–Kanzow non-shared GNE existence (`10.06`, [facchinei2007]).**
In a finite-player finite-dimensional generalized game with compact convex base domain `s`,
continuous losses, own-quasiconvex losses on each `G.feasible i x`, and nonempty convex closed-graph
sequentially lower-hemicontinuous coupled feasible sets `G.feasible i x`, there exists a
generalized Nash equilibrium in `s`. This differs from [facchinei2007] Theorem 4.1 by proving the
quasiconvex Kakutani fixed-point step directly on the joint best-response correspondence. -/
@[main_result, cite facchinei2007 "Theorem 4.1, generalized Nash existence" (relation := adapted)]
theorem exists_generalizedNash_of_compact_coupled (G : GeneralizedGame ι E)
    [Finite ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {s : ∀ i, Set (E i)}
    (hsconv : ∀ i, Convex ℝ (s i))
    (hscomp : ∀ i, IsCompact (s i))
    (hsne : ∀ i, (s i).Nonempty)
    (hmaps : ∀ i, ∀ x ∈ Set.univ.pi s, G.feasible i x ⊆ s i)
    (hKconv : ∀ i, ∀ x ∈ Set.univ.pi s, Convex ℝ (G.feasible i x))
    (hKne : ∀ i, ∀ x ∈ Set.univ.pi s, (G.feasible i x).Nonempty)
    (hKclosed : ∀ i, IsClosed {p : (Set.univ.pi s) × E i | p.2 ∈ G.feasible i p.1})
    (hKlhc : ∀ i, ∀ x ∈ Set.univ.pi s, ∀ y ∈ G.feasible i x, ∀ u : ℕ → (∀ j, E j),
      (∀ k, u k ∈ Set.univ.pi s) → Tendsto u atTop (𝓝 x) →
        ∃ v : ℕ → E i, (∀ k, v k ∈ G.feasible i (u k)) ∧ Tendsto v atTop (𝓝 y))
    (hcont : ∀ i, ContinuousOn (G.loss i) (Set.univ.pi s))
    (hquasi : ∀ i, ∀ x ∈ Set.univ.pi s,
      QuasiconvexOn ℝ (G.feasible i x) (fun z ↦ G.loss i (Game.deviate x i z))) :
    ∃ x ∈ Set.univ.pi s, G.IsGeneralizedNashEquilibrium x := by
  let S : Set (∀ i, E i) := Set.univ.pi s
  have hSconv : Convex ℝ S := convex_pi fun i _ ↦ hsconv i
  have : Fintype ι := Fintype.ofFinite ι
  have hScomp : IsCompact S := isCompact_univ_pi hscomp
  have hSne : S.Nonempty := by
    choose x hx using hsne
    exact ⟨x, fun i _ ↦ hx i⟩
  let BR : (∀ i, E i) → Set (∀ i, E i) := fun x ↦
    {y | (∀ i, y i ∈ G.feasible i x) ∧
      ∀ i, ∀ z ∈ G.feasible i x, G.loss i (Game.deviate x i (y i)) ≤ G.loss i (Game.deviate x i z)}
  have hdev_cont : ∀ i, ContinuousOn (fun p : (∀ j, E j) × E i ↦ Game.deviate p.1 i p.2)
      (Set.univ) := fun i ↦ (continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj
          have : (fun p : (∀ k, E k) × E j ↦ Game.deviate p.1 j p.2 j) = Prod.snd := by
            funext p; exact Game.deviate_same p.1 j p.2
          rw [this]; exact continuous_snd
        · have : (fun p : (∀ k, E k) × E i ↦ Game.deviate p.1 i p.2 j) =
              fun p ↦ p.1 j := by
            funext p; exact Game.deviate_of_ne p.1 hj p.2
          rw [this]; exact (continuous_apply j).comp continuous_fst).continuousOn
  have hgraph : IsClosed {p : S × (∀ i, E i) | p.2 ∈ BR p.1} := by
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hlim
    have h1 : Tendsto (fun k ↦ ((u k).1 : ∀ j, E j)) atTop (𝓝 (p.1 : ∀ j, E j)) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun k ↦ (u k).2) atTop (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have hpK : ∀ i, p.2 i ∈ G.feasible i p.1 := by
      intro i
      have hpair : Tendsto (fun k ↦ ((u k).1, (u k).2 i)) atTop (𝓝 (p.1, p.2 i)) :=
        (continuous_fst.tendsto _ |>.comp hlim).prodMk_nhds
          (((continuous_apply i).tendsto _).comp h2)
      exact (hKclosed i).mem_of_tendsto hpair (Eventually.of_forall fun k ↦ (hu k).1 i)
    refine ⟨hpK, fun i z hz ↦ ?_⟩
    obtain ⟨v, hvK, hvlim⟩ := hKlhc i p.1 p.1.2 z hz (fun k ↦ ((u k).1 : ∀ j, E j))
      (fun k ↦ (u k).1.2) h1
    have hLlim : Tendsto (fun k ↦ G.loss i (Game.deviate (u k).1 i ((u k).2 i))) atTop
        (𝓝 (G.loss i (Game.deviate p.1 i (p.2 i)))) := by
      have hd : Tendsto (fun k ↦ Game.deviate (u k).1 i ((u k).2 i)) atTop
          (𝓝 (Game.deviate p.1 i (p.2 i))) :=
        ((hdev_cont i).continuousWithinAt (mem_univ _)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (h1.prodMk_nhds (((continuous_apply i).tendsto _).comp h2))
            (Eventually.of_forall fun _ ↦ mem_univ _))
      have hd_mem : ∀ k, Game.deviate (u k).1 i ((u k).2 i) ∈ S := fun k j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa [Game.deviate_same] using hmaps j (u k).1 (u k).1.2 ((hu k).1 j)
        · simpa [Game.deviate_of_ne _ hj] using (u k).1.2 j (mem_univ j)
      have hpmem : Game.deviate p.1 i (p.2 i) ∈ S := fun j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa [Game.deviate_same] using hmaps j p.1 p.1.2 (hpK j)
        · simpa [Game.deviate_of_ne _ hj] using p.1.2 j (mem_univ j)
      exact ((hcont i).continuousWithinAt hpmem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd (Eventually.of_forall hd_mem))
    have hRlim : Tendsto (fun k ↦ G.loss i (Game.deviate (u k).1 i (v k))) atTop
        (𝓝 (G.loss i (Game.deviate p.1 i z))) := by
      have hd : Tendsto (fun k ↦ Game.deviate (u k).1 i (v k)) atTop
          (𝓝 (Game.deviate p.1 i z)) :=
        ((hdev_cont i).continuousWithinAt (mem_univ _)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (h1.prodMk_nhds hvlim) (Eventually.of_forall fun _ ↦ mem_univ _))
      have hd_mem : ∀ k, Game.deviate (u k).1 i (v k) ∈ S := fun k j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa [Game.deviate_same] using hmaps j (u k).1 (u k).1.2 (hvK k)
        · simpa [Game.deviate_of_ne _ hj] using (u k).1.2 j (mem_univ j)
      have hpmem : Game.deviate p.1 i z ∈ S := fun j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa [Game.deviate_same] using hmaps j p.1 p.1.2 hz
        · simpa [Game.deviate_of_ne _ hj] using p.1.2 j (mem_univ j)
      exact ((hcont i).continuousWithinAt hpmem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd (Eventually.of_forall hd_mem))
    exact le_of_tendsto_of_tendsto hLlim hRlim
      (Eventually.of_forall fun k ↦ (hu k).2 i (v k) (hvK k))
  have hBRmaps : ∀ x ∈ S, BR x ⊆ S := fun x hx y hy i _ ↦ hmaps i x hx (hy.1 i)
  have hBRconv : ∀ x ∈ S, Convex ℝ (BR x) := by
    intro x hx y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨fun i ↦ hKconv i x hx (hy₁.1 i) (hy₂.1 i) ha hb hab, fun i z hz ↦ ?_⟩
    have hsub : G.loss i (Game.deviate x i ((a • y₁ + b • y₂) i)) ≤
        max (G.loss i (Game.deviate x i (y₁ i))) (G.loss i (Game.deviate x i (y₂ i))) := by
      have hm := hquasi i x hx (max (G.loss i (Game.deviate x i (y₁ i)))
        (G.loss i (Game.deviate x i (y₂ i))))
      have hmem := hm ⟨hy₁.1 i, le_max_left _ _⟩ ⟨hy₂.1 i, le_max_right _ _⟩ ha hb hab
      simpa only [Pi.add_apply, Pi.smul_apply] using hmem.2
    exact hsub.trans (max_le (hy₁.2 i z hz) (hy₂.2 i z hz))
  have hBRne : ∀ x ∈ S, (BR x).Nonempty := by
    intro x hx
    have hmin : ∀ i, ∃ yi ∈ G.feasible i x,
        ∀ z ∈ G.feasible i x, G.loss i (Game.deviate x i yi) ≤ G.loss i (Game.deviate x i z) := by
      intro i
      have hKcl : IsClosed (G.feasible i x) :=
        (hKclosed i).preimage ((continuous_const (y := (⟨x, hx⟩ : S))).prodMk continuous_id)
      have hKcp : IsCompact (G.feasible i x) := (hscomp i).of_isClosed_subset hKcl (hmaps i x hx)
      have hc : ContinuousOn (fun z : E i ↦ G.loss i (Game.deviate x i z)) (G.feasible i x) := by
        refine (hcont i).comp
          ((hdev_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ _ ↦ mem_univ _)) fun z hz j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simpa [Game.deviate_same] using hmaps j x hx hz
        · simpa [Game.deviate_of_ne _ hj] using hx j (mem_univ j)
      obtain ⟨yi, hyi, hle⟩ := hKcp.exists_isMinOn (hKne i x hx) hc
      exact ⟨yi, hyi, fun z hz ↦ hle hz⟩
    choose y hyK hyopt using hmin
    exact ⟨y, hyK, hyopt⟩
  obtain ⟨x, hx, hxBR⟩ := kakutani_fixedPoint hSconv hScomp hSne hgraph hBRmaps hBRconv hBRne
  refine ⟨x, hx, hxBR.1, fun i z hz ↦ ?_⟩
  simpa only [Game.deviate_self] using hxBR.2 i z hz

/-- **Infinite-dimensional Hilbert-space moving-set GNE existence (`10.06`, [facchinei2007]).**
Direct corollary of `existsUnique_isQVISolution_movingSet_hilbert` on an arbitrary complete real
Hilbert space `H` with no compactness or finite-dimensionality assumption. This differs from
[facchinei2007] Section 4 by using Banach contraction on moving-set projections in arbitrary
complete real Hilbert spaces. -/
@[main_result, cite facchinei2007 "Section 4, Hilbert-space moving-set GNE" (relation := adapted)]
theorem existsUnique_generalizedNash_movingSet_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {F : H → H} {m : H → H} {μ L κ α : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ)
    (hmono : ∀ x y, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hFlip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hmlip : ∀ x y, ‖m x - m y‖ ≤ κ * ‖x - y‖)
    (hL2 : 0 ≤ 1 - 2 * α * μ + α ^ 2 * L ^ 2)
    (hcontr : 2 * κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) < 1) :
    ∃! x : H, x ∈ (m x + ·) '' C ∧ ∀ y ∈ (m x + ·) '' C, 0 ≤ ⟪F x, y - x⟫_ℝ := by
  simpa only [IsQVISolution, innerSL_apply_apply] using
    existsUnique_isQVISolution_movingSet_hilbert hCne hCclosed hCconv hα hκ hmono hFlip hmlip hL2
      hcontr

end NonSharedGeneralizedGame

section CoerciveAndTikhonovVE

variable {ι : Type*} {E : ι → Type*}

/-- **Noncompact coercive variational equilibrium in reflexive Banach spaces (`10.08`).**
Removes compactness/boundedness of `S.feasibleProfiles` under pseudomonotonicity, hemicontinuity,
and asymptotic pairing coercivity. -/
@[main_result, folklore]
theorem exists_isVariationalEquilibrium_coercive_reflexive [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [NormedSpace.IsReflexive ℝ (∀ i, E i)]
    (S : SharedConstraintGame ι E)
    (hconv : Convex ℝ S.feasibleProfiles)
    (hclosed : IsClosed S.feasibleProfiles)
    {a : ∀ i, E i} (ha : a ∈ S.feasibleProfiles)
    (hp : VI.IsPseudomonotoneOn S.base.operator S.feasibleProfiles)
    (hh : VI.IsHemicontinuousOn S.base.operator S.feasibleProfiles)
    (hco : VI.IsPairingCoerciveOn S.base.operator S.feasibleProfiles a) :
    ∃ x, S.IsVariationalEquilibrium x :=
  VI.exists_isVISolution_of_pairingCoercive_reflexive_of_pseudomonotone
    hconv hclosed ha hp hh hco

/-- **Noncompact coercive variational equilibrium in proper normed spaces (`10.08`).**
Requires no monotonicity — only continuity and asymptotic pairing coercivity. -/
@[main_result, folklore]
theorem exists_isVariationalEquilibrium_coercive_proper [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [ProperSpace (∀ i, E i)]
    (S : SharedConstraintGame ι E)
    (hconv : Convex ℝ S.feasibleProfiles)
    (hclosed : IsClosed S.feasibleProfiles)
    {a : ∀ i, E i} (ha : a ∈ S.feasibleProfiles)
    (hc : ContinuousOn S.base.operator S.feasibleProfiles)
    (hco : VI.IsPairingCoerciveOn S.base.operator S.feasibleProfiles a) :
    ∃ x, S.IsVariationalEquilibrium x :=
  VI.exists_isVISolution_of_pairingCoercive_proper hconv hclosed ha hc hco

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Closedness and convexity of the solution set of a monotone hemicontinuous Hilbert-space VI. -/
private lemma isClosed_convex_viSolSet {C : Set H} {F : H → H}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hhemi : VI.IsHemicontinuousOn (fun x ↦ innerSL ℝ (F x)) C) :
    IsClosed {x : H | IsVISolution (fun u ↦ innerSL ℝ (F u)) C x} ∧
      Convex ℝ {x : H | IsVISolution (fun u ↦ innerSL ℝ (F u)) C x} := by
  have hm' : IsMonotoneOn (fun u ↦ innerSL ℝ (F u)) C := fun x hx y hy ↦ by
    simpa only [sub_apply, innerSL_apply_apply, ← inner_sub_left] using hmono x hx y hy
  have hminty : {x : H | IsVISolution (fun u ↦ innerSL ℝ (F u)) C x} =
      C ∩ ⋂ y ∈ C, {x : H | 0 ≤ ⟪F y, y - x⟫_ℝ} := by
    ext x
    constructor
    · intro hx
      have hm := (VI.isVISolution_iff_isMintySolution hCconv hm' hhemi).mp hx
      refine ⟨hm.1, mem_iInter₂.mpr fun y hy ↦ ?_⟩
      change 0 ≤ ⟪F y, y - x⟫_ℝ
      simpa only [innerSL_apply_apply] using hm.2 hy
    · rintro ⟨hxC, hx⟩
      refine (VI.isVISolution_iff_isMintySolution hCconv hm' hhemi).mpr ⟨hxC, fun y hy ↦ ?_⟩
      have h : 0 ≤ ⟪F y, y - x⟫_ℝ := mem_iInter₂.mp hx y hy
      simpa only [innerSL_apply_apply] using h
  rw [hminty]
  refine ⟨hCclosed.inter (isClosed_biInter fun y _ ↦
      isClosed_le continuous_const (continuous_const.inner (continuous_const.sub continuous_id))),
    hCconv.inter (convex_iInter₂ fun y _ ↦ fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_)⟩
  have hsub : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
    have hy1 : (a + b) • y = y := by rw [hab, one_smul]
    calc y - (a • x₁ + b • x₂)
      _ = (a + b) • y - (a • x₁ + b • x₂) := by rw [hy1]
      _ = (a • y - a • x₁) + (b • y - b • x₂) := by rw [add_smul]; abel
      _ = a • (y - x₁) + b • (y - x₂) := by rw [smul_sub, smul_sub]
  dsimp only [mem_ofPred_eq] at hx₁ hx₂ ⊢
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

/-- **Unique minimum-norm variational equilibrium (`10.08`, [facchinei2007]).**
On an arbitrary complete real Hilbert space `H`, when `C` is closed and convex and `F` is monotone
and hemicontinuous with a nonempty VI solution set, there exists a unique minimum-norm solution
`xMin` minimizing `‖x‖` over all variational equilibria. This differs from [facchinei2007]
Chapter 12 by working in arbitrary (possibly non-separable) complete real Hilbert spaces. -/
@[main_result, cite facchinei2007 "Section 5, minimum-norm variational equilibrium selection"
    (relation := adapted)]
theorem existsUnique_minNorm_variationalEquilibrium {C : Set H} {F : H → H}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hhemi : VI.IsHemicontinuousOn (fun x ↦ innerSL ℝ (F x)) C)
    (hne : ∃ x, IsVISolution (fun u ↦ innerSL ℝ (F u)) C x) :
    ∃! xMin : H, IsVISolution (fun u ↦ innerSL ℝ (F u)) C xMin ∧
      ∀ y, IsVISolution (fun u ↦ innerSL ℝ (F u)) C y → ‖xMin‖ ≤ ‖y‖ := by
  let Sol := {x : H | IsVISolution (fun u ↦ innerSL ℝ (F u)) C x}
  obtain ⟨hSclosed, hSconv⟩ := isClosed_convex_viSolSet hCclosed hCconv hmono hhemi
  have hP := isMetricProjection_metricProjection hne hSclosed.isComplete hSconv
  let xMin := metricProjection Sol 0
  have hxMin_spec := hP 0
  have hnorm_le : ∀ y ∈ Sol, ‖xMin‖ ≤ ‖y‖ := fun y hy ↦ by
    have hip := hxMin_spec.2 hy
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right] at hip
    have hip' : ‖xMin‖ ^ 2 ≤ ⟪xMin, y⟫_ℝ := by
      have hself : ⟪xMin, xMin⟫_ℝ = ‖xMin‖ ^ 2 := real_inner_self_eq_norm_sq xMin
      change 0 ≤ ⟪xMin, y⟫_ℝ - ⟪xMin, xMin⟫_ℝ at hip
      linarith
    have hcs := real_inner_le_norm xMin y
    have hsq : ‖xMin‖ ^ 2 ≤ ‖xMin‖ * ‖y‖ := hip'.trans hcs
    by_cases h0 : ‖xMin‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hp : 0 < ‖xMin‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  refine ⟨xMin, ⟨hxMin_spec.1, fun y hy ↦ hnorm_le y hy⟩, fun y ⟨hyS, hymin⟩ ↦ ?_⟩
  have hle1 : ‖y‖ ≤ ‖xMin‖ := hymin xMin hxMin_spec.1
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xMin ∈ Sol :=
    hSconv hyS hxMin_spec.1 (by norm_num) (by norm_num) (by norm_num)
  have hle2 : ‖xMin‖ ≤ ‖(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xMin‖ := hnorm_le _ hmid
  have hpar := parallelogram_law_with_norm ℝ y xMin
  have hsum : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xMin = (1 / 2 : ℝ) • (y + xMin) := by
    rw [smul_add]
  rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle2
  have hle2_sq : ‖xMin‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y + xMin‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle2 2
  have hle1_sq : ‖y‖ ^ 2 ≤ ‖xMin‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
  have hzero : ‖y - xMin‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - xMin)]))

/-- **Existence and uniqueness of Tikhonov-regularized variational equilibria (`10.08`,
[facchinei2007]).** For any `ε > 0`, adding `ε • id` to a monotone hemicontinuous operator on a
nonempty closed convex set in a complete real Hilbert space yields a unique regularized VE. This
differs from [facchinei2007] Section 5 by working in arbitrary complete real Hilbert spaces. -/
@[main_result, cite facchinei2007 "Section 5, Tikhonov regularization for VE"
    (relation := adapted)]
theorem existsUnique_tikhonov_variationalEquilibrium {C : Set H} {F : H → H} {ε : ℝ}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hε : 0 < ε)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hhemi : VI.IsHemicontinuousOn (fun x ↦ innerSL ℝ (F x)) C) :
    ∃! x : H, IsVISolution (fun u ↦ innerSL ℝ (F u + ε • u)) C x := by
  let Fε : H → StrongDual ℝ H := fun u ↦ innerSL ℝ (F u + ε • u)
  have hsm : IsStronglyMonotoneOn ε Fε C := fun x hx y hy ↦ by
    have hm := hmono x hx y hy
    change ε * ‖x - y‖ ^ 2 ≤ (Fε x - Fε y) (x - y)
    simp only [Fε, sub_apply, innerSL_apply_apply, ← inner_sub_left]
    have he : (F x + ε • x) - (F y + ε • y) = (F x - F y) + ε • (x - y) := by
      rw [smul_sub]; abel
    rw [he, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hhε : VI.IsHemicontinuousOn Fε C := by
    intro x hx y hy
    have h1 := hhemi hx hy
    have h2 : Continuous fun t : ℝ ↦ innerSL ℝ (ε • (x + t • (y - x))) (y - x) := by
      have heq : (fun t : ℝ ↦ innerSL ℝ (ε • (x + t • (y - x))) (y - x)) =
          fun t : ℝ ↦ ε * (⟪x, y - x⟫_ℝ + t * ⟪y - x, y - x⟫_ℝ) := by
        funext t
        rw [innerSL_apply_apply, real_inner_smul_left, inner_add_left, real_inner_smul_left]
      rw [heq]
      exact (continuous_const.add (continuous_id.mul continuous_const)).const_mul ε
    have hsum : (fun t : ℝ ↦ Fε (x + t • (y - x)) (y - x)) =
        fun t ↦ (innerSL ℝ (F (x + t • (y - x))) (y - x)) +
          innerSL ℝ (ε • (x + t • (y - x))) (y - x) := by
      funext t; simp [Fε, innerSL_apply_apply]
    rw [hsum]
    exact h1.add h2.continuousWithinAt
  exact VI.existsUnique_isVISolution_of_isStronglyMonotoneOn hCconv hCclosed hCne hε hsm hhε

/-- **Strong convergence of Tikhonov-regularized variational equilibria (`10.08`,
[facchinei2007]).** On an arbitrary (possibly non-separable) complete real Hilbert space `H`, for
any sequence `ε k > 0` with `ε k → 0`, the unique solutions `x k` of `VI(F + ε k • id, C)` converge
**strongly** in norm to the unique minimum-norm variational equilibrium `xMin` of `VI(F, C)`. This
differs from [facchinei2007] Section 5 by proving strong convergence without finite-dimensionality
or sequential extraction via unique weak cluster points. -/
@[main_result, cite facchinei2007 "Section 5, Tikhonov strong convergence to minimum-norm VE"
    (relation := adapted)]
theorem tikhonov_variationalEquilibrium_strong_convergence {C : Set H} {F : H → H}
    {ε : ℕ → ℝ} {x : ℕ → H} {xMin : H}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hmono : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪F u - F v, u - v⟫_ℝ)
    (hhemi : VI.IsHemicontinuousOn (fun u ↦ innerSL ℝ (F u)) C)
    (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hx_sol : ∀ k, IsVISolution (fun u ↦ innerSL ℝ (F u + ε k • u)) C (x k))
    (hxMin_sol : IsVISolution (fun u ↦ innerSL ℝ (F u)) C xMin)
    (hxMin_norm : ∀ y, IsVISolution (fun u ↦ innerSL ℝ (F u)) C y → ‖xMin‖ ≤ ‖y‖) :
    Tendsto x atTop (𝓝 xMin) := by
  have hm' : IsMonotoneOn (fun u ↦ innerSL ℝ (F u)) C := fun u hu v hv ↦ by
    simpa only [sub_apply, innerSL_apply_apply, ← inner_sub_left] using hmono u hu v hv
  have hinner_le : ∀ k, ⟪x k, x k - xMin⟫_ℝ ≤ 0 := by
    intro k
    have h1 := (hx_sol k).2 hxMin_sol.1
    have h2 := hxMin_sol.2 (hx_sol k).1
    have h3 := hmono (x k) (hx_sol k).1 xMin hxMin_sol.1
    simp only [innerSL_apply_apply, inner_add_left, real_inner_smul_left] at h1 h2
    have hF_rev : ⟪F (x k), xMin - x k⟫_ℝ = -⟪F (x k), x k - xMin⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hdiff : ⟪F (x k) - F xMin, x k - xMin⟫_ℝ =
        ⟪F (x k), x k - xMin⟫_ℝ - ⟪F xMin, x k - xMin⟫_ℝ := inner_sub_left _ _ _
    have hpos : 0 ≤ ⟪F (x k), x k - xMin⟫_ℝ := by linarith
    have hx_rev : ⟪x k, xMin - x k⟫_ℝ = -⟪x k, x k - xMin⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hεk := hε_pos k
    nlinarith
  have hnorm_bd : ∀ k, ‖x k‖ ≤ ‖xMin‖ := by
    intro k
    have h1 := hinner_le k
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
    have hcs := real_inner_le_norm (x k) xMin
    nlinarith [norm_nonneg (x k), norm_nonneg xMin]
  have hsq_le : ∀ k, ‖x k - xMin‖ ^ 2 ≤ ⟪xMin, xMin - x k⟫_ℝ := by
    intro k
    have h1 := hinner_le k
    rw [norm_sub_sq_real]
    have h2 : ⟪x k, x k - xMin⟫_ℝ = ‖x k‖ ^ 2 - ⟪x k, xMin⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have h3 : ⟪xMin, xMin - x k⟫_ℝ = ‖xMin‖ ^ 2 - ⟪x k, xMin⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  have hcomp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall 0 ‖xMin‖) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_closedBall 0 ‖xMin‖
  have hmem_ball : ∀ᶠ k in atTop, toWeakSpace ℝ H (x k) ∈
      toWeakSpace ℝ H '' Metric.closedBall 0 ‖xMin‖ :=
    Eventually.of_forall fun k ↦ ⟨x k, mem_closedBall_zero_iff.mpr (hnorm_bd k), rfl⟩
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xMin)) := by
    refine hcomp.tendsto_nhds_of_unique_mapClusterPt hmem_ball fun w _ hw ↦ ?_
    let u : H := (toWeakSpace ℝ H).symm w
    have hwu : w = toWeakSpace ℝ H u := ((toWeakSpace ℝ H).apply_symm_apply w).symm
    rw [hwu] at hw ⊢
    have hCweak : IsClosed (toWeakSpace ℝ H '' C) :=
      hCconv.isClosed_toWeakSpace_image hCclosed
    have huC : u ∈ C := by
      have hm : toWeakSpace ℝ H u ∈ toWeakSpace ℝ H '' C :=
        hCweak.mem_of_mapClusterPt hw (Eventually.of_forall fun k ↦ ⟨x k, (hx_sol k).1, rfl⟩)
      obtain ⟨v, hv, hvu⟩ := hm
      have : v = u := (toWeakSpace ℝ H).injective hvu
      rwa [← this]
    have hminty : VI.IsMintySolution (fun v ↦ innerSL ℝ (F v)) C u := by
      refine ⟨huC, fun y hy ↦ ?_⟩
      simp only [innerSL_apply_apply]
      have hge_neg : ∀ δ : ℝ, 0 < δ → -δ ≤ ⟪F y, y - u⟫_ℝ := by
        intro δ hδ
        let Sδ : Set (WeakSpace ℝ H) := {v | -δ ≤ ⟪F y, y - (toWeakSpace ℝ H).symm v⟫_ℝ}
        have hSδ_cl : IsClosed Sδ := by
          have heval : Continuous (fun v : WeakSpace ℝ H ↦
              (innerSL ℝ (F y)) ((toWeakSpace ℝ H).symm v)) :=
            WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (F y))
          have heval' : Continuous (fun v : WeakSpace ℝ H ↦
              ⟪F y, (toWeakSpace ℝ H).symm v⟫_ℝ) := by
            simpa only [innerSL_apply_apply] using heval
          have hc : Continuous (fun v : WeakSpace ℝ H ↦
              ⟪F y, y⟫_ℝ - ⟪F y, (toWeakSpace ℝ H).symm v⟫_ℝ) :=
            continuous_const.sub heval'
          simpa only [Sδ, inner_sub_right] using isClosed_le continuous_const hc
        have hev : ∀ᶠ k in atTop, toWeakSpace ℝ H (x k) ∈ Sδ := by
          have hbd_lim : Tendsto (fun k ↦ ε k * (‖xMin‖ * (‖y‖ + ‖xMin‖))) atTop (𝓝 0) := by
            simpa only [zero_mul] using hε_lim.mul_const (‖xMin‖ * (‖y‖ + ‖xMin‖))
          filter_upwards [hbd_lim.eventually (Iio_mem_nhds hδ)] with k hk
          have h1 := (hx_sol k).2 hy
          have h2 := hmono y hy (x k) (hx_sol k).1
          simp only [innerSL_apply_apply, inner_add_left, real_inner_smul_left] at h1
          have hdiff : ⟪F y - F (x k), y - x k⟫_ℝ =
              ⟪F y, y - x k⟫_ℝ - ⟪F (x k), y - x k⟫_ℝ := inner_sub_left _ _ _
          have h3 : 0 ≤ ⟪F y, y - x k⟫_ℝ + ε k * ⟪x k, y - x k⟫_ℝ := by linarith
          have hcs : |⟪x k, y - x k⟫_ℝ| ≤ ‖xMin‖ * (‖y‖ + ‖xMin‖) :=
            (abs_real_inner_le_norm _ _).trans (by
              have := hnorm_bd k
              have hyx : ‖y - x k‖ ≤ ‖y‖ + ‖xMin‖ := (norm_sub_le _ _).trans (by linarith)
              exact mul_le_mul this hyx (norm_nonneg _) (norm_nonneg _))
          have hεk := hε_pos k
          have h4 : ε k * ⟪x k, y - x k⟫_ℝ ≤ ε k * (‖xMin‖ * (‖y‖ + ‖xMin‖)) := by
            have := (abs_le.mp hcs).2; nlinarith
          change -δ ≤ ⟪F y, y - (toWeakSpace ℝ H).symm (toWeakSpace ℝ H (x k))⟫_ℝ
          rw [LinearEquiv.symm_apply_apply]
          change ε k * (‖xMin‖ * (‖y‖ + ‖xMin‖)) < δ at hk
          linarith
        exact hSδ_cl.mem_of_mapClusterPt hw hev
      by_contra hlt; push Not at hlt
      have hmid := hge_neg (-(⟪F y, y - u⟫_ℝ) / 2) (by linarith)
      linarith
    have hu_vi : IsVISolution (fun v ↦ innerSL ℝ (F v)) C u :=
      (VI.isVISolution_iff_isMintySolution hCconv hm' hhemi).mpr hminty
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • xMin ∈ C :=
      hCconv huC hxMin_sol.1 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨_, hSconv⟩ := isClosed_convex_viSolSet hCclosed hCconv hmono hhemi
    have hmid_vi : IsVISolution (fun v ↦ innerSL ℝ (F v)) C
        ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • xMin) :=
      hSconv hu_vi hxMin_sol (by norm_num) (by norm_num) (by norm_num)
    have hle2 : ‖xMin‖ ≤ ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • xMin‖ := hxMin_norm _ hmid_vi
    have hpar := parallelogram_law_with_norm ℝ u xMin
    have hsum : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • xMin = (1 / 2 : ℝ) • (u + xMin) := by
      rw [smul_add]
    rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle2
    have hle2_sq : ‖xMin‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖u + xMin‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle2 2
    have hBweak : IsClosed (toWeakSpace ℝ H '' Metric.closedBall (0 : H) ‖xMin‖) :=
      (convex_closedBall (0 : H) ‖xMin‖).isClosed_toWeakSpace_image Metric.isClosed_closedBall
    have huNorm : ‖u‖ ≤ ‖xMin‖ := by
      have hm : toWeakSpace ℝ H u ∈ toWeakSpace ℝ H '' Metric.closedBall (0 : H) ‖xMin‖ :=
        hBweak.mem_of_mapClusterPt hw hmem_ball
      obtain ⟨v, hv, hvu⟩ := hm
      have : v = u := (toWeakSpace ℝ H).injective hvu
      rw [← this]
      exact mem_closedBall_zero_iff.mp hv
    have hu_sq : ‖u‖ ^ 2 ≤ ‖xMin‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huNorm 2
    have hzero : ‖u - xMin‖ ^ 2 ≤ 0 := by linarith
    have heq : u = xMin :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - xMin)]))
    rw [heq]
  -- Use weak convergence to drive `‖x k - xMin‖ ^ 2 ≤ ⟪xMin, xMin - x k⟫_ℝ → 0`
  have hinner_tend : Tendsto (fun k ↦ ⟪xMin, xMin - x k⟫_ℝ) atTop (𝓝 0) := by
    have h1 := tendsto_toWeakSpace_iff.mp hweak (innerSL ℝ xMin)
    have h2 : Tendsto (fun k ↦ ⟪xMin, x k⟫_ℝ) atTop (𝓝 ⟪xMin, xMin⟫_ℝ) := by
      simpa only [innerSL_apply_apply] using h1
    have h3 : Tendsto (fun k ↦ ⟪xMin, xMin⟫_ℝ - ⟪xMin, x k⟫_ℝ) atTop
        (𝓝 (⟪xMin, xMin⟫_ℝ - ⟪xMin, xMin⟫_ℝ)) := tendsto_const_nhds.sub h2
    simpa only [inner_sub_right, sub_self] using h3
  have hsq_tend : Tendsto (fun k ↦ ‖x k - xMin‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hinner_tend
  have hnorm_tend : Tendsto (fun k ↦ ‖x k - xMin‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

end CoerciveAndTikhonovVE

end OptimizationDynamics.Game
