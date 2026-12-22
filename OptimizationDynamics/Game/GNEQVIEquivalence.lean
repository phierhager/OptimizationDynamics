/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.WeakExistence
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
public import OptimizationDynamics.Game.GeneralizedNashQVI
public import OptimizationDynamics.VI.NormalConeCharacterization
import OptimizationDynamics.VI.QuasiVI

/-!
# Generalized Nash–QVI equivalence and Rosen normalized equilibria (`7.12`)

This module upgrades `GeneralizedNash.lean` and `GeneralizedNashQVI.lean` (reusing
`GeneralizedGame`, `SharedConstraintGame`, `IsQVISolution`, `operator`, `productFeasible`, and
`IsVariationalEquilibrium` without duplication) to full bidirectional Banach/Hilbert generality:

1. **Exact bidirectional GNE ↔ QVI equivalence on arbitrary real normed/Banach spaces**:
   - `gne_iff_qvi_banach` (`[harker1991]`): For any finite-player `GeneralizedGame` on arbitrary
     (possibly infinite-dimensional!) real normed spaces `E i` with convex own feasible sets and
     convex Fréchet differentiable own losses, `G.IsGeneralizedNashEquilibrium x ↔
     G.IsQVIEquilibrium x`.
   - `gne_iff_nonsmooth_qvi_banach` (`[facchinei2007]`): Exact bidirectional equivalence
     `G.IsGeneralizedNashEquilibrium x ↔ G.IsNonsmoothQVIEquilibrium x` with NO convexity or
     differentiability assumptions!
   - `gne_iff_normal_cone_inclusion` (`[facchinei2007]`): Exact generalized equation / normal-cone
     inclusion characterization `x ∈ G.productFeasible x ∧ -G.operator x ∈ normalCone ... x`.
2. **Rosen normalized GNEs & weighted variational equilibria (`[rosen1965]`, `[facchinei2007]`)**:
   - `IsNormalizedGNE`: For a `SharedConstraintGame` with shared convex inequality constraints
     `g k x ≤ 0` and positive player normalization weights `r : ι → ℝ` (`0 < r i`), requires a
     single common multiplier `μ ≥ 0` such that each player's scaled stationarity holds with
     weight `1 / r i` on `μ`.
   - `normalized_gne_iff_weighted_ve_of_slater`: Exact bidirectional equivalence between
     `r`-normalized GNEs and weighted variational equilibria on arbitrary real normed/Banach spaces
     under Slater's condition.
   - `exists_normalized_gne_reflexive`: Existence of `r`-normalized GNEs (and hence GNEs) on
     arbitrary reflexive real Banach spaces (no finite dimension!).
   - `exists_unique_normalized_gne_strongly_monotone_hilbert`: Existence and uniqueness of the
     `r`-normalized GNE on arbitrary complete real Hilbert spaces under strong monotonicity and
     hemicontinuity of the `r`-weighted pseudo-gradient.
3. **Infinite-dimensional reflexive Banach coupled-constraint GNE existence
   (`exists_gne_reflexive_coupled_mosco`, `[harker1991]`)**: Upgrades
   `exists_generalizedNash_of_compact_coupled` from `[FiniteDimensional ℝ (E i)]` to arbitrary
   reflexive real Banach spaces via `VI.qvi_exists_mosco_reflexive` and `gne_iff_qvi_banach`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

section BidirectionalGNEQVI

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Exact bidirectional GNE ↔ QVI equivalence on arbitrary real normed/Banach spaces (`7.12`).**
In any finite-player `GeneralizedGame` over arbitrary (possibly infinite-dimensional!) real normed
spaces `E i`, when each player's coupled feasible set `G.feasible i x` is convex and each player's
loss is convex and Fréchet differentiable in its own action at `x i`, `x` is a generalized Nash
equilibrium if and only if `x` solves the smooth quasi-variational inequality
`G.IsQVIEquilibrium x` (`IsQVISolution G.operator G.productFeasible x`).

Adapted from [harker1991]; differs from the finite-dimensional one-way implication in
`GeneralizedNashQVI.lean` by establishing the full `↔` equivalence on arbitrary real normed
spaces. -/
@[main_result, cite harker1991 "Theorem 2, GNE-QVI equivalence" (relation := adapted)]
theorem gne_iff_qvi_banach (G : GeneralizedGame ι E) {x : ∀ i, E i}
    (hconv : ∀ i, Convex ℝ (G.feasible i x))
    (hloss : ∀ i, ConvexOn ℝ (G.feasible i x) (fun z ↦ G.loss i (deviate x i z)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) (x i)) :
    G.IsGeneralizedNashEquilibrium x ↔ G.IsQVIEquilibrium x := by
  constructor
  · rintro ⟨hx, hbr⟩
    refine ⟨fun i _ ↦ hx i, fun y hy ↦ ?_⟩
    change 0 ≤ (∑ i, (G.individualGradient i x).comp (ContinuousLinearMap.proj i)) (y - x)
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.sub_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hmin : IsMinOn (fun z ↦ G.loss i (deviate x i z)) (G.feasible i x) (x i) := by
      intro z hz
      change G.loss i (deviate x i (x i)) ≤ G.loss i (deviate x i z)
      rw [deviate_self]
      exact hbr i z hz
    exact hmin.fderiv_apply_sub_nonneg (hconv i) (hx i) (hy i (mem_univ i))
      (DifferentiableAt.hasFDerivAt (hdiff i))
  · intro hqvi
    exact qvi_isGeneralizedNashEquilibrium G hqvi hloss hdiff

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] in
/-- **Exact bidirectional nonsmooth GNE ↔ Nikaido–Isoda QVI equivalence (`7.12`).**
Without ANY convexity, differentiability, or topology assumptions, a profile `x` is a generalized
Nash equilibrium of `G` if and only if `x` is a nonsmooth Nikaido–Isoda QVI equilibrium of `G`.

Adapted from [facchinei2007]; differs from the one-way implication in `GeneralizedNashQVI.lean` by
establishing the exact `↔` equivalence. -/
@[main_result, cite facchinei2007 "Section 3, Nikaido-Isoda QVI characterization"
  (relation := adapted)]
theorem gne_iff_nonsmooth_qvi_banach (G : GeneralizedGame ι E) {x : ∀ i, E i} :
    G.IsGeneralizedNashEquilibrium x ↔ G.IsNonsmoothQVIEquilibrium x := by
  constructor
  · rintro ⟨hx, hbr⟩
    refine ⟨fun i _ ↦ hx i, fun y hy ↦ ?_⟩
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact sub_nonpos.mpr (hbr i (y i) (hy i (mem_univ i)))
  · exact nonsmoothQVI_isGeneralizedNashEquilibrium G

/-- **GNE normal-cone inclusion (generalized equation) characterization (`7.12`).**
Under the Banach convex-differentiable hypotheses of `gne_iff_qvi_banach`, `x` is a GNE if and only
if `x` is self-feasible and `-G.operator x ∈ VI.normalCone (G.productFeasible x) x`.

Adapted from [facchinei2007]; differs from the finite-dimensional statement by working on arbitrary
real normed spaces using `VI.normalCone`. -/
@[main_result, cite facchinei2007 "Section 3, generalized equation form" (relation := adapted)]
theorem gne_iff_normal_cone_inclusion (G : GeneralizedGame ι E) {x : ∀ i, E i}
    (hconv : ∀ i, Convex ℝ (G.feasible i x))
    (hloss : ∀ i, ConvexOn ℝ (G.feasible i x) (fun z ↦ G.loss i (deviate x i z)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) (x i)) :
    G.IsGeneralizedNashEquilibrium x ↔
      x ∈ G.productFeasible x ∧ -G.operator x ∈ VI.normalCone (G.productFeasible x) x := by
  rw [gne_iff_qvi_banach G hconv hloss hdiff]
  change VI.IsVISolution G.operator (G.productFeasible x) x ↔ _
  exact VI.isVISolution_iff_neg_mem_normalCone

end BidirectionalGNEQVI

section NormalizedGNE

variable {ι K : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Rosen `r`-normalized GNE (`7.12`, `[rosen1965]`).**
In a `SharedConstraintGame` with shared inequality constraints `g k x ≤ 0` and positive player
weights `r : ι → ℝ` (`0 < r i`), `x` is an `r`-normalized GNE if `x` is jointly feasible and there
exists a single common multiplier vector `μ : K → ℝ` (`μ k ≥ 0`, `μ k * g k x = 0`) such that
each player `i`'s KKT stationarity holds with scaled shadow price `μ k / r i` (equivalently,
`r i * (∂_i loss_i)(z - x_i) + ∑ k, μ k * (Dg_k)(deviate x i z - x) ≥ 0` for all
`z ∈ S.base.strategies i`). -/
def SharedConstraintGame.IsNormalizedGNE (S : SharedConstraintGame ι E)
    (g : K → (∀ i, E i) → ℝ) (r : ι → ℝ) (x : ∀ i, E i) : Prop :=
  x ∈ S.feasibleProfiles ∧
    ∃ μ : K → ℝ, (∀ k, 0 ≤ μ k) ∧ (∀ k, g k x ≤ 0) ∧ (∀ k, μ k * g k x = 0) ∧
      ∀ i, ∀ z ∈ S.base.strategies i,
        0 ≤ r i * S.base.individualGradient i x (z - x i) +
          ∑ k, μ k * fderiv ℝ (g k) x (deviate x i z - x)

/-- **Exact bidirectional normalized GNE ↔ weighted VE equivalence under Slater (`7.12`).**
On arbitrary real normed/Banach spaces `E i` (no finite dimension!), for a `SharedConstraintGame`
with convex base profiles, convex differentiable shared inequalities `g k x ≤ 0` satisfying
Slater's condition, and strictly positive weights `r : ι → ℝ`, `x` is an `r`-normalized GNE if and
only if `x` is a variational equilibrium of the `r`-scaled game
`⟨S.base.scaleLoss r, S.coupling⟩`.

Adapted from [rosen1965]; differs from the Euclidean statement by operating on arbitrary real
normed spaces and proving the exact bidirectional `↔` equivalence. -/
@[main_result, cite rosen1965 "Theorem 3, normalized equilibrium equivalence" (relation := adapted)]
theorem normalized_gne_iff_weighted_ve_of_slater (S : SharedConstraintGame ι E)
    (g : K → (∀ i, E i) → ℝ) (r : ι → ℝ)
    (hcoupling : S.coupling = {y | ∀ k, g k y ≤ 0})
    (hconv_base : Convex ℝ S.base.profiles)
    (hg_conv : ∀ k, ConvexOn ℝ S.base.profiles (g k))
    (hg_diff : ∀ k x, DifferentiableAt ℝ (g k) x)
    (hslater : ∃ z ∈ S.base.profiles, ∀ k, g k z < 0)
    {x : ∀ i, E i}
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ S.base.loss i (deviate x i z)) (x i)) :
    S.IsNormalizedGNE g r x ↔
      (⟨S.base.scaleLoss r, S.coupling⟩ :
        SharedConstraintGame ι E).IsVariationalEquilibrium x := by
  let Sr : SharedConstraintGame ι E := ⟨S.base.scaleLoss r, S.coupling⟩
  have hgrad_scale : ∀ i, Sr.base.individualGradient i x =
      r i • S.base.individualGradient i x := by
    intro i
    change fderiv ℝ (fun z ↦ r i * S.base.loss i (deviate x i z)) (x i) =
      r i • fderiv ℝ (fun z ↦ S.base.loss i (deviate x i z)) (x i)
    exact ((DifferentiableAt.hasFDerivAt (hdiff i)).const_mul (r i)).fderiv
  constructor
  · rintro ⟨hx, μ, hμ_nn, hμ_feas, hμ_comp, hstat⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hsum_stat : 0 ≤ Sr.base.operator x (y - x) + ∑ k, μ k * fderiv ℝ (g k) x (y - x) := by
      have hdecomp_op : Sr.base.operator x (y - x) =
          ∑ i, r i * S.base.individualGradient i x (y i - x i) := by
        simp only [Game.operator, _root_.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, Pi.sub_apply, hgrad_scale,
          smul_apply, smul_eq_mul]
      have hdecomp_g : ∀ k, fderiv ℝ (g k) x (y - x) =
          ∑ i, fderiv ℝ (g k) x (deviate x i (y i) - x) := by
        intro k
        have hvec : y - x = ∑ i, (deviate x i (y i) - x) := by
          ext j
          simp only [Pi.sub_apply, Finset.sum_apply]
          rw [Finset.sum_eq_single j]
          · simp [deviate_same]
          · intro i _ hij; simp [deviate_of_ne _ (Ne.symm hij)]
          · simp
        rw [hvec, map_sum]
      rw [hdecomp_op]
      simp_rw [hdecomp_g, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun i _ ↦ hstat i (y i) ((S.base.mem_profiles.mp hy.1) i)
    have hglin : ∑ k, μ k * fderiv ℝ (g k) x (y - x) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      have htan := (hg_conv k).fderiv_apply_sub_le hx.1 hy.1
        (DifferentiableAt.hasFDerivAt (hg_diff k x))
      have hgy : g k y ≤ 0 := (hcoupling ▸ hy.2) k
      have h1 : fderiv ℝ (g k) x (y - x) ≤ g k y - g k x := htan
      have h2 : μ k * fderiv ℝ (g k) x (y - x) ≤ μ k * (g k y - g k x) :=
        mul_le_mul_of_nonneg_left h1 (hμ_nn k)
      have h3 : μ k * (g k y - g k x) = μ k * g k y := by
        rw [mul_sub, hμ_comp k, sub_zero]
      have h4 : μ k * g k y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hμ_nn k) hgy
      linarith
    linarith
  · intro hve
    obtain ⟨μ, hμ_nn, hμ_feas, hμ_comp, hstat⟩ :=
      Sr.rosen_common_kkt_multiplier_of_slater g hcoupling hconv_base hg_conv hg_diff hslater hve
    refine ⟨hve.1, μ, hμ_nn, hμ_feas, hμ_comp, fun i z hz ↦ ?_⟩
    have := hstat i z hz
    rw [hgrad_scale i, smul_apply, smul_eq_mul] at this
    exact this

private theorem isReflexive_pi {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedSpace.IsReflexive ℝ (E i)] :
    NormedSpace.IsReflexive ℝ (∀ i, E i) := by
  classical
  refine ⟨fun Φ ↦ ?_⟩
  have hx : ∀ i, ∃ xi : E i, ∀ ψ : StrongDual ℝ (E i),
      Φ (ψ.comp (ContinuousLinearMap.proj i)) = ψ xi := fun i ↦ by
    let P : StrongDual ℝ (E i) →ₗ[ℝ] StrongDual ℝ (∀ j, E j) :=
      { toFun := fun ψ ↦ ψ.comp (ContinuousLinearMap.proj i)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    let Φi : StrongDual ℝ (StrongDual ℝ (E i)) :=
      Φ.comp (P.mkContinuous 1 (fun ψ ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun y ↦ ?_
        exact (ψ.le_opNorm (y i)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg ψ))))
    obtain ⟨xi, hxi⟩ := (inferInstance : NormedSpace.IsReflexive ℝ (E i)).1 Φi
    exact ⟨xi, fun ψ ↦ by
      have := DFunLike.congr_fun hxi ψ
      simpa [Φi, P, NormedSpace.inclusionInDoubleDual] using this.symm⟩
  choose x hx using hx
  refine ⟨x, ?_⟩
  ext f
  have hdecomp : f = ∑ i, (f.comp (ContinuousLinearMap.single ℝ E i)).comp
      (ContinuousLinearMap.proj i) := by
    ext y
    have hy : y = ∑ i, ContinuousLinearMap.single ℝ E i (y i) := by
      ext j
      simp only [Finset.sum_apply, ContinuousLinearMap.single_apply]
      rw [Finset.sum_eq_single j] <;> simp +contextual
    conv_lhs => rw [hy]
    simp [map_sum]
  change f x = Φ f
  conv_rhs => rw [hdecomp, map_sum]
  conv_lhs => rw [hdecomp, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hx i (f.comp (ContinuousLinearMap.single ℝ E i))).symm

private theorem isReflexive_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    NormedSpace.IsReflexive ℝ H := by
  let J := InnerProductSpace.toDual ℝ H
  refine ⟨fun Φ ↦ ?_⟩
  let Φ' : StrongDual ℝ H := Φ.comp J.toLinearIsometry.toContinuousLinearMap
  let y : H := J.symm Φ'
  refine ⟨y, ?_⟩
  ext f
  let z : H := J.symm f
  have hf : f = J z := (J.apply_symm_apply f).symm
  change f y = Φ f
  rw [hf]
  have hy := DFunLike.congr_fun (J.apply_symm_apply Φ') z
  change ⟪y, z⟫_ℝ = Φ (J z) at hy
  change ⟪z, y⟫_ℝ = Φ (J z)
  rw [real_inner_comm]
  exact hy

/-- **Infinite-dimensional reflexive Banach existence of `r`-normalized GNEs (`7.12`).**
On arbitrary reflexive real Banach spaces `E i` (no finite dimension!), for a nonempty bounded
closed convex coupled feasible set `S.feasibleProfiles` given by convex differentiable shared
inequalities `g k x ≤ 0` satisfying Slater's condition, if the `r`-weighted pseudo-gradient is
monotone and hemicontinuous on `S.feasibleProfiles`, then an `r`-normalized GNE (and hence GNE)
exists.

Adapted from [rosen1965]; differs from the finite-dimensional existence theorem by using weak
compactness in reflexive real Banach spaces via `VI.exists_isVISolution_of_reflexive`. -/
@[main_result, cite rosen1965 "Theorem 1, existence of normalized equilibrium"
  (relation := adapted)]
theorem exists_normalized_gne_reflexive [∀ i, NormedSpace.IsReflexive ℝ (E i)]
    (S : SharedConstraintGame ι E)
    (g : K → (∀ i, E i) → ℝ) (r : ι → ℝ)
    (hcoupling : S.coupling = {y | ∀ k, g k y ≤ 0})
    (hconv_base : Convex ℝ S.base.profiles)
    (hcomp_cl : IsClosed S.feasibleProfiles)
    (hbdd : Bornology.IsBounded S.feasibleProfiles)
    (hne : S.feasibleProfiles.Nonempty)
    (hg_conv : ∀ k, ConvexOn ℝ S.base.profiles (g k))
    (hg_diff : ∀ k x, DifferentiableAt ℝ (g k) x)
    (hslater : ∃ z ∈ S.base.profiles, ∀ k, g k z < 0)
    (hdiff : ∀ x ∈ S.feasibleProfiles, ∀ i,
      DifferentiableAt ℝ (fun z ↦ S.base.loss i (deviate x i z)) (x i))
    (hmono : IsMonotoneOn (S.base.scaleLoss r).operator S.feasibleProfiles)
    (hhh : VI.IsHemicontinuousOn (S.base.scaleLoss r).operator S.feasibleProfiles) :
    ∃ x, S.IsNormalizedGNE g r x := by
  have : NormedSpace.IsReflexive ℝ (∀ i, E i) := isReflexive_pi
  have hconv_f : Convex ℝ S.feasibleProfiles := by
    intro a ha b hb c d hc hd hcd
    refine ⟨hconv_base ha.1 hb.1 hc hd hcd, ?_⟩
    rw [hcoupling]
    intro k
    have hak : g k a ≤ 0 := (hcoupling ▸ ha.2) k
    have hbk : g k b ≤ 0 := (hcoupling ▸ hb.2) k
    exact le_trans ((hg_conv k).2 ha.1 hb.1 hc hd hcd)
      (by simp only [smul_eq_mul]; nlinarith)
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_reflexive hconv_f hne hcomp_cl hbdd hmono hhh
  refine ⟨x, (normalized_gne_iff_weighted_ve_of_slater S g r hcoupling hconv_base
    hg_conv hg_diff hslater (hdiff x hx.1)).mpr hx⟩

/-- **Existence and uniqueness of `r`-normalized GNE on complete real Hilbert spaces (`7.12`).**
On arbitrary complete real Hilbert spaces `H i` (no finite dimension or boundedness!), if
`S.feasibleProfiles` is nonempty closed convex with convex differentiable shared inequalities
`g k x ≤ 0` satisfying Slater's condition, and the `r`-weighted pseudo-gradient is `μ`-strongly
monotone (`μ > 0`) and Lipschitz on `S.feasibleProfiles`, then `S` admits a unique `r`-normalized
GNE.

Adapted from [rosen1965]; differs from the finite-dimensional uniqueness theorem by proving
both existence and uniqueness on arbitrary complete real Hilbert spaces. -/
@[main_result, cite rosen1965 "Theorem 2, uniqueness of normalized equilibrium"
  (relation := adapted)]
theorem exists_unique_normalized_gne_strongly_monotone_hilbert
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    (S : SharedConstraintGame ι H)
    (g : K → (∀ i, H i) → ℝ) (r : ι → ℝ)
    (hcoupling : S.coupling = {y | ∀ k, g k y ≤ 0})
    (hconv_base : Convex ℝ S.base.profiles)
    (hconv_f : Convex ℝ S.feasibleProfiles)
    (hcl_f : IsClosed S.feasibleProfiles)
    (hne_f : S.feasibleProfiles.Nonempty)
    (hg_conv : ∀ k, ConvexOn ℝ S.base.profiles (g k))
    (hg_diff : ∀ k x, DifferentiableAt ℝ (g k) x)
    (hslater : ∃ z ∈ S.base.profiles, ∀ k, g k z < 0)
    (hdiff : ∀ x ∈ S.feasibleProfiles, ∀ i,
      DifferentiableAt ℝ (fun z ↦ S.base.loss i (deviate x i z)) (x i))
    {μ L : ℝ} (hμ : 0 < μ)
    (hsm : ∀ x ∈ S.feasibleProfiles, ∀ y ∈ S.feasibleProfiles,
      μ * ‖x - y‖ ^ 2 ≤ ((S.base.scaleLoss r).operator x - (S.base.scaleLoss r).operator y) (x - y))
    (hlip : ∀ x ∈ S.feasibleProfiles, ∀ y ∈ S.feasibleProfiles,
      ‖(S.base.scaleLoss r).operator x - (S.base.scaleLoss r).operator y‖ ≤ L * ‖x - y‖) :
    ∃! x, S.IsNormalizedGNE g r x := by
  have hmono_sm : IsStrictlyMonotoneOn (S.base.scaleLoss r).operator S.feasibleProfiles := by
    intro x hx y hy hxy
    have hpos : 0 < ‖x - y‖ ^ 2 := by
      have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      positivity
    have h := hsm x hx y hy
    rw [sub_apply] at h
    exact lt_of_lt_of_le (mul_pos hμ hpos) h
  have hve_exist : ∃ x, (⟨S.base.scaleLoss r, S.coupling⟩ :
      SharedConstraintGame ι H).IsVariationalEquilibrium x := by
    have hcoerc : ∃ x₀ ∈ S.feasibleProfiles, ∃ R > ‖x₀‖, ∀ x ∈ S.feasibleProfiles, ‖x‖ = R →
        0 < (S.base.scaleLoss r).operator x (x - x₀) := by
      obtain ⟨x₀, hx₀⟩ := hne_f
      let R : ℝ := max (‖x₀‖ + 1) (‖x₀‖ + ‖(S.base.scaleLoss r).operator x₀‖ / μ + 1)
      refine ⟨x₀, hx₀, R, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun x hx hnorm ↦ ?_⟩
      have h1 := hsm x hx x₀ hx₀
      rw [sub_apply] at h1
      have h2 : |(S.base.scaleLoss r).operator x₀ (x - x₀)| ≤
          ‖(S.base.scaleLoss r).operator x₀‖ * ‖x - x₀‖ :=
        ((S.base.scaleLoss r).operator x₀).le_opNorm _
      have hnorm_ge : ‖x - x₀‖ ≥ R - ‖x₀‖ := by
        have := norm_sub_norm_le x x₀
        linarith
      have hR_gap : ‖(S.base.scaleLoss r).operator x₀‖ / μ < R - ‖x₀‖ := by
        have := le_max_right (‖x₀‖ + 1) (‖x₀‖ + ‖(S.base.scaleLoss r).operator x₀‖ / μ + 1)
        linarith
      have hpos : 0 < ‖x - x₀‖ := lt_of_le_of_lt (by positivity) (hR_gap.trans_le hnorm_ge)
      have hmul : ‖(S.base.scaleLoss r).operator x₀‖ < μ * ‖x - x₀‖ := by
        rw [div_lt_iff₀ hμ] at hR_gap
        nlinarith
      nlinarith [(abs_le.mp h2).1]
    obtain ⟨x₀, hx₀, R, hR_gt, hR_coerc⟩ := hcoerc
    have hKR_conv : Convex ℝ (S.feasibleProfiles ∩ Metric.closedBall 0 R) :=
      hconv_f.inter (convex_closedBall 0 R)
    have hKR_cl : IsClosed (S.feasibleProfiles ∩ Metric.closedBall 0 R) :=
      hcl_f.inter Metric.isClosed_closedBall
    have hKR_bdd : Bornology.IsBounded (S.feasibleProfiles ∩ Metric.closedBall 0 R) :=
      Metric.isBounded_closedBall.subset inter_subset_right
    have hKR_ne : (S.feasibleProfiles ∩ Metric.closedBall 0 R).Nonempty :=
      ⟨x₀, hx₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hR_gt.le⟩
    have hmono : IsMonotoneOn (S.base.scaleLoss r).operator
        (S.feasibleProfiles ∩ Metric.closedBall 0 R) := fun x hx y hy ↦ by
      have h := hsm x hx.1 y hy.1
      rw [sub_apply] at h
      exact (mul_nonneg hμ.le (sq_nonneg _)).trans h
    have hcont : ContinuousOn (S.base.scaleLoss r).operator S.feasibleProfiles := by
      intro x hx
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have hid : Tendsto (fun y : ∀ i, H i ↦ ‖y - x‖) (𝓝[S.feasibleProfiles] x) (𝓝 0) := by
        simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[S.feasibleProfiles] x) (𝓝 x)).sub_const x).norm
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hid.const_mul (max L 1))
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hlip y hy x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have : ∀ i, NormedSpace.IsReflexive ℝ (H i) := fun _ ↦ isReflexive_hilbert
    have : NormedSpace.IsReflexive ℝ (∀ i, H i) := isReflexive_pi
    obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_reflexive hKR_conv hKR_ne hKR_cl hKR_bdd hmono
      ((hcont.mono inter_subset_left).isHemicontinuousOn hKR_conv)
    have hx_lt : ‖x‖ < R := by
      refine lt_of_le_of_ne (by simpa using hx.1.2) ?_
      intro heq
      have h1 := hR_coerc x hx.1.1 heq
      have h2 := hx.2 (show x₀ ∈ S.feasibleProfiles ∩ Metric.closedBall 0 R from
        ⟨hx₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hR_gt.le⟩)
      rw [show x₀ - x = -(x - x₀) by abel, map_neg] at h2
      linarith
    refine ⟨x, hx.1.1, fun z hz ↦ ?_⟩
    by_cases hzx : z = x
    · subst hzx; simp
    · let δ := R - ‖x‖
      have hδ : 0 < δ := sub_pos.mpr hx_lt
      let t := min (1 / 2) (δ / (2 * (‖z - x‖ + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let w := x + t • (z - x)
      have hw_f : w ∈ S.feasibleProfiles := by
        have : w = (1 - t) • x + t • z := by dsimp [w]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [this]; exact hconv_f hx.1.1 hz (by linarith) ht0.le (by ring)
      have hw_norm : ‖w‖ ≤ R := by
        calc ‖x + t • (z - x)‖
            ≤ ‖x‖ + t * ‖z - x‖ := by
              simpa [norm_smul, Real.norm_of_nonneg ht0.le] using norm_add_le x (t • (z - x))
          _ ≤ ‖x‖ + (δ / (2 * (‖z - x‖ + 1))) * (‖z - x‖ + 1) := by
              gcongr
              · exact min_le_right _ _
              · linarith
          _ = ‖x‖ + δ / 2 := by field_simp
          _ ≤ R := by dsimp [δ]; linarith
      have hv := hx.2 ⟨hw_f, by simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm⟩
      rw [show w - x = t • (z - x) by dsimp [w]; abel, map_smul, smul_eq_mul] at hv
      exact nonneg_of_mul_nonneg_right hv ht0
  obtain ⟨x, hxve⟩ := hve_exist
  refine ⟨x, (normalized_gne_iff_weighted_ve_of_slater S g r hcoupling hconv_base
    hg_conv hg_diff hslater (hdiff x hxve.1)).mpr hxve, fun y hy ↦ ?_⟩
  have hyve := (normalized_gne_iff_weighted_ve_of_slater S g r hcoupling hconv_base
    hg_conv hg_diff hslater (hdiff y hy.1)).mp hy
  exact (hxve.eq_of_strictlyMonotone hyve hmono_sm).symm

end NormalizedGNE

section InfiniteDimCoupledGNE

/-- **Infinite-dimensional reflexive Banach-space coupled-constraint GNE existence (`7.12`).**
Upgrades `exists_generalizedNash_of_compact_coupled` from `[FiniteDimensional ℝ (E i)]` to
arbitrary reflexive real Banach spaces `E i` via `VI.qvi_exists_mosco_reflexive` and
`gne_iff_qvi_banach`.

Adapted from [harker1991]; differs from the finite-dimensional existence theorem by operating on
arbitrary reflexive real Banach spaces with monotone norm-continuous pseudo-gradient and
Mosco-continuous coupled constraints. -/
@[main_result, cite harker1991 "Theorem 2, generalized Nash existence via QVI"
  (relation := adapted)]
theorem exists_gne_reflexive_coupled_mosco {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedSpace.IsReflexive ℝ (E i)]
    (G : GeneralizedGame ι E) {s : Set (∀ i, E i)}
    (hconv : Convex ℝ s) (hclosed : IsClosed s) (hbdd : Bornology.IsBounded s) (hne : s.Nonempty)
    (hmaps : ∀ x ∈ s, G.productFeasible x ⊆ s)
    (hKconv : ∀ x ∈ s, ∀ i, Convex ℝ (G.feasible i x))
    (hKcl : ∀ x ∈ s, ∀ i, IsClosed (G.feasible i x))
    (hKne : ∀ x ∈ s, ∀ i, (G.feasible i x).Nonempty)
    (hKgraph : IsClosed {p : (toWeakSpace ℝ (∀ i, E i) '' s) × WeakSpace ℝ (∀ i, E i) |
      (toWeakSpace ℝ (∀ i, E i)).symm p.2 ∈
        G.productFeasible ((toWeakSpace ℝ (∀ i, E i)).symm p.1.1)})
    (hKlhc : ∀ x ∈ s, ∀ z ∈ G.productFeasible x, ∀ ε > 0,
      ∀ᶠ u in 𝓝 (toWeakSpace ℝ (∀ i, E i) x),
        (toWeakSpace ℝ (∀ i, E i)).symm u ∈ s →
          ∃ w ∈ G.productFeasible ((toWeakSpace ℝ (∀ i, E i)).symm u), ‖w - z‖ < ε)
    (hmono : IsMonotoneOn G.operator s)
    (hFcont : ContinuousOn G.operator s)
    (hloss : ∀ x ∈ s, ∀ i, ConvexOn ℝ (G.feasible i x) (fun z ↦ G.loss i (deviate x i z)))
    (hdiff : ∀ x ∈ s, ∀ i, DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) (x i)) :
    ∃ x ∈ s, G.IsGeneralizedNashEquilibrium x := by
  have hPconv : ∀ x ∈ s, Convex ℝ (G.productFeasible x) :=
    fun x hx ↦ convex_pi fun i _ ↦ hKconv x hx i
  have hPcl : ∀ x ∈ s, IsClosed (G.productFeasible x) :=
    fun x hx ↦ isClosed_set_pi fun i _ ↦ hKcl x hx i
  have hPne : ∀ x ∈ s, (G.productFeasible x).Nonempty := by
    intro x hx
    choose y hy using hKne x hx
    exact ⟨y, fun i _ ↦ hy i⟩
  have : NormedSpace.IsReflexive ℝ (∀ i, E i) := isReflexive_pi
  obtain ⟨x, hx, hqvi⟩ := VI.qvi_exists_mosco_reflexive hconv hclosed hbdd hne hmono hFcont
    hmaps hPconv hPcl hPne hKgraph hKlhc
  exact ⟨x, hx, (gne_iff_qvi_banach G (hKconv x hx) (hloss x hx) (hdiff x hx)).mpr hqvi⟩

end InfiniteDimCoupledGNE

end OptimizationDynamics.Game
