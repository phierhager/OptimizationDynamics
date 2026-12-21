/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Rosen
import OptimizationDynamics.ForMathlib.Analysis.Convex.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.ForMathlib.Analysis.Convex.KyFan
import OptimizationDynamics.VI.Existence
import OptimizationDynamics.VI.KKT.Existence

/-!
# Generalized Nash equilibria, shared-constraint games, and variational equilibria (`10.06`–`10.08`)

We formalize:

1. **Generalized Nash Equilibrium Problems (`10.06`, `GeneralizedGame`)**: each player `i`'s
   feasible strategy set `feasible i x ⊆ E i` depends on the entire strategy profile `x`, and
   `IsGeneralizedNashEquilibrium` requires fixed-point feasibility `x i ∈ feasible i x` together
   with best-response optimality over `feasible i x`.
2. **Shared-Constraint Games (`10.07`, `SharedConstraintGame`)**: a base `Game ι E` subject to a
   joint coupling constraint `coupling : Set (∀ i, E i)`. Player `i`'s coupled feasible set is
   `{y ∈ strategies i | deviate x i y ∈ coupling}`.
3. **Variational Equilibria & Rosen Common KKT Multipliers (`10.08`)**:
   - Smooth VI variational equilibria (`IsVariationalEquilibrium`: `IsVISolution` on
     `feasibleProfiles`) and nonsmooth Nikaido–Isoda variational equilibria
     (`IsNonsmoothVariationalEquilibrium`).
   - Implication `VE → GNE` (smooth and nonsmooth), plus an explicit counterexample showing GNE is
     strictly wider than VE (`exists_gne_not_variationalEquilibrium`).
   - Existence of variational equilibria (and hence GNEs) via Ky Fan (`TVS`, convex own losses)
     and continuous VI existence (`VI.exists_isVISolution_of_continuousOn`).
   - Under Slater's condition for shared convex inequality constraints `g k x ≤ 0`, every
     variational equilibrium admits a **single common KKT multiplier vector `μ`** shared across all
     players (`rosen_common_kkt_multiplier_of_slater`), and uniqueness under Rosen's weighted
     diagonal strict concavity (`rosen_unique_variationalEquilibrium`).
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

section GeneralizedGame

/-- A *generalized game* (`10.06`): each player `i` has an opponent-dependent feasible strategy set
`feasible i x ⊆ E i` and minimizes `loss i` over `feasible i x`. -/
structure GeneralizedGame (ι : Type*) (E : ι → Type*) where
  /-- Player `i`'s feasible strategies given the full profile `x`. -/
  feasible : (i : ι) → (∀ j, E j) → Set (E i)
  /-- Player `i`'s loss function. -/
  loss : ι → (∀ j, E j) → ℝ

variable {ι : Type*} {E : ι → Type*}

/-- Embed an ordinary normal-form `Game` as a `GeneralizedGame` with constant feasible sets. -/
def toGeneralizedGame (G : Game ι E) : GeneralizedGame ι E where
  feasible i _ := G.strategies i
  loss := G.loss

/-- `x` is a *generalized Nash equilibrium* (`10.06`): `x` is mutually feasible
(`∀ i, x i ∈ G.feasible i x`) and no player can lower its loss via a feasible unilateral deviation.
-/
def GeneralizedGame.IsGeneralizedNashEquilibrium (G : GeneralizedGame ι E) [DecidableEq ι]
    (x : ∀ i, E i) : Prop :=
  (∀ i, x i ∈ G.feasible i x) ∧
    ∀ i, ∀ y ∈ G.feasible i x, G.loss i x ≤ G.loss i (deviate x i y)

theorem isGeneralizedNashEquilibrium_toGeneralizedGame_iff (G : Game ι E) [DecidableEq ι]
    {x : ∀ i, E i} :
    G.toGeneralizedGame.IsGeneralizedNashEquilibrium x ↔ G.IsNashEquilibrium x := by
  simp [GeneralizedGame.IsGeneralizedNashEquilibrium, Game.IsNashEquilibrium,
    toGeneralizedGame, Game.mem_profiles]

end GeneralizedGame

section SharedConstraint

/-- A *shared-constraint game* (`10.07`, Rosen 1965): a normal-form game `base` together with a
joint coupling constraint set `coupling ⊆ ∀ i, E i` restricting all players simultaneously. -/
structure SharedConstraintGame (ι : Type*) (E : ι → Type*) where
  /-- Underlying normal-form game (individual box constraints and losses). -/
  base : Game ι E
  /-- Coupled feasibility constraint shared across all players. -/
  coupling : Set (∀ i, E i)

namespace SharedConstraintGame

variable {ι : Type*} {E : ι → Type*} (S : SharedConstraintGame ι E)

/-- The jointly feasible strategy profiles `S.base.profiles ∩ S.coupling`. -/
def feasibleProfiles : Set (∀ i, E i) :=
  S.base.profiles ∩ S.coupling

/-- View a `SharedConstraintGame` as a `GeneralizedGame` where player `i` may deviate to `y` iff
`y ∈ S.base.strategies i` and the resulting profile `deviate x i y` satisfies `S.coupling`. -/
def toGeneralizedGame [DecidableEq ι] : GeneralizedGame ι E where
  feasible i x := {y ∈ S.base.strategies i | deviate x i y ∈ S.coupling}
  loss := S.base.loss

/-- `x` is a generalized Nash equilibrium of the shared-constraint game (`10.06`, `10.07`). -/
def IsGNE [DecidableEq ι] (x : ∀ i, E i) : Prop :=
  S.toGeneralizedGame.IsGeneralizedNashEquilibrium x

theorem isGNE_iff [DecidableEq ι] [Nonempty ι] {x : ∀ i, E i} :
    S.IsGNE x ↔ x ∈ S.feasibleProfiles ∧
      ∀ i, ∀ y ∈ S.base.strategies i, deviate x i y ∈ S.coupling →
        S.base.loss i x ≤ S.base.loss i (deviate x i y) := by
  constructor
  · rintro ⟨hx, hopt⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hxc : x ∈ S.coupling := by simpa only [deviate_self] using (hx i₀).2
    exact ⟨⟨S.base.mem_profiles.mpr fun i ↦ (hx i).1, hxc⟩,
      fun i y hy hyc ↦ hopt i y ⟨hy, hyc⟩⟩
  · rintro ⟨⟨hxp, hxc⟩, hopt⟩
    refine ⟨fun i ↦ ⟨(S.base.mem_profiles.mp hxp) i, ?_⟩,
      fun i y ⟨hy, hyc⟩ ↦ hopt i y hy hyc⟩
    simpa only [deviate_self] using hxc

/-- A *nonsmooth variational equilibrium* (Nikaido–Isoda / Ky Fan variational equilibrium, `10.08`)
of a shared-constraint game: `x ∈ S.feasibleProfiles` satisfies
`∑ i, (loss i x - loss i (deviate x i (y i))) ≤ 0` for every jointly feasible `y`. -/
def IsNonsmoothVariationalEquilibrium [Fintype ι] [DecidableEq ι] (x : ∀ i, E i) : Prop :=
  x ∈ S.feasibleProfiles ∧
    ∀ y ∈ S.feasibleProfiles, ∑ i, (S.base.loss i x - S.base.loss i (deviate x i (y i))) ≤ 0

/-- Every nonsmooth variational equilibrium is a generalized Nash equilibrium (`10.06`–`10.08`).
-/
@[main_result, folklore]
theorem isNonsmoothVariationalEquilibrium_isGNE [Fintype ι] [DecidableEq ι] {x : ∀ i, E i}
    (h : S.IsNonsmoothVariationalEquilibrium x) : S.IsGNE x := by
  refine ⟨fun i ↦ ⟨(S.base.mem_profiles.mp h.1.1) i, ?_⟩, fun i y ⟨hy, hyc⟩ ↦ ?_⟩
  · simpa only [deviate_self] using h.1.2
  · have hdev_mem : deviate x i y ∈ S.feasibleProfiles :=
      ⟨S.base.deviate_mem_profiles h.1.1 hy, hyc⟩
    have hni := h.2 (deviate x i y) hdev_mem
    have hsum : ∑ j, (S.base.loss j x - S.base.loss j (deviate x j (deviate x i y j))) =
        S.base.loss i x - S.base.loss i (deviate x i y) := by
      rw [Finset.sum_eq_single i]
      · simp [deviate_same]
      · intro j _ hji
        simp [deviate_of_ne _ hji]
      · simp
    rw [hsum, sub_nonpos] at hni
    exact hni

section TVSExistence

variable [Fintype ι] [DecidableEq ι]
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)]

omit [Fintype ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)] in
private theorem continuousOn_deviate_shared (i : ι) (y : ∀ j, E j) :
    ContinuousOn (fun x : ∀ j, E j ↦ deviate x i (y i)) S.feasibleProfiles := by
  refine Continuous.continuousOn (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    have heq : (fun x : ∀ k, E k ↦ deviate x j (y j) j) = fun _ ↦ y j := by
      funext x; exact deviate_same x j (y j)
    rw [heq]; exact continuous_const
  · have heq : (fun x : ∀ k, E k ↦ deviate x i (y i) j) = fun x ↦ x j := by
      funext x; exact deviate_of_ne x h (y i)
    rw [heq]; exact continuous_apply j

/-- **Variational equilibria and GNEs in TVS shared-constraint games (`10.06`–`10.08`).**
Whenever `S.feasibleProfiles` is nonempty, compact, and convex in arbitrary real topological vector
spaces, each loss is continuous on `S.base.profiles`, and each player's loss is convex in its own
strategy on `S.base.strategies i`, there exists a nonsmooth variational equilibrium — and hence a
generalized Nash equilibrium. -/
@[main_result, folklore]
theorem exists_isNonsmoothVariationalEquilibrium
    (hconv : Convex ℝ S.feasibleProfiles)
    (hcomp : IsCompact S.feasibleProfiles)
    (hne : S.feasibleProfiles.Nonempty)
    (hcont : ∀ i, ContinuousOn (S.base.loss i) S.base.profiles)
    (hown : ∀ x ∈ S.feasibleProfiles, ∀ i,
      ConvexOn ℝ (S.base.strategies i) (fun z ↦ S.base.loss i (deviate x i z))) :
    ∃ x, S.IsNonsmoothVariationalEquilibrium x ∧ S.IsGNE x := by
  let Ψ : (∀ j, E j) → (∀ j, E j) → ℝ :=
    fun x y ↦ ∑ i, (S.base.loss i x - S.base.loss i (deviate x i (y i)))
  have hlsc : ∀ y ∈ S.feasibleProfiles,
      LowerSemicontinuousOn (fun x ↦ Ψ x y) S.feasibleProfiles := by
    intro y hy
    refine ContinuousOn.lowerSemicontinuousOn (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
    have hsub1 : ContinuousOn (S.base.loss i) S.feasibleProfiles :=
      (hcont i).mono (fun _ h ↦ h.1)
    have hsub2 : ContinuousOn (fun x ↦ S.base.loss i (deviate x i (y i))) S.feasibleProfiles :=
      (hcont i).comp (S.continuousOn_deviate_shared i y) fun x hx ↦
        S.base.deviate_mem_profiles hx.1 ((S.base.mem_profiles.mp hy.1) i)
    exact hsub1.sub hsub2
  have hconcave : ∀ x ∈ S.feasibleProfiles, ConcaveOn ℝ S.feasibleProfiles (Ψ x) := by
    intro x hx
    refine ⟨hconv, fun y hy z hz a b ha hb hab ↦ ?_⟩
    have hy' := S.base.mem_profiles.mp hy.1
    have hz' := S.base.mem_profiles.mp hz.1
    dsimp only [Ψ]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcv := (hown x hx i).2 (hy' i) (hz' i) ha hb hab
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hcv ⊢
    have hconst : a * S.base.loss i x + b * S.base.loss i x = S.base.loss i x := by
      nlinarith [congrArg (· * S.base.loss i x) hab]
    linarith
  have hdiag : ∀ x ∈ S.feasibleProfiles, Ψ x x ≤ 0 := fun x _ ↦ by simp [Ψ]
  obtain ⟨x, hx, hrow⟩ :=
    Minimax.kyFan_inequality_of_concaveOn hne hcomp hconv hlsc hconcave hdiag
  exact ⟨x, ⟨hx, hrow⟩, S.isNonsmoothVariationalEquilibrium_isGNE ⟨hx, hrow⟩⟩

end TVSExistence

section SmoothVariational

variable [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- A *variational equilibrium* (`10.08`, Rosen 1965): a solution `x` to the Stampacchia
variational inequality of `S.base.operator` over the coupled feasible set `S.feasibleProfiles`. -/
def IsVariationalEquilibrium (x : ∀ i, E i) : Prop :=
  IsVISolution S.base.operator S.feasibleProfiles x

/-- **Every variational equilibrium is a generalized Nash equilibrium (`10.06`–`10.08`).**
When each player's loss is convex and differentiable in its own strategy, every solution to the
joint VI over `S.feasibleProfiles` solves each player's coupled best-response problem. -/
@[main_result, folklore]
theorem isVariationalEquilibrium_isGNE {x : ∀ i, E i}
    (hve : S.IsVariationalEquilibrium x)
    (hloss : ∀ i, ConvexOn ℝ (S.base.strategies i) (fun z ↦ S.base.loss i (deviate x i z)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ S.base.loss i (deviate x i z)) (x i)) :
    S.IsGNE x := by
  refine ⟨fun i ↦ ⟨(S.base.mem_profiles.mp hve.1.1) i, ?_⟩, fun i y ⟨hy, hyc⟩ ↦ ?_⟩
  · simpa only [deviate_self] using hve.1.2
  · have hdev_mem : deviate x i y ∈ S.feasibleProfiles :=
      ⟨S.base.deviate_mem_profiles hve.1.1 hy, hyc⟩
    have hvi := hve.2 hdev_mem
    rw [S.base.operator_apply_deviate_sub] at hvi
    have hxi : x i ∈ S.base.strategies i := (S.base.mem_profiles.mp hve.1.1) i
    have htan := (hloss i).fderiv_apply_sub_le hxi hy (hdiff i).hasFDerivAt
    simp only [deviate_self] at htan
    exact sub_nonneg.mp (hvi.trans htan)

/-- **Existence of smooth variational equilibria (`10.07`, `10.08`).**
If `S.feasibleProfiles` is nonempty, compact, and convex and `S.base.operator` is continuous on it,
a variational equilibrium exists. -/
@[main_result, folklore]
theorem exists_isVariationalEquilibrium_of_continuousOn
    (hconv : Convex ℝ S.feasibleProfiles)
    (hcomp : IsCompact S.feasibleProfiles)
    (hne : S.feasibleProfiles.Nonempty)
    (hop : ContinuousOn S.base.operator S.feasibleProfiles) :
    ∃ x, S.IsVariationalEquilibrium x :=
  VI.exists_isVISolution_of_continuousOn hconv hcomp hne hop

/-- **Rosen's uniqueness of weighted variational equilibria (`10.08`, [rosen1965]).**
If the underlying game satisfies Rosen's weighted diagonal strict concavity for weights `r`,
then the scaled shared-constraint game admits at most one variational equilibrium. This differs from
[rosen1965] by allowing arbitrary convex coupling sets and operating in arbitrary normed spaces.
-/
@[main_result, cite rosen1965 "Theorem 2, uniqueness" (relation := adapted)]
theorem rosen_unique_variationalEquilibrium {r : ι → ℝ} (hR : S.base.IsDiagonallyStrictlyConcave r)
    (hdiff : ∀ x ∈ S.base.profiles, ∀ i,
      DifferentiableAt ℝ (fun z ↦ S.base.loss i (deviate x i z)) (x i))
    {x y : ∀ i, E i}
    (hx : (⟨S.base.scaleLoss r, S.coupling⟩ :
      SharedConstraintGame ι E).IsVariationalEquilibrium x)
    (hy : (⟨S.base.scaleLoss r, S.coupling⟩ :
      SharedConstraintGame ι E).IsVariationalEquilibrium y) :
    x = y := by
  have hmono := (S.base.rosenDSC_iff_strictMonotonicity r hdiff).mp hR
  have hmono' : IsStrictlyMonotoneOn (S.base.scaleLoss r).operator S.feasibleProfiles :=
    fun u hu v hv huv ↦ hmono hu.1 hv.1 huv
  exact hx.eq_of_strictlyMonotone hy hmono'

/-- **Rosen's common KKT shadow-price theorem (`10.07`, `10.08`, [rosen1965]).**
In a shared-constraint game with convex differentiable coupling constraints `g k x ≤ 0` satisfying
Slater's condition on `S.base.profiles`, every variational equilibrium `x` admits a **single common
nonnegative multiplier vector `μ : K → ℝ`** (`μ k ≥ 0`, `μ k * g k x = 0`) satisfying the joint
variational KKT stationarity condition across all players simultaneously. This differs from
[rosen1965] by phrasing primal stationarity as an active variational inequality over
`S.base.profiles` via Slater separation. -/
@[main_result, cite rosen1965 "Theorem 3, common multiplier for normalized equilibria"
  (relation := adapted)]
theorem rosen_common_kkt_multiplier_of_slater {K : Type*} [Fintype K]
    (g : K → (∀ i, E i) → ℝ)
    (hcoupling : S.coupling = {y | ∀ k, g k y ≤ 0})
    (hconv_base : Convex ℝ S.base.profiles)
    (hg_conv : ∀ k, ConvexOn ℝ S.base.profiles (g k))
    (hg_diff : ∀ k x, DifferentiableAt ℝ (g k) x)
    (hslater : ∃ z ∈ S.base.profiles, ∀ k, g k z < 0)
    {x : ∀ i, E i} (hve : S.IsVariationalEquilibrium x) :
    ∃ μ : K → ℝ, (∀ k, 0 ≤ μ k) ∧ (∀ k, g k x ≤ 0) ∧ (∀ k, μ k * g k x = 0) ∧
      ∀ i, ∀ z ∈ S.base.strategies i,
        0 ≤ S.base.individualGradient i x (z - x i) +
          ∑ k, μ k * fderiv ℝ (g k) x (deviate x i z - x) := by
  let fLin : (∀ i, E i) → ℝ := fun y ↦ S.base.operator x (y - x)
  have hf_conv : ConvexOn ℝ S.base.profiles fLin := by
    refine ⟨hconv_base, fun a _ b _ c d _ _ hcd ↦ ?_⟩
    dsimp only [fLin]
    have hx1 : (c + d) • x = x := by rw [hcd, one_smul]
    have hsub : (c • a + d • b) - x = c • (a - x) + d • (b - x) := by
      calc (c • a + d • b) - x
        _ = (c • a + d • b) - (c + d) • x := by rw [hx1]
        _ = (c • a - c • x) + (d • b - d • x) := by rw [add_smul]; abel
        _ = c • (a - x) + d • (b - x) := by rw [smul_sub, smul_sub]
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hf_diff : DifferentiableAt ℝ fLin x := by
    have h1 : fLin = fun y ↦ S.base.operator x y - S.base.operator x x := by
      funext y; simp [fLin, map_sub]
    rw [h1]
    exact (S.base.operator x).differentiableAt.sub (differentiableAt_const _)
  have hf_deriv : fderiv ℝ fLin x = S.base.operator x := by
    have h1 : fLin = fun y ↦ S.base.operator x y - S.base.operator x x := by
      funext y; simp [fLin, map_sub]
    rw [h1]
    have h2 : HasFDerivAt (fun y ↦ S.base.operator x y - S.base.operator x x)
        ((S.base.operator x) - 0) x :=
      (S.base.operator x).hasFDerivAt.sub (hasFDerivAt_const _ _)
    simpa only [sub_zero] using h2.fderiv
  have hfeas_eq : {y ∈ S.base.profiles | ∀ k, g k y ≤ 0} = S.feasibleProfiles := by
    ext y
    simp [feasibleProfiles, hcoupling]
  have hx_feas : ∀ k, g k x ≤ 0 := by
    have := hve.1.2
    rw [hcoupling] at this
    exact this
  have hmin : IsMinOn fLin {y ∈ S.base.profiles | ∀ k, g k y ≤ 0} x := by
    intro y hy
    rw [hfeas_eq] at hy
    have hvi := hve.2 hy
    simpa [fLin] using hvi
  obtain ⟨μ, hkkt⟩ := OptimizationDynamics.slater_kktMultiplierExistence
    hf_conv hg_conv hf_diff (fun k ↦ hg_diff k x) hve.1.1 hx_feas hmin hslater
  refine ⟨μ, hkkt.2.1, hkkt.2.2.1, hkkt.2.2.2, fun i z hz ↦ ?_⟩
  have hpr := hkkt.1.2 (S.base.deviate_mem_profiles hve.1.1 hz)
  have hlag_deriv : fderiv ℝ (fun y ↦ VI.inequalityLagrangian fLin g y μ) x =
      S.base.operator x + ∑ k, μ k • fderiv ℝ (g k) x := by
    have hfn : (fun y ↦ VI.inequalityLagrangian fLin g y μ) =
        fun y ↦ fLin y + ∑ k, μ k * g k y := rfl
    rw [hfn]
    have hg_sum : HasFDerivAt (fun y ↦ ∑ k, μ k * g k y) (∑ k, μ k • fderiv ℝ (g k) x) x :=
      HasFDerivAt.fun_sum fun k _ ↦ (hg_diff k x).hasFDerivAt.const_smul (μ k)
    exact (hf_diff.hasFDerivAt.add hg_sum).fderiv |>.trans (by rw [hf_deriv])
  rw [hlag_deriv] at hpr
  simp only [add_apply, _root_.sum_apply, smul_apply, smul_eq_mul,
    S.base.operator_apply_deviate_sub] at hpr
  exact hpr

end SmoothVariational

section SeparationExample

/-- **Separation between GNE and Variational Equilibrium (`10.06` vs `10.08`).**
In the symmetric 2-player shared-constraint game on `[0, 1] × [0, 1]` with `x false + x true ≤ 1`
and quadratic losses `(x i - 1) ^ 2`, the profile `(1, 0)` is a generalized Nash equilibrium, yet
it is NOT a variational equilibrium (neither smooth nor nonsmooth); the unique variational
equilibrium is `(1/2, 1/2)`. -/
theorem exists_gne_not_variationalEquilibrium :
    let G : Game Bool (fun _ ↦ ℝ) := {
      strategies _ := Set.Icc 0 1
      loss i x := (x i - 1) * (x i - 1) }
    let S : SharedConstraintGame Bool (fun _ ↦ ℝ) := {
      base := G
      coupling := {x | x false + x true ≤ 1} }
    let xGNE : Bool → ℝ := fun b ↦ if b then 0 else 1
    S.IsGNE xGNE ∧ ¬ S.IsVariationalEquilibrium xGNE ∧
      ¬ S.IsNonsmoothVariationalEquilibrium xGNE := by
  intro G S xGNE
  let yMid : Bool → ℝ := fun _ ↦ 1 / 2
  have hyMid_mem : yMid ∈ S.feasibleProfiles := by
    refine ⟨G.mem_profiles.mpr fun b ↦ by norm_num [G, yMid], ?_⟩
    norm_num [S, yMid]
  refine ⟨?_, ?_, ?_⟩
  · rw [S.isGNE_iff]
    refine ⟨⟨?_, ?_⟩, fun i y hy hyc ↦ ?_⟩
    · rw [G.mem_profiles]
      intro b; cases b <;> norm_num [G, xGNE]
    · norm_num [S, xGNE]
    · cases i
      · dsimp only [S, G]
        rw [deviate_same]
        have hx0 : xGNE false = 1 := rfl
        rw [hx0]
        nlinarith
      · have hle : y ≤ 0 := by
          have h1 : deviate xGNE true y false + deviate xGNE true y true ≤ 1 := hyc
          have h2 : deviate xGNE true y false = 1 := by simp [deviate_of_ne, xGNE]
          have h3 : deviate xGNE true y true = y := deviate_same _ _ _
          linarith
        have h0 : 0 ≤ y := hy.1
        have hy0 : y = 0 := le_antisymm hle h0
        dsimp only [S, G]
        rw [deviate_same, hy0]
        norm_num [xGNE]
  · intro hve
    have hvi := hve.2 hyMid_mem
    rw [G.operator_apply] at hvi
    have hgrad : ∀ i, G.individualGradient i xGNE =
        (2 * (xGNE i - 1)) • (ContinuousLinearMap.id ℝ ℝ) := by
      intro i
      dsimp only [Game.individualGradient]
      have hfn : (fun z : ℝ ↦ G.loss i (deviate xGNE i z)) = fun z ↦ (z - 1) * (z - 1) := by
        funext z
        dsimp only [G]
        rw [deviate_same]
      rw [hfn]
      have hd : HasDerivAt (fun z : ℝ ↦ z - 1) 1 (xGNE i) := by
        convert (hasDerivAt_id (xGNE i)).sub (hasDerivAt_const (xGNE i) (1 : ℝ)) using 1
        · ext; simp
        · norm_num
      have hm := (hd.mul hd).hasFDerivAt
      have heq : ContinuousLinearMap.toSpanSingleton ℝ
          (1 * (xGNE i - 1) + (xGNE i - 1) * 1) =
          (2 * (xGNE i - 1)) • ContinuousLinearMap.id ℝ ℝ := by
        ext; simp; ring
      exact hm.fderiv.trans heq
    simp only [hgrad, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Fintype.sum_bool, Pi.sub_apply] at hvi
    norm_num [xGNE, yMid] at hvi
  · intro hnve
    have hni := hnve.2 yMid hyMid_mem
    simp only [Fintype.sum_bool] at hni
    dsimp only [S, G] at hni
    rw [deviate_same, deviate_same] at hni
    norm_num [xGNE, yMid] at hni

end SeparationExample

end SharedConstraintGame

end SharedConstraint

end OptimizationDynamics.Game
