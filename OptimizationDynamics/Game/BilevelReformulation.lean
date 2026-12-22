/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stackelberg
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
public import OptimizationDynamics.VI.KKT.Basic
public import OptimizationDynamics.VI.KKT.ConstraintQualifications
import OptimizationDynamics.VI.KKT.ClarkeEqIneq
import OptimizationDynamics.VI.KKT.Existence
import OptimizationDynamics.VI.KKT.Local
import OptimizationDynamics.VI.KKT.Saddle

/-!
# Bilevel optimization reformulations: KKT/MPEC, Clarke nonsmooth, and partial calmness

This module upgrades Section 10.10 (`Stackelberg.lean`) with general-space reformulations of
bilevel programs (leader–follower games) on arbitrary real normed spaces `Y` and arbitrary leader
spaces `X`:

1. **Convex lower-level KKT–MPEC and Lagrangian VI–MPEC equivalences (`[dempe2002]`,
   `[facchinei2004]`)**:
   - `optimistic_iff_kkt_mpec_convex`: Under Slater's condition on a convex base set `K x ⊆ Y`
     with differentiable convex objective and finitely many convex inequality constraints,
     optimistic Stackelberg equilibria coincide with global minimizers of the single-level
     KKT–MPEC problem.
   - `optimistic_iff_lagrangian_vi_mpec_convex`: Equivalent parametric primal-dual Lagrangian
     variational-inequality reformulation via `kkt_iff_lagrangianVI`.
2. **Nonconvex lower-level KKT–MPEC relaxation (`[dempe2002]`)**:
   - `optimistic_feasible_implies_exists_kkt_mpec`: Under strict Fréchet differentiability and
     common active-constraint descent (MFCQ) on a convex base set `K x ⊆ Y`, every optimistic
     bilevel feasible pair admits nonnegative KKT multipliers (no convexity needed!).
   - `mpec_value_le_bilevel_value_nonconvex`: The KKT–MPEC optimal value lower-bounds the true
     bilevel optimal value.
   - `optimistic_of_mpec_min_and_follower_br`: Sufficient condition promoting a global MPEC
     minimizer back to an optimistic Stackelberg equilibrium whenever the lower-level point is
     globally optimal.
3. **Nonconvex locally Lipschitz equality–inequality Clarke KKT–MPEC (`[clarke1990]`,
   `[dempe2002]`)**:
   - `nonconvex_bilevel_clarke_mpec_necessary`: On an arbitrary real normed space `Y`, locally
     Lipschitz nonconvex lower-level objectives/inequalities and strictly differentiable equality
     constraints with linearly independent derivatives and a common active strict Clarke descent
     direction yield the Clarke equality–inequality KKT–MPEC necessary condition.
4. **Partial calmness & exact value-function penalization (`[ye1995]`, `[dempe2002]`)**:
   - `is_local_min_exact_penalty_of_partial_calmness`: Partial calmness around an optimistic
     Stackelberg equilibrium yields local optimality for the exact penalized single-level problem
     `L(x, y) + κ * (f(x, y) - v(x))`.
   - `optimistic_of_exact_penalty_global_min`: Converse exact-penalty sufficiency when the
     value-function residual vanishes.
5. **Convexity of the lower-level value function (`[dempe2002]`)**:
   - `value_function_convex_of_jointly_convex`: Joint convexity of `followerLoss` over a
     convex-graph follower correspondence implies convexity of `followerValue` on `leaderSet`.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.Game

section ConvexKKTMPEC

variable {X Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I]

/-- The single-level KKT–MPEC feasible set associated with a base correspondence `K : X → Set Y`,
lower-level objective `f : X → Y → ℝ`, and inequality constraints `g : I → X → Y → ℝ`. -/
def kktMpecFeasibleSet (X₀ : Set X) (K : X → Set Y) (f : X → Y → ℝ) (g : I → X → Y → ℝ) :
    Set (X × Y × (I → ℝ)) :=
  {q | q.1 ∈ X₀ ∧ VI.IsInequalityKKT (K q.1) (f q.1) (fun i ↦ g i q.1) q.2.1 q.2.2}

/-- Construct the `BilevelProblem` induced by base correspondence `K`, leader loss `L`, lower-level
objective `f`, and lower-level inequality constraints `g i x y ≤ 0`. -/
def mkIneqBilevel (X₀ : Set X) (K : X → Set Y) (L f : X → Y → ℝ) (g : I → X → Y → ℝ) :
    BilevelProblem X Y where
  leaderSet := X₀
  followerSet x := {y ∈ K x | ∀ i, g i x y ≤ 0}
  leaderLoss := L
  followerLoss := f

/-- **Convex lower-level KKT–MPEC equivalence (`10.10`).** On an arbitrary real normed space `Y`
(and arbitrary leader space `X`), if for every `x ∈ X₀` the base set `K x` is convex, the
lower-level objective `f x` and inequalities `g i x` are convex and differentiable on the feasible
set, and Slater's condition holds, then `(x, y)` is an optimistic Stackelberg equilibrium if and
only if there exists a multiplier `μ : I → ℝ` such that `(x, y, μ)` globally minimizes `L(x, y)`
over the single-level KKT–MPEC feasible set.

Adapted from [dempe2002]; differs from the finite-dimensional textbook statement by allowing an
arbitrary real normed lower-level space `Y` and arbitrary leader space `X`. -/
@[main_result, cite dempe2002 "Chapter 4, KKT reformulation" (relation := adapted)]
theorem optimistic_iff_kkt_mpec_convex
    (X₀ : Set X) (K : X → Set Y) (L f : X → Y → ℝ) (g : I → X → Y → ℝ)
    (hf_conv : ∀ x ∈ X₀, ConvexOn ℝ (K x) (f x))
    (hg_conv : ∀ x ∈ X₀, ∀ i, ConvexOn ℝ (K x) (g i x))
    (hf_diff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0}, DifferentiableAt ℝ (f x) y)
    (hg_diff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0}, ∀ i, DifferentiableAt ℝ (g i x) y)
    (hslater : ∀ x ∈ X₀, ∃ y₀ ∈ K x, ∀ i, g i x y₀ < 0)
    (p : X × Y) :
    (mkIneqBilevel X₀ K L f g).IsOptimisticStackelberg p ↔
      ∃ μ : I → ℝ, (p.1, p.2, μ) ∈ kktMpecFeasibleSet X₀ K f g ∧
        IsMinOn (fun q : X × Y × (I → ℝ) ↦ L q.1 q.2.1)
          (kktMpecFeasibleSet X₀ K f g) (p.1, p.2, μ) := by
  let B := mkIneqBilevel X₀ K L f g
  have hproj : ∀ x y, (x, y) ∈ B.optimisticFeasibleSet ↔
      ∃ μ : I → ℝ, (x, y, μ) ∈ kktMpecFeasibleSet X₀ K f g := by
    intro x y
    constructor
    · rintro ⟨hx, hy, hmin⟩
      obtain ⟨μ, hμ⟩ := slater_kktMultiplierExistence (hf_conv x hx) (hg_conv x hx)
        (hf_diff x hx y hy) (hg_diff x hx y hy) hy.1 hy.2 hmin (hslater x hx)
      exact ⟨μ, hx, hμ⟩
    · rintro ⟨μ, hx, hkkt⟩
      have hfeas : y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0} := ⟨hkkt.1.1, hkkt.2.2.1⟩
      have hldiff : DifferentiableAt ℝ
          (fun z ↦ VI.inequalityLagrangian (f x) (fun i ↦ g i x) z μ) y :=
        (hf_diff x hx y hfeas).add
          (DifferentiableAt.fun_sum fun i _ ↦
            (hg_diff x hx y hfeas i).hasFDerivAt.const_smul (μ i) |>.differentiableAt)
      exact ⟨hx, hfeas, hkkt.isMinOn (hf_conv x hx) (hg_conv x hx) hldiff⟩
  constructor
  · rintro ⟨hp, hmin⟩
    obtain ⟨μ, hμ⟩ := (hproj p.1 p.2).mp hp
    refine ⟨μ, hμ, fun ⟨x', y', μ'⟩ hq ↦ ?_⟩
    exact hmin ((hproj x' y').mpr ⟨μ', hq⟩)
  · rintro ⟨μ, hμ, hmin⟩
    refine ⟨(hproj p.1 p.2).mpr ⟨μ, hμ⟩, fun ⟨x', y'⟩ hq ↦ ?_⟩
    obtain ⟨μ', hμ'⟩ := (hproj x' y').mp hq
    exact hmin hμ'

/-- **Parametric Lagrangian VI–MPEC reformulation (`10.10`).** Under the convex Slater hypotheses
of `optimistic_iff_kkt_mpec_convex`, optimistic Stackelberg equilibria coincide with global
minimizers of `L(x, y)` subject to the parametric primal-dual Lagrangian variational inequality
`IsVISolution (inequalityLagrangianOperator (f x) (fun i ↦ g i x)) (K x ×ˢ Ici 0) (y, μ)`.

Adapted from [dempe2002]; differs from the textbook statement by combining the KKT reformulation
directly with the primal-dual Lagrangian VI characterization in [facchinei2004]. -/
@[main_result, cite dempe2002 "Chapter 4, KKT reformulation" (relation := adapted)]
theorem optimistic_iff_lagrangian_vi_mpec_convex
    (X₀ : Set X) (K : X → Set Y) (L f : X → Y → ℝ) (g : I → X → Y → ℝ)
    (hf_conv : ∀ x ∈ X₀, ConvexOn ℝ (K x) (f x))
    (hg_conv : ∀ x ∈ X₀, ∀ i, ConvexOn ℝ (K x) (g i x))
    (hf_diff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0}, DifferentiableAt ℝ (f x) y)
    (hg_diff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0}, ∀ i, DifferentiableAt ℝ (g i x) y)
    (hslater : ∀ x ∈ X₀, ∃ y₀ ∈ K x, ∀ i, g i x y₀ < 0)
    (p : X × Y) :
    (mkIneqBilevel X₀ K L f g).IsOptimisticStackelberg p ↔
      ∃ μ : I → ℝ,
        (p.1 ∈ X₀ ∧ VI.IsVISolution (VI.inequalityLagrangianOperator (f p.1) (fun i ↦ g i p.1))
          (K p.1 ×ˢ Ici 0) (p.2, μ)) ∧
        IsMinOn (fun q : X × Y × (I → ℝ) ↦ L q.1 q.2.1)
          {q | q.1 ∈ X₀ ∧ VI.IsVISolution
            (VI.inequalityLagrangianOperator (f q.1) (fun i ↦ g i q.1))
            (K q.1 ×ˢ Ici 0) (q.2.1, q.2.2)} (p.1, p.2, μ) := by
  have hset : kktMpecFeasibleSet X₀ K f g =
      {q : X × Y × (I → ℝ) | q.1 ∈ X₀ ∧ VI.IsVISolution
        (VI.inequalityLagrangianOperator (f q.1) (fun i ↦ g i q.1))
        (K q.1 ×ˢ Ici 0) (q.2.1, q.2.2)} := by
    ext ⟨x, y, μ⟩
    simp only [kktMpecFeasibleSet, mem_ofPred_eq, kkt_iff_lagrangianVI]
  have hmem : ∀ x y μ, (x, y, μ) ∈ kktMpecFeasibleSet X₀ K f g ↔
      x ∈ X₀ ∧ VI.IsVISolution (VI.inequalityLagrangianOperator (f x) (fun i ↦ g i x))
        (K x ×ˢ Ici 0) (y, μ) := fun x y μ ↦ by
    simp only [kktMpecFeasibleSet, mem_ofPred_eq, kkt_iff_lagrangianVI]
  rw [optimistic_iff_kkt_mpec_convex X₀ K L f g hf_conv hg_conv hf_diff hg_diff hslater p]
  refine exists_congr fun μ ↦ ?_
  rw [hmem, hset]

end ConvexKKTMPEC

section NonconvexKKTMPEC

variable {X Y I J : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I]

/-- **Nonconvex lower-level KKT–MPEC necessary condition (`10.10`).** On an arbitrary real normed
space `Y` with convex base set `K x` and possibly **nonconvex** strictly Fréchet differentiable
lower-level objective `f x` and inequalities `g i x`, if a common active-constraint descent
direction exists in the tangent cone of `K x` (MFCQ), then every optimistic bilevel feasible pair
`(x, y)` admits a nonnegative multiplier `μ : I → ℝ` such that `(x, y, μ)` belongs to
`kktMpecFeasibleSet X₀ K f g`.

Adapted from [dempe2002]; differs from the finite-dimensional formulation by working on arbitrary
real normed spaces using strict Fréchet derivatives without lower-level convexity. -/
@[main_result, cite dempe2002 "Chapter 5, optimistic MPEC relaxation" (relation := adapted)]
theorem optimistic_feasible_implies_exists_kkt_mpec
    (X₀ : Set X) (K : X → Set Y) (L f : X → Y → ℝ) (g : I → X → Y → ℝ)
    (hKconv : ∀ x ∈ X₀, Convex ℝ (K x))
    (hf_sdiff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0},
      ∃ f' : StrongDual ℝ Y, HasStrictFDerivAt (f x) f' y)
    (hg_sdiff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0}, ∀ i,
      ∃ g' : StrongDual ℝ Y, HasStrictFDerivAt (g i x) g' y)
    (hCQ : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0},
      (∃ i, g i x y = 0) → ∃ d ∈ tangentConeAt NNReal (K x) y,
        ∀ i, g i x y = 0 → fderiv ℝ (g i x) y d < 0)
    {p : X × Y} (hp : p ∈ (mkIneqBilevel X₀ K L f g).optimisticFeasibleSet) :
    ∃ μ : I → ℝ, (p.1, p.2, μ) ∈ kktMpecFeasibleSet X₀ K f g := by
  obtain ⟨hx, hy, hmin⟩ := hp
  obtain ⟨f', hf'⟩ := hf_sdiff p.1 hx p.2 hy
  choose g' hg' using hg_sdiff p.1 hx p.2 hy
  have hCQ' : (∃ i, g i p.1 p.2 = 0) → ∃ d ∈ tangentConeAt NNReal (K p.1) p.2,
      ∀ i, g i p.1 p.2 = 0 → g' i d < 0 := by
    intro hact
    obtain ⟨d, hd, hdesc⟩ := hCQ p.1 hx p.2 hy hact
    refine ⟨d, hd, fun i hi ↦ ?_⟩
    have := hdesc i hi
    rwa [(hg' i).hasFDerivAt.fderiv] at this
  obtain ⟨μ, hμ⟩ := VI.exists_isInequalityKKT_of_isLocalMinOn_of_active_descent
    (hKconv p.1 hx) hy.1 hy.2 hf' hg' hmin.isLocalMinOn hCQ'
  exact ⟨μ, hx, hμ⟩

/-- **Global MPEC relaxation bound for nonconvex bilevel programs (`10.10`).** Under the nonconvex
MFCQ hypotheses of `optimistic_feasible_implies_exists_kkt_mpec`, the optimal value of the
single-level KKT–MPEC problem is a lower bound on the true optimistic bilevel optimal value.

Adapted from [dempe2002]; differs from the finite-dimensional formulation by stating the value
inequality directly on arbitrary real normed spaces. -/
@[main_result, cite dempe2002 "Chapter 5, optimistic MPEC relaxation" (relation := adapted)]
theorem mpec_value_le_bilevel_value_nonconvex
    (X₀ : Set X) (K : X → Set Y) (L f : X → Y → ℝ) (g : I → X → Y → ℝ)
    (hKconv : ∀ x ∈ X₀, Convex ℝ (K x))
    (hf_sdiff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0},
      ∃ f' : StrongDual ℝ Y, HasStrictFDerivAt (f x) f' y)
    (hg_sdiff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0}, ∀ i,
      ∃ g' : StrongDual ℝ Y, HasStrictFDerivAt (g i x) g' y)
    (hCQ : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0},
      (∃ i, g i x y = 0) → ∃ d ∈ tangentConeAt NNReal (K x) y,
        ∀ i, g i x y = 0 → fderiv ℝ (g i x) y d < 0)
    (hne : (mkIneqBilevel X₀ K L f g).optimisticFeasibleSet.Nonempty)
    (hbdd : BddBelow ((fun q : X × Y × (I → ℝ) ↦ L q.1 q.2.1) '' kktMpecFeasibleSet X₀ K f g)) :
    sInf ((fun q : X × Y × (I → ℝ) ↦ L q.1 q.2.1) '' kktMpecFeasibleSet X₀ K f g) ≤
      sInf ((fun p : X × Y ↦ L p.1 p.2) '' (mkIneqBilevel X₀ K L f g).optimisticFeasibleSet) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨μ, hμ⟩ := optimistic_feasible_implies_exists_kkt_mpec X₀ K L f g
    hKconv hf_sdiff hg_sdiff hCQ hp
  exact csInf_le hbdd ⟨(p.1, p.2, μ), hμ, rfl⟩

/-- **Exact recovery from a global KKT–MPEC minimizer (`10.10`).** Under the nonconvex MFCQ
relaxation hypotheses, if a global minimizer `(x*, y*, μ*)` of the single-level KKT–MPEC problem
satisfies true lower-level global optimality `y* ∈ followerBR x*`, then `(x*, y*)` is an exact
optimistic Stackelberg equilibrium.

Adapted from [dempe2002]; differs from the finite-dimensional formulation by working on arbitrary
real normed spaces. -/
@[main_result, cite dempe2002 "Chapter 5, optimistic MPEC relaxation" (relation := adapted)]
theorem optimistic_of_mpec_min_and_follower_br
    (X₀ : Set X) (K : X → Set Y) (L f : X → Y → ℝ) (g : I → X → Y → ℝ)
    (hKconv : ∀ x ∈ X₀, Convex ℝ (K x))
    (hf_sdiff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0},
      ∃ f' : StrongDual ℝ Y, HasStrictFDerivAt (f x) f' y)
    (hg_sdiff : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0}, ∀ i,
      ∃ g' : StrongDual ℝ Y, HasStrictFDerivAt (g i x) g' y)
    (hCQ : ∀ x ∈ X₀, ∀ y ∈ {z ∈ K x | ∀ i, g i x z ≤ 0},
      (∃ i, g i x y = 0) → ∃ d ∈ tangentConeAt NNReal (K x) y,
        ∀ i, g i x y = 0 → fderiv ℝ (g i x) y d < 0)
    {x : X} {y : Y} {μ : I → ℝ}
    (hmpec_min : IsMinOn (fun q : X × Y × (I → ℝ) ↦ L q.1 q.2.1)
      (kktMpecFeasibleSet X₀ K f g) (x, y, μ))
    (hx : x ∈ X₀) (hbr : y ∈ (mkIneqBilevel X₀ K L f g).followerBR x) :
    (mkIneqBilevel X₀ K L f g).IsOptimisticStackelberg (x, y) := by
  refine ⟨⟨hx, hbr⟩, fun p hp ↦ ?_⟩
  obtain ⟨μ', hμ'⟩ := optimistic_feasible_implies_exists_kkt_mpec X₀ K L f g
    hKconv hf_sdiff hg_sdiff hCQ hp
  exact hmpec_min hμ'

/-- **Nonconvex equality–inequality Clarke KKT–MPEC necessary condition (`10.10`).** On an
arbitrary real normed space `Y` (no finite-dimensionality or convexity!), consider a bilevel
problem whose lower-level feasible set is given by nonconvex equality constraints `h j x y = 0`
and nonconvex inequality constraints `g i x y ≤ 0`. If `f x` and `g i x` are locally Lipschitz,
`h j x` are strictly Fréchet differentiable with linearly independent derivatives `h' j`, and a
common active strict Clarke descent direction exists in `⋂ j, ker (h' j)`, then every optimistic
bilevel feasible pair `(x, y)` satisfies the Clarke equality–inequality KKT–MPEC system.

Adapted from [clarke1990]; differs from the single-level KKT theorem by embedding it as a
necessary reformulation for nonconvex lower-level constraints in bilevel optimization
[dempe2002]. -/
@[main_result, cite clarke1990 "Theorem 6.1.1, nonsmooth equality-inequality KKT"
  (relation := adapted)]
theorem nonconvex_bilevel_clarke_mpec_necessary [Fintype J]
    (X₀ : Set X) (L f : X → Y → ℝ) (h : J → X → Y → ℝ) (g : I → X → Y → ℝ)
    (h' : J → StrongDual ℝ Y)
    {p : X × Y}
    (hp : p ∈ ({
      leaderSet := X₀
      followerSet := fun x ↦ VI.eqIneqFeasible (fun j ↦ h j x) (fun i ↦ g i x)
      leaderLoss := L
      followerLoss := f } : BilevelProblem X Y).optimisticFeasibleSet)
    (hf : VariationalAnalysis.IsLocallyLipschitzAt (f p.1) p.2)
    (hh : ∀ j, HasStrictFDerivAt (h j p.1) (h' j) p.2)
    (hg : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (g i p.1) p.2)
    (hli : LinearIndependent ℝ h')
    (hCQ : (∃ i, g i p.1 p.2 = 0) → ∃ d : Y, (∀ j, h' j d = 0) ∧
      ∀ i, g i p.1 p.2 = 0 → VariationalAnalysis.clarkeDirDeriv (g i p.1) p.2 d < 0) :
    p.1 ∈ X₀ ∧ p.2 ∈ VI.eqIneqFeasible (fun j ↦ h j p.1) (fun i ↦ g i p.1) ∧
      ∃ ξ ∈ VariationalAnalysis.clarkeSubdiff (f p.1) p.2,
        ∃ (lam : J → ℝ) (μ : I → ℝ) (z : I → StrongDual ℝ Y),
          (∀ i, z i ∈ VariationalAnalysis.clarkeSubdiff (g i p.1) p.2) ∧
          (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i p.1 p.2 = 0) ∧
          ξ + ∑ j, lam j • h' j + ∑ i, μ i • z i = 0 := by
  obtain ⟨hx, hy, hmin⟩ := hp
  refine ⟨hx, hy, ?_⟩
  exact VI.exists_clarke_eq_ineq_kkt_of_isLocalMinOn hy hf hh hg hli hmin.isLocalMinOn hCQ

end NonconvexKKTMPEC

section PartialCalmnessAndPenalty

/-- Local partial calmness (Ye–Zhu 1995) of the value-function reformulation of `B` at `p₀` with
exact penalty modulus `κ ≥ 0`: there exist a neighborhood `U` of `p₀` and `δ > 0` such that
whenever `p = (x, y) ∈ U` satisfies `x ∈ leaderSet`, `y ∈ followerSet x`, and
`followerLoss x y - followerValue x ≤ u` with `|u| < δ`, one has
`leaderLoss p₀.1 p₀.2 ≤ leaderLoss x y + κ * |u|`. -/
def IsPartiallyCalmAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (B : BilevelProblem X Y) (p₀ : X × Y) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ U ∈ 𝓝 p₀, ∃ δ > 0, ∀ (p : X × Y) (u : ℝ),
    p ∈ U → p.1 ∈ B.leaderSet → p.2 ∈ B.followerSet p.1 →
    B.followerLoss p.1 p.2 - B.followerValue p.1 ≤ u → |u| < δ →
    B.leaderLoss p₀.1 p₀.2 ≤ B.leaderLoss p.1 p.2 + κ * |u|

/-- **Ye–Zhu exact penalization from partial calmness (`10.10`).** If `p₀` is an optimistic
Stackelberg equilibrium satisfying partial calmness with modulus `κ ≥ 0`, and `followerLoss -
followerValue` is continuous at `p₀` relative to the feasible graph `G`, then `p₀` is a local
minimizer of the exact penalized single-level objective
`leaderLoss x y + κ * (followerLoss x y - followerValue x)` over `G`.

Adapted from [ye1995]; differs from the Euclidean statement by working on arbitrary topological
spaces using graph-relative continuity of the value-function residual. -/
@[main_result, cite ye1995 "Proposition 3.3, partial calmness exact penalization"
  (relation := adapted)]
theorem is_local_min_exact_penalty_of_partial_calmness
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (B : BilevelProblem X Y) {p₀ : X × Y} {κ : ℝ}
    (hp₀ : p₀ ∈ B.optimisticFeasibleSet)
    (hcalm : IsPartiallyCalmAt B p₀ κ)
    (hcont : ContinuousWithinAt
      (fun p : X × Y ↦ B.followerLoss p.1 p.2 - B.followerValue p.1)
      {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1} p₀)
    (hbdd : ∀ x ∈ B.leaderSet, BddBelow (B.followerLoss x '' B.followerSet x)) :
    IsLocalMinOn (fun p : X × Y ↦
        B.leaderLoss p.1 p.2 + κ * (B.followerLoss p.1 p.2 - B.followerValue p.1))
      {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1} p₀ := by
  let G : Set (X × Y) := {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1}
  obtain ⟨_, U, hU, δ, hδ, hcalm_ineq⟩ := hcalm
  have hres0 : B.followerLoss p₀.1 p₀.2 - B.followerValue p₀.1 = 0 :=
    sub_eq_zero.mpr (B.followerLoss_eq_followerValue hp₀.2)
  have hev_res : ∀ᶠ p in 𝓝[G] p₀,
      |B.followerLoss p.1 p.2 - B.followerValue p.1| < δ := by
    have hmem : Metric.ball (0 : ℝ) δ ∈ 𝓝 (B.followerLoss p₀.1 p₀.2 - B.followerValue p₀.1) := by
      rw [hres0]
      exact Metric.ball_mem_nhds 0 hδ
    exact (hcont.eventually hmem).mono fun p hp ↦ by simpa [Real.dist_eq] using hp
  have hev_U : ∀ᶠ p in 𝓝[G] p₀, p ∈ U := nhdsWithin_le_nhds hU
  filter_upwards [hev_U, hev_res, self_mem_nhdsWithin] with p hpU hpres hpG
  have hres_nn : 0 ≤ B.followerLoss p.1 p.2 - B.followerValue p.1 :=
    sub_nonneg.mpr (csInf_le (hbdd p.1 hpG.1) ⟨p.2, hpG.2, rfl⟩)
  have h := hcalm_ineq p (B.followerLoss p.1 p.2 - B.followerValue p.1)
    hpU hpG.1 hpG.2 le_rfl hpres
  rw [abs_of_nonneg hres_nn] at h
  change B.leaderLoss p₀.1 p₀.2 + κ * (B.followerLoss p₀.1 p₀.2 - B.followerValue p₀.1) ≤ _
  rw [hres0, mul_zero, add_zero]
  exact h

/-- **Exact-penalty global sufficiency (`10.10`).** If `p*` lies in the graph `G`, satisfies
zero value-function residual `followerLoss p*.1 p*.2 ≤ followerValue p*.1`, and globally minimizes
the exact penalized problem `leaderLoss x y + κ * (followerLoss x y - followerValue x)` over `G`
(for any `κ ∈ ℝ`), then `p*` is an exact optimistic Stackelberg equilibrium.

Adapted from [ye1995]; differs from the finite-dimensional statement by requiring no topology or
dimension assumptions via the value-function reformulation. -/
@[main_result, cite ye1995 "Proposition 3.3, exact penalty sufficiency" (relation := adapted)]
theorem optimistic_of_exact_penalty_global_min {X Y : Type*} (B : BilevelProblem X Y)
    {p : X × Y} {κ : ℝ}
    (hp_G : p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1)
    (hp_res : B.followerLoss p.1 p.2 ≤ B.followerValue p.1)
    (hmin : IsMinOn (fun q : X × Y ↦
        B.leaderLoss q.1 q.2 + κ * (B.followerLoss q.1 q.2 - B.followerValue q.1))
      {q : X × Y | q.1 ∈ B.leaderSet ∧ q.2 ∈ B.followerSet q.1} p)
    (hbdd : ∀ x ∈ B.leaderSet, BddBelow (B.followerLoss x '' B.followerSet x)) :
    B.IsOptimisticStackelberg p := by
  have hp_br : p.2 ∈ B.followerBR p.1 :=
    ⟨hp_G.2, fun y' hy' ↦ hp_res.trans (csInf_le (hbdd p.1 hp_G.1) ⟨y', hy', rfl⟩)⟩
  have hp_eq : B.followerLoss p.1 p.2 - B.followerValue p.1 = 0 :=
    sub_eq_zero.mpr (B.followerLoss_eq_followerValue hp_br)
  refine ⟨⟨hp_G.1, hp_br⟩, fun q hq ↦ ?_⟩
  have hq_eq : B.followerLoss q.1 q.2 - B.followerValue q.1 = 0 :=
    sub_eq_zero.mpr (B.followerLoss_eq_followerValue hq.2)
  have h := hmin (show q ∈ {r : X × Y | r.1 ∈ B.leaderSet ∧ r.2 ∈ B.followerSet r.1} from
    ⟨hq.1, hq.2.1⟩)
  change B.leaderLoss p.1 p.2 + κ * (B.followerLoss p.1 p.2 - B.followerValue p.1) ≤
    B.leaderLoss q.1 q.2 + κ * (B.followerLoss q.1 q.2 - B.followerValue q.1) at h
  simp only [hp_eq, hq_eq, mul_zero, add_zero] at h
  exact h

/-- **Convexity of the lower-level value function (`10.10`).** If `X` and `Y` are real vector
spaces (no norm or finite dimension required), the graph `G = {(x, y) | x ∈ leaderSet ∧ y ∈
followerSet x}` is convex, and `followerLoss` is jointly convex on `G` and bounded below on each
nonempty fiber, then `B.followerValue` is convex on `B.leaderSet`.

Adapted from [dempe2002]; differs from the finite-dimensional statement by requiring only real
module structures without topology or dimension assumptions. -/
@[main_result, cite dempe2002 "Chapter 3, convexity of marginal function" (relation := adapted)]
theorem value_function_convex_of_jointly_convex
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (B : BilevelProblem X Y)
    (hXconv : Convex ℝ B.leaderSet)
    (hGconv : Convex ℝ {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1})
    (hFconv : ConvexOn ℝ {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1}
      (fun p ↦ B.followerLoss p.1 p.2))
    (hne : ∀ x ∈ B.leaderSet, (B.followerSet x).Nonempty)
    (hbdd : ∀ x ∈ B.leaderSet, BddBelow (B.followerLoss x '' B.followerSet x)) :
    ConvexOn ℝ B.leaderSet B.followerValue := by
  refine ⟨hXconv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • x₁ + b • x₂ ∈ B.leaderSet := hXconv hx₁ hx₂ ha hb hab
  -- For any y₁ ∈ followerSet x₁ and y₂ ∈ followerSet x₂, v(ax₁+bx₂) ≤ a f(x₁,y₁) + b f(x₂,y₂).
  have hpair : ∀ y₁ ∈ B.followerSet x₁, ∀ y₂ ∈ B.followerSet x₂,
      B.followerValue (a • x₁ + b • x₂) ≤
        a * B.followerLoss x₁ y₁ + b * B.followerLoss x₂ y₂ := by
    intro y₁ hy₁ y₂ hy₂
    have h1 : (x₁, y₁) ∈ {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1} := ⟨hx₁, hy₁⟩
    have h2 : (x₂, y₂) ∈ {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1} := ⟨hx₂, hy₂⟩
    have hmem := hGconv h1 h2 ha hb hab
    have hcs : B.followerValue (a • x₁ + b • x₂) ≤
        B.followerLoss (a • x₁ + b • x₂) (a • y₁ + b • y₂) :=
      csInf_le (hbdd _ hcomb_mem) ⟨a • y₁ + b • y₂, hmem.2, rfl⟩
    have hcv := hFconv.2 h1 h2 ha hb hab
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hcs.trans hcv
  -- Take the infimum over y₁ and y₂ using `le_of_forall_pos_le_add`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_eps₁ : ∃ y₁ ∈ B.followerSet x₁,
      B.followerLoss x₁ y₁ < B.followerValue x₁ + ε / (2 * (a + 1)) := by
    obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      ((hne x₁ hx₁).image (B.followerLoss x₁))
      (show B.followerValue x₁ < B.followerValue x₁ + ε / (2 * (a + 1)) by
        linarith [div_pos hε (show 0 < 2 * (a + 1) by linarith)])
    exact ⟨y₁, hy₁, hlt⟩
  have h_eps₂ : ∃ y₂ ∈ B.followerSet x₂,
      B.followerLoss x₂ y₂ < B.followerValue x₂ + ε / (2 * (b + 1)) := by
    obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      ((hne x₂ hx₂).image (B.followerLoss x₂))
      (show B.followerValue x₂ < B.followerValue x₂ + ε / (2 * (b + 1)) by
        linarith [div_pos hε (show 0 < 2 * (b + 1) by linarith)])
    exact ⟨y₂, hy₂, hlt⟩
  obtain ⟨y₁, hy₁, h1⟩ := h_eps₁
  obtain ⟨y₂, hy₂, h2⟩ := h_eps₂
  have hpa := hpair y₁ hy₁ y₂ hy₂
  have ha_term : a * (ε / (2 * (a + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hb_term : b * (ε / (2 * (b + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  simp only [smul_eq_mul]
  nlinarith

end PartialCalmnessAndPenalty

end OptimizationDynamics.Game
