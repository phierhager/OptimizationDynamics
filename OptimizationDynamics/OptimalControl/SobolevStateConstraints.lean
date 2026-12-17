/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Sobolev
import OptimizationDynamics.VI.KKT.Existence
import OptimizationDynamics.VI.NormalConeCharacterization
import OptimizationDynamics.Meta.Provenance

/-!
# Physical Sobolev state moments and complementary multipliers

The original whole-space equation is `Ay = y - (2π)⁻² Δy = f + Bu`.
The constraints are `Re (y (φ i)) ≤ b i` on its actual tempered H² state,
with original Schwartz test functions. The native Bessel inverse computes
bounded observation functionals from the original loads; uniqueness proves
that every feasible physical state has those same moments.

Positive control regularization constructs a unique original feasible-pair
minimum whenever an original feasible control exists, allowing infinitely
many state moments. A finite observation family with a strictly feasible
original control also has actual nonnegative complementary multipliers.
The existing quadratic-control and Slater theorems supply the optimization
and multiplier constructions. Tracking uses the canonical Bessel H² norm.
Pointwise state constraints, boundary conditions and measure multipliers are
outside these statements.
-/

@[expose] public section

noncomputable section
open MeasureTheory TemperedDistribution Set
open OptimizationDynamics.PDE.Elliptic.Bessel
open scoped SchwartzMap Laplacian Real ENNReal
namespace OptimizationDynamics.OptimalControl.Sobolev
variable {E U I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The original real average of the physical Sobolev state, computed from its L² load. -/
def stateObservation (φ : 𝓢(E, ℂ)) : Lp ℂ 2 (volume : Measure E) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp
    (besselPotential E ℂ (-2))).comp
      (Lp.toTemperedDistributionCLM ℂ volume 2)).restrictScalars ℝ)

/-- The original observation is the real part of the constructed physical state tested at φ. -/
@[simp, folklore]
theorem stateObservation_apply (φ : 𝓢(E, ℂ)) (g : Lp ℂ 2 (volume : Measure E)) :
    stateObservation φ g = (solution g φ).re := rfl

/-- Every original feasible distribution has the computed state observation; no Sobolev witness is
needed. -/
@[folklore]
theorem observation_of_equation (φ : 𝓢(E, ℂ))
    (g : Lp ℂ 2 (volume : Measure E)) {y : 𝓢'(E, ℂ)}
    (he : ellipticOperator y = (g : 𝓢'(E, ℂ))) :
    (y φ).re = stateObservation φ g := by
  rw [solution_unique g he]
  rfl

/-- Tests in the range of the original elliptic operator can be evaluated directly on the load. -/
@[folklore]
theorem observation_elliptic_test (ψ : 𝓢(E, ℂ))
    (g : Lp ℂ 2 (volume : Measure E)) :
    stateObservation (ψ - (((2 * π) ^ 2)⁻¹ : ℝ) • Δ ψ) g =
      ((g : 𝓢'(E, ℂ)) ψ).re := by
  rw [stateObservation_apply, ← solution_spec g]
  congr 1
  simp only [ellipticOperator, sub_apply,
    smul_apply, laplacian_apply_apply, map_sub]
  exact congrArg (fun w : ℂ ↦ solution g ψ - w)
    ((show 𝓢(E, ℂ) →L[ℂ] ℂ from solution g).map_smul_of_tower
      (((2 * π) ^ 2)⁻¹ : ℝ) (Δ ψ))

/-- Actual state inequalities, imposed on the unique physical distributional solution. -/
def stateAdmissible (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) : Set U :=
  {u | ∀ i, (state B f u (φ i)).re ≤ b i}

/-- The original physical inequalities are exactly affine inequalities in the original controls. -/
@[folklore]
theorem mem_stateAdmissible_iff (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) (u : U) :
    u ∈ stateAdmissible B f φ b ↔
      ∀ i, stateObservation (φ i) f + (stateObservation (φ i)).comp B u ≤ b i := by
  simp only [stateAdmissible, mem_ofPred_eq, state, ← stateObservation_apply,
    map_add, ContinuousLinearMap.comp_apply]

/-- Every family of original linear state observations defines a convex feasible control set. -/
@[folklore]
theorem convex_stateAdmissible (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) :
    Convex ℝ (stateAdmissible B f φ b) := by
  intro u hu v hv a c ha hc hac
  rw [mem_stateAdmissible_iff] at hu hv ⊢
  simp only [ContinuousLinearMap.comp_apply] at hu hv
  intro i
  simp only [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
  have h₁ := mul_le_mul_of_nonneg_left (hu i) ha
  have h₂ := mul_le_mul_of_nonneg_left (hv i) hc
  have he (r : ℝ) : a * r + c * r = r := by rw [← add_mul, hac, one_mul]
  nlinarith only [h₁, h₂, he (stateObservation (φ i) f), he (b i)]

/-- Every family of original Schwartz state inequalities defines a closed feasible control set. -/
@[folklore]
theorem isClosed_stateAdmissible (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) :
    IsClosed (stateAdmissible B f φ b) := by
  have he : stateAdmissible B f φ b =
      ⋂ i, {u | stateObservation (φ i) f + (stateObservation (φ i)).comp B u ≤ b i} := by
    ext u
    simp only [mem_iInter, mem_ofPred_eq, mem_stateAdmissible_iff]
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

/-- Original global optimality includes every H² state solving its own equation and satisfying
all of the original physical state constraints. -/
def IsStateConstrainedOptimal (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (K : Set U)
    (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) (u : U) : Prop :=
  u ∈ K ∧ u ∈ stateAdmissible B f φ b ∧
    ∀ v ∈ K, ∀ (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y),
      ellipticOperator y = ((f + B v : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) →
      (∀ i, (y (φ i)).re ≤ b i) →
        reducedObjective B f z α u ≤ objective z α v y hy

/-- The original feasible-pair minimum equals minimization over the derived state-feasible
controls. -/
@[folklore]
theorem isStateConstrainedOptimal_iff (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (K : Set U)
    (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) (u : U) :
    IsStateConstrainedOptimal B f z α K φ b u ↔
      IsOptimalControl B f z α (K ∩ stateAdmissible B f φ b) u := by
  constructor
  · rintro ⟨hu, hs, hm⟩
    refine ⟨⟨hu, hs⟩, fun v hv y hy he ↦ hm v hv.1 y hy he ?_⟩
    rw [solution_unique (f + B v) he]
    exact hv.2
  · rintro ⟨hu, hm⟩
    refine ⟨hu.1, hu.2, fun v hv y hy he hs ↦ hm v ⟨hv, ?_⟩ y hy he⟩
    change ∀ i, (state B f v (φ i)).re ≤ b i
    rw [solution_unique (f + B v) he] at hs
    exact hs

variable [CompleteSpace U]
/-- Positive regularization and one feasible original control construct a unique optimum and its
physical H² state. The observation family may be infinite. -/
@[main_result, folklore]
theorem existsUnique_stateConstrainedOptimal
    (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K)
    (φ : I → 𝓢(E, ℂ)) (b : I → ℝ)
    (hne : ∃ u ∈ K, ∀ i, (state B f u (φ i)).re ≤ b i) (hα : 0 < α) :
    ∃! u, IsStateConstrainedOptimal B f z α K φ b u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_optimal_control B f z α
    (hconv.inter (convex_stateAdmissible B f φ b))
    (hclosed.inter (isClosed_stateAdmissible B f φ b))
    (by rcases hne with ⟨u, hu, hs⟩; exact ⟨u, hu, hs⟩) hα
  exact ⟨u, (isStateConstrainedOptimal_iff B f z α K φ b u).mpr hu,
    fun v hv ↦ huniq v ((isStateConstrainedOptimal_iff B f z α K φ b v).mp hv)⟩

omit [CompleteSpace U] in
/-- The original state observations have their computed bounded-linear control derivatives. -/
@[folklore]
theorem hasFDerivAt_stateObservation
    (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (φ : 𝓢(E, ℂ)) (u : U) :
    HasFDerivAt (fun v ↦ (state B f v φ).re) ((stateObservation φ).comp B) u := by
  have he : (fun v ↦ (state B f v φ).re) =
      fun v ↦ stateObservation φ f + ((stateObservation φ).comp B) v := by
    funext v
    simp only [state, ← stateObservation_apply, map_add, ContinuousLinearMap.comp_apply]
  rw [he]
  exact ((stateObservation φ).comp B).hasFDerivAt.const_add _

omit [CompleteSpace U] in
private theorem convex_reducedObjective
    (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ univ (reducedObjective B f z α) := by
  rw [reducedObjective_eq]
  have hsq : ConvexOn ℝ univ (fun w : Lp ℂ 2 (volume : Measure E) ↦ ‖w‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hobs := hsq.comp_affineMap (B.toLinearMap.toAffineMap - AffineMap.const ℝ U (z - f))
  have hsqU : ConvexOn ℝ univ (fun u : U ↦ ‖u‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  convert! (hobs.smul (c := (1 / 2 : ℝ)) (by norm_num)).add
    (hsqU.smul (c := α / 2) (div_nonneg hα (by norm_num))) using 1

/-- Physical state feasibility, complementary multipliers and the computed Lagrangian
variational inequality on the original control set. -/
def IsStateKKT (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (K : Set U)
    (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) [Fintype I] (u : U) (q : I → ℝ) : Prop :=
  u ∈ K ∧ u ∈ stateAdmissible B f φ b ∧
    (∀ i, 0 ≤ q i) ∧ (∀ i, q i * ((state B f u (φ i)).re - b i) = 0) ∧
    ∀ v ∈ K, 0 ≤ inner ℝ (trackingGradient B (z - f) α u) (v - u) +
      ∑ i, q i * stateObservation (φ i) (B (v - u))

variable [Fintype I]
/-- Strict physical state feasibility constructs complementary multipliers at every attained
optimum for finitely many original observations. -/
@[main_result, folklore]
theorem exists_stateKKT_of_optimal
    (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hα : 0 ≤ α)
    (φ : I → 𝓢(E, ℂ)) (b : I → ℝ) {u : U}
    (hu : IsStateConstrainedOptimal B f z α K φ b u)
    (hslater : ∃ v ∈ K, ∀ i, (state B f v (φ i)).re < b i) :
    ∃ q, IsStateKKT B f z α K φ b u q := by
  let g : I → U → ℝ := fun i v ↦ (state B f v (φ i)).re - b i
  let g' : I → StrongDual ℝ U := fun i ↦ (stateObservation (φ i)).comp B
  have hg (i : I) : HasFDerivAt (g i) (g' i) u :=
    (hasFDerivAt_stateObservation B f (φ i) u).sub_const _
  have hc (i : I) : ConvexOn ℝ K (g i) := by
    refine ⟨hconv, fun x hx y hy a c ha hc hac ↦ ?_⟩
    change stateObservation (φ i) (f + B (a • x + c • y)) - b i ≤
      a * (stateObservation (φ i) (f + B x) - b i) +
      c * (stateObservation (φ i) (f + B y) - b i)
    simp only [map_add, map_smul, smul_eq_mul]
    have he (r : ℝ) : a * r + c * r = r := by rw [← add_mul, hac, one_mul]
    nlinarith only [he (stateObservation (φ i) f), he (b i)]
  have hmin : IsMinOn (reducedObjective B f z α) {v ∈ K | ∀ i, g i v ≤ 0} u := by
    intro v hv
    exact hu.2.2 v hv.1 _ (state_memSobolev B f v) (state_spec B f v)
      (fun i ↦ sub_nonpos.mp (hv.2 i))
  obtain ⟨q, hk⟩ := slater_kktMultiplierExistence
    ((convex_reducedObjective B f z hα).subset (subset_univ K) hconv) hc
    (hasFDerivAt_reducedObjective B f z α u).differentiableAt
    (fun i ↦ (hg i).differentiableAt) hu.1
    (fun i ↦ sub_nonpos.mpr (hu.2.1 i)) hmin
    (by rcases hslater with ⟨v, hv, hs⟩; exact ⟨v, hv, fun i ↦ sub_neg.mpr (hs i)⟩)
  have hd : HasFDerivAt (fun v ↦ VI.inequalityLagrangian (reducedObjective B f z α) g v q)
      (innerSL ℝ (trackingGradient B (z - f) α u) + ∑ i, q i • g' i) u :=
    (hasFDerivAt_reducedObjective B f z α u).add
      (HasFDerivAt.fun_sum fun i _ ↦ (hg i).const_mul (q i))
  refine ⟨q, hu.1, hu.2.1, hk.2.1, hk.2.2.2, fun v hv ↦ ?_⟩
  have hh := hk.1.2 hv
  rw [hd.fderiv] at hh
  simpa only [add_apply, sum_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, g'] using hh

/-- The computed physical-state KKT system implies global comparison with every original feasible
control and H² state. -/
@[folklore]
theorem IsStateKKT.optimal
    {B : U →L[ℝ] Lp ℂ 2 (volume : Measure E)}
    {f z : Lp ℂ 2 (volume : Measure E)} {α : ℝ} {K : Set U}
    (hconv : Convex ℝ K) (hα : 0 ≤ α)
    {φ : I → 𝓢(E, ℂ)} {b : I → ℝ} {u : U} {q : I → ℝ}
    (hk : IsStateKKT B f z α K φ b u q) :
    IsStateConstrainedOptimal B f z α K φ b u := by
  apply (isStateConstrainedOptimal_iff B f z α K φ b u).mpr
  apply (isOptimalControl_iff_variationalInequality B f z α
    (hconv.inter (convex_stateAdmissible B f φ b)) hα u).mpr
  refine ⟨⟨hk.1, hk.2.1⟩, fun v hv ↦ ?_⟩
  have hsum : ∑ i, q i * stateObservation (φ i) (B (v - u)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have he : stateObservation (φ i) (B (v - u)) =
        (state B f v (φ i)).re - (state B f u (φ i)).re := by
      change stateObservation (φ i) (B (v - u)) =
        stateObservation (φ i) (f + B v) - stateObservation (φ i) (f + B u)
      simp only [map_sub, map_add]
      ring
    rw [he]
    have hh := mul_nonpos_of_nonneg_of_nonpos (hk.2.2.1 i)
      (sub_nonpos.mpr (hv.2 i))
    have hz := hk.2.2.2.1 i
    nlinarith only [hh, hz]
  have hfirst := hk.2.2.2.2 v hv.1
  linarith

/-- Under strict physical feasibility, original global optimality is equivalent to the existence
of computed complementary state multipliers. -/
@[main_result, folklore]
theorem isStateConstrainedOptimal_iff_exists_multiplier
    (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hα : 0 ≤ α)
    (φ : I → 𝓢(E, ℂ)) (b : I → ℝ)
    (hslater : ∃ v ∈ K, ∀ i, (state B f v (φ i)).re < b i) (u : U) :
    IsStateConstrainedOptimal B f z α K φ b u ↔
      ∃ q, IsStateKKT B f z α K φ b u q :=
  ⟨fun hu ↦ exists_stateKKT_of_optimal B f z α hconv hα φ b hu hslater,
    fun ⟨_, hk⟩ ↦ hk.optimal hconv hα⟩

/-- Original PDE data, positive regularization and a strict physical feasible point construct the
unique optimal control and complementary state multipliers. -/
@[main_result, folklore]
theorem exists_stateConstrainedOptimal_multiplier
    (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hα : 0 < α)
    (φ : I → 𝓢(E, ℂ)) (b : I → ℝ)
    (hslater : ∃ v ∈ K, ∀ i, (state B f v (φ i)).re < b i) :
    ∃ u q, IsStateConstrainedOptimal B f z α K φ b u ∧
      IsStateKKT B f z α K φ b u q ∧
      ∀ v, IsStateConstrainedOptimal B f z α K φ b v → v = u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_stateConstrainedOptimal B f z α hconv hclosed φ b
    (by rcases hslater with ⟨v, hv, hs⟩; exact ⟨v, hv, fun i ↦ (hs i).le⟩) hα
  obtain ⟨q, hq⟩ := exists_stateKKT_of_optimal B f z α hconv hα.le φ b hu hslater
  exact ⟨u, q, hu, hq, huniq⟩

/-- With unrestricted controls, the computed physical-state Lagrangian derivative is the zero
continuous-dual functional. -/
@[main_result, folklore]
theorem IsStateKKT.stationarity_univ
    {B : U →L[ℝ] Lp ℂ 2 (volume : Measure E)}
    {f z : Lp ℂ 2 (volume : Measure E)} {α : ℝ}
    {φ : I → 𝓢(E, ℂ)} {b : I → ℝ} {u : U} {q : I → ℝ}
    (hk : IsStateKKT B f z α univ φ b u q) :
    innerSL ℝ (trackingGradient B (z - f) α u) +
      ∑ i, q i • (stateObservation (φ i)).comp B = 0 := by
  apply (VI.isVISolution_univ_iff (F := fun _ : U ↦
    innerSL ℝ (trackingGradient B (z - f) α u) +
      ∑ i, q i • (stateObservation (φ i)).comp B) (x := u)).mp
  refine ⟨mem_univ u, fun v _ ↦ ?_⟩
  simpa only [add_apply, sum_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, ContinuousLinearMap.comp_apply] using hk.2.2.2.2 v (mem_univ v)

/-- Every strictly inactive original physical observation has zero multiplier. -/
@[folklore]
theorem IsStateKKT.multiplier_eq_zero_of_strict
    {B : U →L[ℝ] Lp ℂ 2 (volume : Measure E)}
    {f z : Lp ℂ 2 (volume : Measure E)} {α : ℝ} {K : Set U}
    {φ : I → 𝓢(E, ℂ)} {b : I → ℝ} {u : U} {q : I → ℝ}
    (hk : IsStateKKT B f z α K φ b u q) (i : I)
    (hi : (state B f u (φ i)).re < b i) : q i = 0 :=
  (mul_eq_zero.mp (hk.2.2.2.1 i)).resolve_right (sub_ne_zero.mpr hi.ne)

/-- The actual complementary multipliers imply a quadratic control-error bound against every
original feasible physical H² state. -/
@[main_result, folklore]
theorem IsStateKKT.quadratic_growth
    {B : U →L[ℝ] Lp ℂ 2 (volume : Measure E)}
    {f z : Lp ℂ 2 (volume : Measure E)} {α : ℝ} {K : Set U}
    (hconv : Convex ℝ K) (hα : 0 ≤ α)
    {φ : I → 𝓢(E, ℂ)} {b : I → ℝ} {u : U} {q : I → ℝ}
    (hk : IsStateKKT B f z α K φ b u q)
    {v : U} (hv : v ∈ K) (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y)
    (he : ellipticOperator y = ((f + B v : Lp ℂ 2 volume) : 𝓢'(E, ℂ)))
    (hs : ∀ i, (y (φ i)).re ≤ b i) :
    α / 2 * ‖v - u‖ ^ 2 ≤ objective z α v y hy - reducedObjective B f z α u := by
  have hu := (isStateConstrainedOptimal_iff B f z α K φ b u).mp (hk.optimal hconv hα)
  have hfirst := ((isOptimalControl_iff_variationalInequality B f z α
    (hconv.inter (convex_stateAdmissible B f φ b)) hα u).mp hu).2 v
      ⟨hv, by rw [solution_unique (f + B v) he] at hs; exact hs⟩
  rw [objective_of_equation B f z α v y hy he, reducedObjective_eq,
    trackingObjective_expansion B (z - f) α u v]
  have hnorm : 0 ≤ (1 / 2 : ℝ) * ‖B (v - u)‖ ^ 2 := by positivity
  linarith

end OptimizationDynamics.OptimalControl.Sobolev
