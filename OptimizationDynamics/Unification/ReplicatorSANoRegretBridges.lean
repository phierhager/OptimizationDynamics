/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorFlow.Basic
public import OptimizationDynamics.Dynamics.StochasticApproximation.ChainTransitive
public import OptimizationDynamics.Game.CorrelatedEquilibrium
public import OptimizationDynamics.Game.Learning.RegretMatching
public import OptimizationDynamics.Geometry.Simplex.Fisher
import OptimizationDynamics.Meta.Provenance

/-!
# Replicator, Stochastic Approximation, and No-Regret Bridges (`26.15`, `26.16`, `26.17`)

Genuine cross-field equivalences and unification theorems directly composing existing repository
libraries without duplicating underlying models:

* **`26.15` — Replicator dynamics ↔ entropic mirror flows:**
  1. `replicator_eq_entropic_mirror_flow`: any differentiable dual score trajectory evolving by
     `y' t = -g (softmax (y t))` induces an exact replicator ODE trajectory `x t = softmax (y t)`
     with exact KL Lyapunov dissipation `d/dt KL(p ‖ x t) = -⟨g (x t), x t - p⟩`.
  2. `entropic_mirror_flow_log_score_bridge`: conversely, any positive simplex replicator solution
     `x t ∈ positiveSimplex I` induces log-scores `y t i = log (x t i)` evolving by the shifted
     entropic mirror flow `y' t i = -g (x t) i + ⟨x t, g (x t)⟩` and satisfying the exact KL
     Lyapunov derivative identity.
  3. `replicator_vs_fenchel_coupling_dissipation`: bridges `IsMirrorFlow.fenchelCoupling_
     lyapunovIdentity` (`OptimizationDynamics.Dynamics.MirrorFlow.Basic`) with Fisher variance
     dissipation
     `d/dt ⟨x t, g⟩ = -Var_{x t}(g)` (`sum_mul_replicator_eq_variance`).

* **`26.16` — Stochastic approximation ↔ perturbed dynamical systems:**
  4. `sa_interpolation_is_perturbed_ode`: composes `IsStochasticApproximationInterpolation`
     (`eq_robbinsMonro`, `hasDerivWithinAt_compensated`, `finite_window_flow_tracking_bound`) with
     `toIsSelectedDriftInterpolation` and `isDifferentialInclusionPerturbedSolution`.
  5. `sa_perturbed_system_apt_and_ict_bridge`: composes `isAsymptoticPseudoTrajectory` and
     `nonempty_compact_internallyChainTransitive_limitSet` (`Limit.lean`, `ChainTransitive.lean`)
     into a unified SA → perturbed inclusion → APT → nonempty compact ICT ω-limit set theorem.
  6. `sa_martingale_noise_to_apt_bridge`: composes `stochasticApproximation_isPerturbedSolution_ae`
     with `isAsymptoticPseudoTrajectory` and `nonempty_compact_internallyChainTransitive_limitSet`
     to obtain almost-sure APT and ICT limit sets directly from martingale-difference noise.

* **`26.17` — No-regret learning ↔ correlated equilibria:**
  7. `no_external_regret_iff_average_cce`: exact `iff` unifying mixed average-play and pure
     empirical-play `ε`-coarse correlated equilibrium with bounded cumulative external regret
     (composing `Game.isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff` and
     `Game.isApproxCoarseCorrelatedEquilibrium_empiricalDistribution_iff`).
  8. `no_swap_regret_iff_average_ce`: exact `iff` unifying mixed average-play and pure
     empirical-play `ε`-correlated equilibrium with bounded cumulative swap regret, bridged to
     `internalRegret_eq_swapRegret` from `OptimizationDynamics.Game.Learning.RegretMatching`.
  9. `no_regret_hierarchy_ce_cce_nash_bridge`: unifies the full equilibrium hierarchy on finite
     games: `CE ⇒ CCE`, product-distribution `CE ↔ CCE ↔ Nash`, and pairwise-internal-regret
     to swap-regret `|A i| * ε`-correlated equilibrium conversion.

## References

* [mertikopoulos2016] and [hofbauer2002] for replicator dynamics and entropic mirror flows.
* [legacci2024] for the Fenchel-coupling Lyapunov identity of continuous-time mirror flows.
* [benaim1999] and [benaim2005] for stochastic approximation, APTs, and ICT limit sets.
* [aumann1974], [hart2000], and [blum2007] for no-regret learning and correlated equilibria.
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology

namespace OptimizationDynamics.Unification

open OptimizationDynamics.Game

/-! ### `26.15`: Replicator dynamics ↔ entropic mirror flows -/

section ReplicatorMirrorFlowBridge

variable {I : Type*} [Fintype I] [Nonempty I]

/-- **Entropic mirror flow induces exact replicator ODE and KL Lyapunov dissipation (`26.15`).**
If a differentiable score path `y : ℝ → I → ℝ` solves the dual mirror flow
`y' t = -g (softmax (y t))`, then the primal path `x t = softmax (y t)` satisfies:
1. the exact replicator ODE `x' t i = replicator (x t) (-g (x t)) i` for every `i : I`;
2. the exact KL-divergence Lyapunov identity
   `d/dt (∑ i, p i * log (p i / x t i)) = -∑ i, (x t i - p i) * g (x t) i`
   for every comparator `p ∈ simplex I`.

Adapted from [mertikopoulos2016] and [hofbauer2002]: differs from the sources by deriving both the
replicator ODE and the exact KL Lyapunov derivative simultaneously from `softmax_hasReplicator
Velocity`. -/
@[main_result, cite mertikopoulos2016 "Replicator dynamics as entropic mirror flow"
  (relation := adapted)]
theorem replicator_eq_entropic_mirror_flow
    {g : (I → ℝ) → I → ℝ} {y : ℝ → I → ℝ} {t : ℝ}
    (hy : HasDerivAt y (-g (softmax (y t))) t) :
    let x := fun s ↦ softmax (y s)
    (∀ i : I, HasDerivAt (fun s ↦ x s i) (replicator (x t) (-g (x t)) i) t) ∧
    (∀ p : I → ℝ, p ∈ simplex I →
      HasDerivAt (fun s ↦ ∑ i : I, p i * Real.log (p i / x s i))
        (-∑ i : I, (x t i - p i) * g (x t) i) t) := by
  intro x
  have hrep : ∀ i : I, HasDerivAt (fun s ↦ x s i) (replicator (x t) (-g (x t)) i) t :=
    fun i ↦ softmax_hasReplicatorVelocity hy i
  refine ⟨hrep, fun p hp ↦ ?_⟩
  have hterm (i : I) :
      HasDerivAt (fun s ↦ p i * Real.log (p i / x s i))
        (p i * (g (x t) i - ∑ j : I, x t j * g (x t) j)) t := by
    by_cases hpi : p i = 0
    · simpa [hpi] using hasDerivAt_const t (0 : ℝ)
    · have hxt_pos : 0 < x t i := softmax_pos (y t) i
      have hdiv : HasDerivAt (fun s ↦ p i / x s i)
          (-(p i * replicator (x t) (-g (x t)) i) / (x t i) ^ 2) t := by
        simpa [Pi.div_def] using (hasDerivAt_const t (p i)).div (hrep i) hxt_pos.ne'
      have hlog := hdiv.log (div_ne_zero hpi hxt_pos.ne')
      have hmul := hlog.const_mul (p i)
      refine hmul.congr_deriv ?_
      dsimp only [replicator]
      have hmean : ∑ j : I, x t j * (-g (x t)) j = -∑ j : I, x t j * g (x t) j := by
        simp [Pi.neg_apply, mul_neg, sum_neg_distrib]
      rw [hmean, Pi.neg_apply]
      field_simp [hpi, hxt_pos.ne']
      ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  refine hsum.congr_deriv ?_
  have h1 : ∑ i : I, p i * (g (x t) i - ∑ j : I, x t j * g (x t) j) =
      (∑ i : I, p i * g (x t) i) - (∑ i : I, p i) * (∑ j : I, x t j * g (x t) j) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [h1, hp.2, one_mul]
  have h2 : -∑ i : I, (x t i - p i) * g (x t) i =
      (∑ i : I, p i * g (x t) i) - ∑ j : I, x t j * g (x t) j := by
    simp_rw [sub_mul, sum_sub_distrib]; ring
  exact h2.symm

omit [Nonempty I] in
/-- **Converse: replicator ODE induces shifted entropic mirror flow in log-scores (`26.15`).**
If a positive simplex trajectory `x : ℝ → I → ℝ` satisfies the replicator ODE
`x' t i = replicator (x t) (-g (x t)) i` with `x t ∈ positiveSimplex I`, then the log-score
trajectory `y s i = Real.log (x s i)` satisfies:
1. `y' t i = -g (x t) i + ∑ j, x t j * g (x t) j` (constant-shifted dual mirror flow);
2. `softmax (y t) = x t` (exact primal recovery).

Adapted from [hofbauer2002] and [mertikopoulos2016]: differs from the sources by establishing the
exact converse log-coordinate derivative and `softmax_log` primal recovery identity. -/
@[main_result, cite hofbauer2002 "Replicator ODE in log-score coordinates" (relation := adapted)]
theorem entropic_mirror_flow_log_score_bridge
    {g : (I → ℝ) → I → ℝ} {x : ℝ → I → ℝ} {t : ℝ}
    (hx_pos : x t ∈ positiveSimplex I)
    (hx_ode : ∀ i : I, HasDerivAt (fun s ↦ x s i) (replicator (x t) (-g (x t)) i) t) :
    (∀ i : I, HasDerivAt (fun s ↦ Real.log (x s i))
      (-g (x t) i + ∑ j : I, x t j * g (x t) j) t) ∧
    softmax (fun i ↦ Real.log (x t i)) = x t := by
  refine ⟨fun i ↦ ?_, softmax_log hx_pos⟩
  have hpos := hx_pos.1 i
  have hlog := (hx_ode i).log hpos.ne'
  refine hlog.congr_deriv ?_
  dsimp only [replicator]
  have hmean : ∑ j : I, x t j * (-g (x t)) j = -∑ j : I, x t j * g (x t) j := by
    simp [Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [hmean, Pi.neg_apply]
  field_simp [hpos.ne']
  ring

/-- **Mirror-flow Fenchel coupling dissipation bridges to Fisher variance dissipation (`26.15`).**
Unifies `IsMirrorFlow.fenchelCoupling_lyapunovIdentity`
(`OptimizationDynamics.Dynamics.MirrorFlow.Basic`) on an
arbitrary real normed space `E` with the exact Fisher-metric payoff-variance dissipation identity
`d/dt ⟨x t, g⟩ = -Var_{x t}(g)` along simplex replicator dynamics
(`sum_mul_replicator_eq_variance`).

Adapted from [legacci2024], Eq. (C.5), and [mertikopoulos2016]: differs from the sources by pairing
the general Banach-space Fenchel-coupling Lyapunov identity with exact simplex variance
dissipation. -/
@[main_result, cite legacci2024 "Eq. (C.5), Fenchel coupling and variance dissipation"
  (relation := adapted)]
theorem replicator_vs_fenchel_coupling_dissipation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (M : MirrorMapOn E K) (hM : M.HasConjugateGradient)
    (F : E → StrongDual ℝ E) (y : ℝ → StrongDual ℝ E)
    (hflow : IsMirrorFlow M F y) (p : E) {t : ℝ} (ht : 0 ≤ t)
    {z : ℝ → I → ℝ} (g : I → ℝ) (hz : HasDerivAt z (-g) t) :
    HasDerivWithinAt (fun s ↦ M.fenchelCoupling p (y s))
      (-F (M.choice (y t)) (M.choice (y t) - p)) (Ici 0) t ∧
    HasDerivAt (fun s ↦ ∑ i : I, softmax (z s) i * g i)
      (-(∑ i : I, softmax (z t) i * (g i - ∑ j : I, softmax (z t) j * g j) ^ 2)) t := by
  refine ⟨hflow.fenchelCoupling_lyapunovIdentity hM p ht, ?_⟩
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (softmax_hasReplicatorVelocity hz i).mul_const (g i)
  refine hsum.congr_deriv ?_
  have hneg : ∑ i : I, replicator (softmax (z t)) (-g) i * g i =
      -∑ i : I, g i * replicator (softmax (z t)) g i := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [replicator]
    have hmean : ∑ j : I, softmax (z t) j * (-g) j = -∑ j : I, softmax (z t) j * g j := by
      simp [Pi.neg_apply, mul_neg, sum_neg_distrib]
    rw [hmean, Pi.neg_apply]
    ring
  rw [hneg, sum_mul_replicator_eq_variance (softmax_mem_simplex (z t)) g]

end ReplicatorMirrorFlowBridge

/-! ### `26.16`: Stochastic approximation ↔ perturbed dynamical systems -/

section SAPerturbedODEBridge

/-- **Discrete SA interpolation bridges to compensated perturbed ODE and tracking (`26.16`).**
Given an affine interpolation `IsStochasticApproximationInterpolation F η ξ u x w` on an arbitrary
real normed space `E`:
1. The nodal iterates obey the exact Robbins–Monro recursion `robbinsMonro`.
2. Over any finite window `[a, b]`, `x` tracks the exact ODE `g' = -F g` within the explicit
   Grönwall error bound `δ + gronwallBound 0 K (K * (ε + δ)) (t - a)`.
3. Under vanishing scaled drift `η n • F (u n) → 0` and convergent noise series, `(x, w)` is a
   `IsDifferentialInclusionPerturbedSolution` of the singleton inclusion `p ↦ {F p}`.

Adapted from [benaim1999], Proposition 4.1, and [benaim2005], Section 1: differs from the sources
by chaining `eq_robbinsMonro`, `finite_window_flow_tracking_bound`, and
`isDifferentialInclusionPerturbedSolution` on arbitrary real normed spaces `E`. -/
@[main_result, cite benaim1999 "Proposition 4.1, SA interpolation as perturbed ODE"
  (relation := adapted)]
theorem sa_interpolation_is_perturbed_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {η : ℕ → ℝ} {ξ u : ℕ → E} {x w : ℝ → E}
    (h : IsStochasticApproximationInterpolation F η ξ u x w)
    (hη : ∀ n, 0 ≤ η n)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (hdrift : Tendsto (fun n ↦ η n • F (u n)) atTop (𝓝 0))
    {W : E} (hW : Tendsto (fun n ↦ ∑ j ∈ range n, η j • ξ j) atTop (𝓝 W)) :
    (∀ n, u n = robbinsMonro F η (fun n (_ : Unit) ↦ ξ n) (fun _ ↦ u 0) n ()) ∧
    IsDifferentialInclusionPerturbedSolution (fun p ↦ {F p}) x w ∧
    (∀ {K : NNReal} {a b ε δ : ℝ}, LipschitzWith K F → 0 ≤ a →
      ContinuousOn x (Icc a b) → ContinuousOn w (Icc a b) →
      (∀ n s, s ∈ Ico a b → s ∈ Ico (stochasticApproximationTime η n)
        (stochasticApproximationTime η (n + 1)) → η n * ‖F (u n) + ξ n‖ ≤ ε) →
      (∀ s ∈ Icc a b, ‖w s - w a‖ ≤ δ) →
      ∀ {g : ℝ → E}, ContinuousOn g (Icc a b) →
      (∀ s ∈ Ico a b, HasDerivWithinAt g (-F (g s)) (Ici s) s) → g a = x a →
      ∀ {t : ℝ}, t ∈ Icc a b →
      dist (x t) (g t) ≤ δ + gronwallBound 0 K (K * (ε + δ)) (t - a)) := by
  refine ⟨fun n ↦ h.eq_robbinsMonro hη n, ?_, fun hF ha hx hw hlag hnoise _ hg hg' hinit _ ht ↦
    h.finite_window_flow_tracking_bound hinf hF ha hx hw hlag hnoise hg hg' hinit ht⟩
  exact h.toIsSelectedDriftInterpolation.isDifferentialInclusionPerturbedSolution hη hinf
    (fun _ ↦ rfl) hdrift hW

/-- **Bounded perturbed SA solution is both an APT and has a compact ICT ω-limit set (`26.16`).**
Directly composes `IsDifferentialInclusionPerturbedSolution.isAsymptoticPseudoTrajectory` and
`nonempty_compact_internallyChainTransitive_limitSet` for any bounded perturbed solution of a
finite-dimensional Marchaud differential inclusion.

Adapted from [benaim2005], Theorems 3.6 and 4.2: differs from the sources by combining the APT
shadowing property and the compact internally chain-transitive limit set in one bridge. -/
@[main_result, cite benaim2005 "Theorems 3.6 and 4.2, APT and ICT limit set" (relation := adapted)]
theorem sa_perturbed_system_apt_and_ict_bridge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E → Set E} {x w : ℝ → E}
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) :
    IsDifferentialInclusionAPT A x ∧
    (trajectoryLimitSet atTop x).Nonempty ∧
    IsCompact (trajectoryLimitSet atTop x) ∧
    IsInternallyChainTransitiveFor A (trajectoryLimitSet atTop x) := by
  obtain ⟨hne, hcp, hict⟩ := h.nonempty_compact_internallyChainTransitive_limitSet hA hR
  exact ⟨h.isAsymptoticPseudoTrajectory hA hR, hne, hcp, hict⟩

/-- **Martingale-noise stochastic approximation yields a.s. APT and ICT limit sets (`26.16`).**
End-to-end probabilistic bridge composing `stochasticApproximation_isPerturbedSolution_ae`,
`isAsymptoticPseudoTrajectory`, and `nonempty_compact_internallyChainTransitive_limitSet`: under
summable conditional second moments of martingale-difference increments `η n * ξ n`, almost every
bounded interpolated sample path is an asymptotic pseudotrajectory of `A` with nonempty compact
internally chain-transitive ω-limit set.

Adapted from [benaim2005], Sections 1, 3.6, and 4.2: differs from the source by chaining the
martingale-noise criterion directly to both APT and ICT conclusions almost surely. -/
@[main_result, cite benaim2005 "Martingale SA almost-sure APT and ICT limit set"
  (relation := adapted)]
theorem sa_martingale_noise_to_apt_bridge
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) {A : (I → ℝ) → Set (I → ℝ)} (hA : IsMarchaudDrift A)
    {η : ℕ → ℝ} {a ξ u : Ω → ℕ → I → ℝ} {x w : Ω → ℝ → I → ℝ}
    (hη : ∀ n, 0 ≤ η n) (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (h : ∀ᵐ ω ∂μ, IsSelectedDriftInterpolation η (a ω) (ξ ω) (u ω) (x ω) (w ω) ∧
      (∀ n, a ω n ∈ A (u ω n)) ∧ Tendsto (fun n ↦ η n • a ω n) atTop (𝓝 0) ∧
      ∃ R : ℝ, ∀ t ≥ 0, ‖x ω t‖ ≤ R)
    (hd : ∀ i n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ η n * ξ ω n i))
    (hd2 : ∀ i n, MemLp (fun ω ↦ η n * ξ ω n i) 2 μ)
    (hc : ∀ i n, μ[fun ω ↦ η n * ξ ω n i | ℱ n] =ᵐ[μ] 0)
    (hsum : ∀ i, Summable (fun n ↦ ∫ ω, (η n * ξ ω n i) ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ,
      IsDifferentialInclusionAPT A (x ω) ∧
      (trajectoryLimitSet atTop (x ω)).Nonempty ∧
      IsCompact (trajectoryLimitSet atTop (x ω)) ∧
      IsInternallyChainTransitiveFor A (trajectoryLimitSet atTop (x ω)) := by
  have hpert := stochasticApproximation_isPerturbedSolution_ae ℱ hη hinf
    (h.mono fun ω ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩) hd hd2 hc hsum
  filter_upwards [hpert, h] with ω hp ⟨_, _, _, R, hR⟩
  exact sa_perturbed_system_apt_and_ict_bridge hp hA hR

end SAPerturbedODEBridge

/-! ### `26.17`: No-regret learning ↔ correlated equilibria -/

section NoRegretCEBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- **No external regret iff average/empirical coarse correlated equilibrium (`26.17`).**
Unifies both mixed play (`averageDistribution μ T`) and realized pure play
(`empiricalDistribution a T`) with bounded cumulative external regret across all players, directly
composing `Game.isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff` and
`Game.isApproxCoarseCorrelatedEquilibrium_empiricalDistribution_iff`.

Adapted from [hart2000], Section 3: differs from the source by packaging both mixed average and
pure empirical finite-horizon equivalences into a single bridge. -/
@[main_result, cite hart2000 "Section 3, no external regret iff CCE" (relation := adapted)]
theorem no_external_regret_iff_average_cce [∀ i, DecidableEq (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {ε : ℝ} {T : ℕ} (hT : 0 < T)
    {μ : ℕ → (∀ j, A j) → ℝ} (hμ : ∀ t, μ t ∈ simplex (∀ j, A j))
    (a : ℕ → ∀ j, A j) :
    (IsApproxCoarseCorrelatedEquilibrium ℓ ε (averageDistribution μ T) ↔
      ∀ i (b : A i), ∑ t ∈ range T, ∑ p, μ t p * (ℓ i p - ℓ i (deviate p i b)) ≤ ε * T) ∧
    (IsApproxCoarseCorrelatedEquilibrium ℓ ε (empiricalDistribution a T) ↔
      ∀ i (b : A i), ∑ t ∈ range T, (ℓ i (a t) - ℓ i (deviate (a t) i b)) ≤ ε * T) :=
  ⟨isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff hμ hT,
    isApproxCoarseCorrelatedEquilibrium_empiricalDistribution_iff a hT⟩

/-- **No swap regret iff average/empirical correlated equilibrium (`26.17`).**
Unifies mixed average play (`averageDistribution μ T`), realized pure play
(`empiricalDistribution a T`), and the internal-regret decomposition `internalRegret_eq_swapRegret`
(`OptimizationDynamics.Game.Learning.RegretMatching`), directly composing
`Game.isApproxCorrelatedEquilibrium_averageDistribution_iff` and
`Game.isApproxCorrelatedEquilibrium_empiricalDistribution_iff`.

Adapted from [hart2000], Section 3, and [blum2007]: differs from the sources by combining the
mixed, empirical, and pairwise internal-regret identities in one exact finite-horizon bridge. -/
@[main_result, cite blum2007 "No swap regret iff correlated equilibrium" (relation := adapted)]
theorem no_swap_regret_iff_average_ce [∀ i, DecidableEq (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {ε : ℝ} {T : ℕ} (hT : 0 < T)
    {μ : ℕ → (∀ j, A j) → ℝ} (hμ : ∀ t, μ t ∈ simplex (∀ j, A j))
    (a : ℕ → ∀ j, A j) :
    (IsApproxCorrelatedEquilibrium ℓ ε (averageDistribution μ T) ↔
      ∀ i (φ : A i → A i),
        ∑ t ∈ range T, ∑ p, μ t p * (ℓ i p - ℓ i (deviate p i (φ (p i)))) ≤ ε * T) ∧
    (IsApproxCorrelatedEquilibrium ℓ ε (empiricalDistribution a T) ↔
      ∀ i (φ : A i → A i),
        ∑ t ∈ range T, (ℓ i (a t) - ℓ i (deviate (a t) i (φ (a t i)))) ≤ ε * T) ∧
    (∀ (i : ι) (ℓᵢ : ℕ → A i → ℝ) (x : ℕ → A i → ℝ) (φ : A i → A i),
      swapRegret ℓᵢ x T φ = ∑ j : A i, internalRegret ℓᵢ x T j (φ j)) :=
  ⟨isApproxCorrelatedEquilibrium_averageDistribution_iff hμ hT,
    isApproxCorrelatedEquilibrium_empiricalDistribution_iff a hT,
    fun _ ℓᵢ x φ ↦ by
      simp only [swapRegret, internalRegret]
      exact sum_comm⟩

/-- **Unified hierarchy: CE ⇒ CCE, product CE ↔ CCE ↔ Nash, and internal-to-swap conversion
(`26.17`).** Directly composes:
1. `IsApproxCorrelatedEquilibrium.isApproxCoarseCorrelatedEquilibrium` (`ε`-CE ⇒ `ε`-CCE);
2. `isCorrelatedEquilibrium_productDistribution_iff` and
   `isCoarseCorrelatedEquilibrium_productDistribution_iff` (product-play CE ↔ CCE ↔ Nash);
3. pairwise internal regret `≤ ε * T` for every switch `(j, k)` implies swap regret
   `≤ |A i| * ε * T` for every swap `φ : A i → A i` via `internalRegret_eq_swapRegret`.

Adapted from [aumann1974] and [hart2000]: differs from the sources by uniting the equilibrium
hierarchy and the quantitative `|A i| * ε` internal-to-swap regret bridge in one statement. -/
@[main_result, cite aumann1974 "CE, CCE, and Nash equilibrium hierarchy" (relation := adapted)]
theorem no_regret_hierarchy_ce_cce_nash_bridge
    (ℓ : ι → (∀ j, A j) → ℝ) :
    (∀ {ε : ℝ} {μ : (∀ j, A j) → ℝ},
      IsApproxCorrelatedEquilibrium ℓ ε μ → IsApproxCoarseCorrelatedEquilibrium ℓ ε μ) ∧
    (∀ {x : ∀ j, A j → ℝ}, (∀ j, x j ∈ simplex (A j)) →
      (IsCorrelatedEquilibrium ℓ (productDistribution x) ↔
        IsCoarseCorrelatedEquilibrium ℓ (productDistribution x)) ∧
      (IsCoarseCorrelatedEquilibrium ℓ (productDistribution x) ↔
        (mixedExtension ℓ).IsNashEquilibrium x)) ∧
    (∀ (i : ι) (ℓᵢ : ℕ → A i → ℝ) (x : ℕ → A i → ℝ) (T : ℕ) {ε : ℝ},
      (∀ j k : A i, internalRegret ℓᵢ x T j k ≤ ε * (T : ℝ)) →
      ∀ φ : A i → A i, swapRegret ℓᵢ x T φ ≤ (Fintype.card (A i) : ℝ) * (ε * (T : ℝ))) := by
  refine ⟨fun h ↦ h.isApproxCoarseCorrelatedEquilibrium, fun hx ↦ ?_,
    fun i ℓᵢ x T {ε} hpair φ ↦ ?_⟩
  · have hce := isCorrelatedEquilibrium_productDistribution_iff (ℓ := ℓ) hx
    have hcce := isCoarseCorrelatedEquilibrium_productDistribution_iff (ℓ := ℓ) hx
    exact ⟨hce.trans hcce.symm, hcce⟩
  · have hdecomp : swapRegret ℓᵢ x T φ = ∑ j : A i, internalRegret ℓᵢ x T j (φ j) := by
      simp only [swapRegret, internalRegret]
      exact sum_comm
    rw [hdecomp]
    calc ∑ j : A i, internalRegret ℓᵢ x T j (φ j)
        ≤ ∑ _j : A i, (ε * (T : ℝ)) := sum_le_sum fun j _ ↦ hpair j (φ j)
      _ = (Fintype.card (A i) : ℝ) * (ε * (T : ℝ)) := by simp

end NoRegretCEBridge

end OptimizationDynamics.Unification
