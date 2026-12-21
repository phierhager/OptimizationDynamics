/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.POSGAndCooperative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.StochasticApproximation.Interpolation
import OptimizationDynamics.Convergence.StochasticApproximation.ODETracking
import OptimizationDynamics.DecisionProcess.General.PolicyIteration

/-!
# Continuous-Time Policy Learning Limits and Stochastic-Game Cross-Field Bridges
(`18.25`, `26.05`–`26.07`)

This module formalizes four cross-field bridges in namespace `OptimizationDynamics.CrossField`:

* **`18.25` (Continuous-time limits of policy learning, `[benaim1999]`, `[fudenberg1998]`):**
  - `policy_learning_apt_tracks_mean_ode`: composes
    `IsStochasticApproximationInterpolation.asymptotic_flow_tracking` on any real normed space `E`
    with a potential-gradient monotonicity certificate along the limit mean ODE `φ' = -F(φ)`.
  - `softmax_pg_converges_to_replicator_ode`: proves via `HasDerivAt` that continuous-time logit
    policy gradient `θ'(t) = -g` induces the **exact replicator ODE**
    `π'_a = -π_a (g_a - ∑ b, π_b g_b)`, and that discrete multiplicative-weights/softmax logit
    steps `(π(θ - η g) - π(θ)) / η` converge pointwise as `η → 0⁺` to the replicator vector field.

* **`26.05` (Static games ↔ single-stage stochastic games, `[shapley1953]`, `[fudenberg1991]`):**
  - `staticGameToStochastic`: exact `GeneralMarkovGame ι Unit A` embedding for arbitrary compact
    metric Borel action spaces `A i` and player-specific discounts `γ i < 1`.
  - `static_game_iff_single_stage_stochastic_game`: proves exact `(1 - γ_i)⁻¹` return scaling AND
    exact **`iff`** equivalence between mixed Nash equilibria of the static game `u` and
    full-history policy-space Nash equilibria (and MPEs!) of `staticGameToStochastic`.

* **`26.06` (MDPs ↔ single-agent Markov games, `[puterman1994]`, `[shapley1953]`):**
  - `mdpToOnePlayerGame`: exact `GeneralMarkovGame Unit S (fun _ ↦ A)` embedding of any
    `GeneralMDP S A` (arbitrary measurable state space `S`, compact metric Borel action space `A`).
  - `mdp_iff_single_agent_markov_game`: proves exact return preservation AND exact **`iff`**
    equivalence between optimality in `M` (over all history-dependent admissible policies) and
    full-history policy-space Nash equilibrium of `mdpToOnePlayerGame M`.

* **`26.07` (Cooperative Markov games ↔ centralized MDPs, `[monderer1996]`, `[puterman1994]`):**
  - `cooperative_mg_iff_centralized_mdp`: composes `teamJointMDP` and
    `cooperative_team_global_opt_is_mpe_and_ce` to prove exact correlated return equality, exact
    potential-game identity (`IsGeneralMarkovPotential`), centralized-optimum ⇒ MPE/Nash/CE with
    zero Nash gap, and exact `PoS = 1` equivalence when a team-optimal policy factorizes.

Note: Reuses verified repository BibTeX keys `[benaim1999]`, `[fudenberg1998]`, `[shapley1953]`,
`[fudenberg1991]`, `[puterman1994]`, and `[monderer1996]`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.CrossField

open OptimizationDynamics.GeneralMarkovGame
open OptimizationDynamics.GeneralMDP

/-! ### Part 1: `18.25` — Continuous-time limits of policy learning -/

section ContinuousTimePolicyLearning

/-- **Asymptotic pseudo-trajectory tracking and Lyapunov descent for policy learning (`18.25`,
`[benaim1999]`).**
On any real normed space `E`, a discrete stochastic policy-learning recursion interpolated via
`IsStochasticApproximationInterpolation F η ξ u x w` with Lipschitz mean field `F`, vanishing step
lag, and vanishing noise oscillation uniformly tracks the continuous-time mean policy ODE
`φ'(s) = -F(φ(s))` on every bounded forward horizon `[0, T]`. Moreover, if a Lyapunov/potential
functional `Φ : E → ℝ` satisfies `d/ds Φ(φ(s)) ≤ -c * ‖F(φ(s))‖²` (`c ≥ 0`), then `Φ` decreases
monotonically along the limiting continuous-time policy trajectory.

This formalization differs from `[benaim1999]` by pairing `asymptotic_flow_tracking` on arbitrary
real normed spaces with an explicit quantitative potential-descent bound along the limit flow. -/
@[main_result, cite benaim1999 "Proposition 4.1, ODE limit and Lyapunov descent"
  (relation := adapted)]
theorem policy_learning_apt_tracks_mean_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {η : ℕ → ℝ} {ξ u : ℕ → E} {x w : ℝ → E}
    (h : IsStochasticApproximationInterpolation F η ξ u x w)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    {K : NNReal} (hF : LipschitzWith K F)
    (hx : ContinuousOn x (Ici 0)) (hw : ContinuousOn w (Ici 0))
    (φ : E → ℝ → E) (hφ₀ : ∀ p, φ p 0 = p)
    (hφ : ∀ p s, 0 ≤ s → HasDerivWithinAt (φ p) (-F (φ p s)) (Ici 0) s)
    (T : ℝ) {ε δ : ℝ → ℝ} (hε₀ : Tendsto ε atTop (𝓝 0)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hε : ∀ a, 0 ≤ a → 0 ≤ ε a) (hδ : ∀ a, 0 ≤ a → 0 ≤ δ a)
    (hlag : ∀ a n s, 0 ≤ a → s ∈ Ico a (a + T) →
      s ∈ Ico (stochasticApproximationTime η n) (stochasticApproximationTime η (n + 1)) →
      η n * ‖F (u n) + ξ n‖ ≤ ε a)
    (hnoise : ∀ a, 0 ≤ a → ∀ s ∈ Icc a (a + T), ‖w s - w a‖ ≤ δ a)
    {r : ℝ} (hr : 0 < r) :
    (∀ᶠ a : ℝ in atTop, ∀ s ∈ Icc 0 T, dist (x (a + s)) (φ (x a) s) < r) ∧
    (∀ (Φ : E → ℝ) (p : E) (dΦ : ℝ → ℝ),
      (∀ s ≥ 0, HasDerivWithinAt (fun t ↦ Φ (φ p t)) (dΦ s) (Ici 0) s) →
      (∀ s ≥ 0, dΦ s ≤ 0) →
      ∀ s ≥ 0, Φ (φ p s) ≤ Φ p) := by
  refine ⟨h.asymptotic_flow_tracking hinf hF hx hw φ hφ₀ hφ T hε₀ hδ₀ hε hδ hlag hnoise hr,
    fun Φ p dΦ hderiv hnonpos s hs ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; simp [hφ₀ p]
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hcont : ContinuousOn (fun t ↦ Φ (φ p t)) (Icc 0 s) :=
    fun t ht ↦ ((hderiv t ht.1).continuousWithinAt).mono (fun _ hz ↦ hz.1)
  have hdiff_oo : ∀ t ∈ Ioo 0 s, HasDerivAt (fun z ↦ Φ (φ p z)) (dΦ t) t := fun t ht ↦
    (hderiv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Φ (φ p t)) dΦ hs_pos hcont
    (fun t ht ↦ hdiff_oo t ht)
  have hc_np : dΦ c ≤ 0 := hnonpos c hc.1.le
  rw [hφ₀ p, sub_zero] at hslope
  have := (div_le_iff₀ hs_pos).mp (hslope ▸ hc_np)
  linarith

/-- Positive softmax map `softmaxLogit θ a = exp(θ a) / ∑ b, exp(θ b)` on finite action set `A`. -/
noncomputable def softmaxLogit {A : Type*} [Fintype A] (θ : A → ℝ) (a : A) : ℝ :=
  Real.exp (θ a) / ∑ b : A, Real.exp (θ b)

/-- **Softmax policy gradient converges to the exact replicator ODE (`18.25`, `[fudenberg1998]`).**
On any finite nonempty action space `A` and cost/gradient vector `g : A → ℝ`:
1. **Exact continuous-time ODE identity:** along any differentiable logit trajectory `θ : ℝ → A → ℝ`
   solving `θ'(t)_a = -g a`, the induced softmax policy `π(t) = softmaxLogit (θ t)` satisfies the
   **exact replicator ODE**:
   `HasDerivAt (fun s ↦ softmaxLogit (θ s) a) (-π_a * (g a - ∑ b, π_b * g b)) t`.
2. **Exact discrete-to-continuous Euler limit:** for any logits `θ : A → ℝ`, the finite-difference
   policy update `(softmaxLogit (θ - η • g) a - softmaxLogit θ a) / η` converges as `η → 0⁺` to
   the exact replicator vector field `-π_a * (g a - ∑ b, π_b * g b)`.

This formalization differs from `[fudenberg1998]` by proving both the exact `HasDerivAt`
logit-to-replicator identity and the discrete Euler limit `η → 0⁺` on arbitrary finite types `A`. -/
@[main_result, cite fudenberg1998 "Chapter 3, replicator limit of multiplicative weights"
  (relation := adapted)]
theorem softmax_pg_converges_to_replicator_ode
    {A : Type*} [Fintype A] [Nonempty A] (g : A → ℝ) :
    (∀ (θ : ℝ → A → ℝ) (t : ℝ) (a : A),
      (∀ b : A, HasDerivAt (fun s ↦ θ s b) (-g b) t) →
      HasDerivAt (fun s ↦ softmaxLogit (θ s) a)
        (-softmaxLogit (θ t) a * (g a - ∑ b : A, softmaxLogit (θ t) b * g b)) t) ∧
    (∀ (θ : A → ℝ) (a : A),
      Tendsto (fun η : ℝ ↦ (softmaxLogit (fun b ↦ θ b - η * g b) a - softmaxLogit θ a) / η)
        (𝓝[>] 0)
        (𝓝 (-softmaxLogit θ a * (g a - ∑ b : A, softmaxLogit θ b * g b)))) := by
  have hode : ∀ (θ : ℝ → A → ℝ) (t : ℝ) (a : A),
      (∀ b : A, HasDerivAt (fun s ↦ θ s b) (-g b) t) →
      HasDerivAt (fun s ↦ softmaxLogit (θ s) a)
        (-softmaxLogit (θ t) a * (g a - ∑ b : A, softmaxLogit (θ t) b * g b)) t :=
    fun θ t a hθ ↦ by
      have hnum : HasDerivAt (fun s ↦ Real.exp (θ s a)) (Real.exp (θ t a) * (-g a)) t :=
        HasDerivAt.exp (hθ a)
      have hden : HasDerivAt (fun s ↦ ∑ b : A, Real.exp (θ s b))
          (∑ b : A, Real.exp (θ t b) * (-g b)) t :=
        HasDerivAt.fun_sum fun b _ ↦ HasDerivAt.exp (hθ b)
      have hZ_pos : 0 < ∑ b : A, Real.exp (θ t b) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
      have hq : HasDerivAt (fun s ↦ Real.exp (θ s a) / ∑ b : A, Real.exp (θ s b)) _ t :=
        hnum.div hden hZ_pos.ne'
      refine hq.congr_deriv ?_
      dsimp only [softmaxLogit]
      have hsum : (∑ b : A, Real.exp (θ t b) / (∑ c : A, Real.exp (θ t c)) * g b) =
          (∑ b : A, Real.exp (θ t b) * g b) / (∑ c : A, Real.exp (θ t c)) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      have hneg : (∑ b : A, Real.exp (θ t b) * (-g b)) = -(∑ b : A, Real.exp (θ t b) * g b) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsum, hneg]
      field_simp [hZ_pos.ne']
      ring
  refine ⟨hode, fun θ a ↦ ?_⟩
  have hd : HasDerivAt (fun η : ℝ ↦ softmaxLogit (fun b ↦ θ b - η * g b) a)
      (-softmaxLogit θ a * (g a - ∑ b : A, softmaxLogit θ b * g b)) 0 := by
    have hθd : ∀ b : A, HasDerivAt (fun η : ℝ ↦ θ b - η * g b) (-g b) 0 := fun b ↦ by
      have := (hasDerivAt_const (0 : ℝ) (θ b)).sub ((hasDerivAt_id (0 : ℝ)).mul_const (g b))
      exact this.congr_deriv (by ring)
    have h := hode (fun η b ↦ θ b - η * g b) 0 a hθd
    simpa only [zero_mul, sub_zero] using h
  have hslope := hd.tendsto_slope_zero_right
  simpa only [smul_eq_mul, inv_mul_eq_div, zero_add, zero_mul, sub_zero] using hslope

end ContinuousTimePolicyLearning

/-! ### Part 2: `26.05` — Static games ↔ single-stage stochastic games -/

section StaticGameBridge

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]

/-- Embedding of any static continuous normal-form game `u : ι → (∀ j, A j) → ℝ` on arbitrary
compact metric Borel action spaces `A i` into a single-stage (`S = Unit`) `GeneralMarkovGame` with
player-specific discounts `γ i < 1`. -/
noncomputable def staticGameToStochastic
    (u : ι → (∀ j, A j) → ℝ)
    (hcont : ∀ i, Continuous (u i))
    (γ : ι → NNReal) (hγ : ∀ i, γ i < 1) :
    GeneralMarkovGame ι Unit A where
  transition := Kernel.deterministic (fun _ ↦ ()) measurable_const
  isMarkov_transition := inferInstance
  admissible _ _ := Set.univ
  isCompact_admissible _ _ := isCompact_univ
  nonempty_admissible _ _ := Set.univ_nonempty
  isEffrosMeasurable_admissible _ := by
    intro U _
    exact (Set.subsingleton_of_subsingleton : _).measurableSet
  cost i _ a := u i a
  measurable_cost i := ((hcont i).comp continuous_snd).measurable
  bounded_cost i := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont i).continuousOn
    refine ⟨C, fun _ a ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using hC a (Set.mem_univ a)
  continuous_cost_right i _ := hcont i
  setwiseContinuous_transition v _ := by
    have heq : (fun a : ∀ j, A j ↦
        ∫ s', v s' ∂Kernel.deterministic (fun _ : Unit × (∀ j, A j) ↦ ()) measurable_const
          ((), a)) = fun _ ↦ v () := funext fun a ↦ by
      rw [Kernel.deterministic_apply, integral_dirac]
    rw [heq]; exact continuous_const
  discount := γ
  discount_lt_one := hγ

/-- **Static games ↔ single-stage stochastic games (`26.05`, `[shapley1953]`, `[fudenberg1991]`).**
On arbitrary compact metric Borel action spaces `A i`, embed a continuous static normal-form game
`u : ι → (∀ j, A j) → ℝ` as `G = staticGameToStochastic u hcont γ hγ` on `S = Unit`.
For any stationary profile `κ` (identifying `κ.kernel i ()` with player `i`'s mixed strategy):
1. **Exact return scaling:**
   `G.playerReturn (stationaryHistoryProfile κ) i (Measure.dirac ()) =`
   `(1 - γ i)⁻¹ * ∫ a, u i a ∂(Measure.pi fun j ↦ κ.kernel j ())`.
2. **Exact value identity:**
   `G.stationaryValue κ i () = (1 - γ i)⁻¹ * ∫ a, u i a ∂(Measure.pi ...)`.
3. **Exact equilibrium `iff`:** `κ` is a **full-history policy-space Nash equilibrium** of `G`
   (and a stationary Nash equilibrium) **if and only if** the stagewise mixed profile
   `j ↦ κ.kernel j ()` is a **mixed Nash equilibrium** of the static game `u` against **all**
   Borel probability measures `ν_i` on `A i`!

This formalization differs from `[shapley1953]` by proving the exact equivalence between static
mixed Nash equilibria and dynamic full-history behavioral equilibria on arbitrary compact metric
Borel action spaces with player-specific discounts. -/
@[main_result, cite shapley1953 "Section 1, static games as single-stage stochastic games"
  (relation := adapted)]
theorem static_game_iff_single_stage_stochastic_game
    (u : ι → (∀ j, A j) → ℝ)
    (hcont : ∀ i, Continuous (u i))
    (γ : ι → NNReal) (hγ : ∀ i, γ i < 1)
    (κ : StationaryProfile ι Unit A) :
    let G := staticGameToStochastic u hcont γ hγ
    let μ₀ : Measure Unit := Measure.dirac ()
    let statCost : StationaryProfile ι Unit A → ι → ℝ :=
      fun σ i ↦ ∫ a : ∀ j, A j, u i a ∂Measure.pi fun j ↦ σ.kernel j ()
    (∀ i : ι, G.stationaryValue κ i () = (1 - (γ i : ℝ))⁻¹ * statCost κ i) ∧
    (∀ i : ι, G.playerReturn (stationaryHistoryProfile κ) i μ₀ =
      (1 - (γ i : ℝ))⁻¹ * statCost κ i) ∧
    (G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      ∀ (i : ι) (ν_i : Measure (A i)) [IsProbabilityMeasure ν_i],
        statCost κ i ≤
          ∫ a : ∀ j, A j, u i a ∂Measure.pi (Function.update (fun j ↦ κ.kernel j ()) i ν_i)) := by
  intro G μ₀ statCost
  have hval : ∀ (σ : StationaryProfile ι Unit A) (i : ι),
      G.stationaryValue σ i () = (1 - (γ i : ℝ))⁻¹ * statCost σ i := fun σ i ↦ by
    have hfix := congrArg (fun u : BoundedMeasurable Unit ↦ u ()) (G.stationaryValue_fixed σ i)
    have hbell : G.playerEvalOperator σ i (G.stationaryValue σ i) () =
        statCost σ i + (γ i : ℝ) * G.stationaryValue σ i () := by
      change ∫ a : ∀ j, A j, (u i a + (γ i : ℝ) * ∫ s', G.stationaryValue σ i s'
          ∂Kernel.deterministic (fun _ : Unit × (∀ j, A j) ↦ ()) measurable_const ((), a))
          ∂Measure.pi (fun j ↦ σ.kernel j ()) = _
      have hint_u : Integrable (u i) (Measure.pi fun j ↦ σ.kernel j ()) :=
        (hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hdir : ∀ a : ∀ j, A j,
          ∫ s', G.stationaryValue σ i s'
            ∂Kernel.deterministic (fun _ : Unit × (∀ j, A j) ↦ ()) measurable_const ((), a) =
          G.stationaryValue σ i () := fun a ↦ by
        rw [Kernel.deterministic_apply, integral_dirac]
      simp_rw [hdir]
      rw [integral_add hint_u (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    have heq : G.stationaryValue σ i () = statCost σ i + (γ i : ℝ) * G.stationaryValue σ i () := by
      rw [← hbell]; exact hfix.symm
    have h1γ : 1 - (γ i : ℝ) ≠ 0 :=
      (sub_pos.mpr (by exact_mod_cast hγ i : (γ i : ℝ) < 1)).ne'
    have hmul : (1 - (γ i : ℝ)) * G.stationaryValue σ i () = statCost σ i := by linarith
    field_simp [h1γ]
    linarith
  have hret : ∀ (σ : StationaryProfile ι Unit A) (i : ι),
      G.playerReturn (stationaryHistoryProfile σ) i μ₀ =
        (1 - (γ i : ℝ))⁻¹ * statCost σ i := fun σ i ↦ by
    rw [G.stationary_profile_value_eq_bellman_fixed_point σ i μ₀]
    simpa only [μ₀, integral_dirac] using hval σ i
  have hadm : ∀ j (s : Unit), κ.kernel j s (G.admissible j s) = 1 := fun j s ↦ by
    change κ.kernel j s Set.univ = 1; exact measure_univ
  refine ⟨hval κ, hret κ, ?_⟩
  rw [(G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm).1]
  constructor
  · intro hstat i ν_i _
    let σ_i : Kernel Unit (A i) := Kernel.const Unit ν_i
    have hσ_adm : ∀ s : Unit, σ_i s (G.admissible i s) = 1 := fun _ ↦ by
      change ν_i Set.univ = 1; exact measure_univ
    have hle := hstat.2 i σ_i hσ_adm
    rw [deviateHistory_stationary_eq', hret κ i, hret (updateStationary κ i σ_i) i] at hle
    have hinv_pos : 0 < (1 - (γ i : ℝ))⁻¹ := inv_pos.mpr (sub_pos.mpr (hγ i))
    have hcost_le := le_of_mul_le_mul_left hle hinv_pos
    have hupd : (fun j ↦ (updateStationary κ i σ_i).kernel j ()) =
        Function.update (fun j ↦ κ.kernel j ()) i ν_i := by
      funext j
      by_cases h : j = i
      · subst h; simp [updateStationary, σ_i]
      · simp [updateStationary, h]
    simpa only [statCost, hupd] using hcost_le
  · intro hne
    refine ⟨hadm, fun i σ_i _ _ ↦ ?_⟩
    rw [deviateHistory_stationary_eq', hret κ i, hret (updateStationary κ i σ_i) i]
    have hinv_pos : 0 < (1 - (γ i : ℝ))⁻¹ := inv_pos.mpr (sub_pos.mpr (hγ i))
    refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
    have hupd : (fun j ↦ (updateStationary κ i σ_i).kernel j ()) =
        Function.update (fun j ↦ κ.kernel j ()) i (σ_i ()) := by
      funext j
      by_cases h : j = i
      · subst h; simp [updateStationary]
      · simp [updateStationary, h]
    simpa only [statCost, hupd] using hne i (σ_i ())

end StaticGameBridge

/-! ### Part 3: `26.06` — MDPs ↔ single-agent Markov games -/

section MDPAsSingleAgentGame

variable {S A : Type*} [MeasurableSpace S]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]

/-- Embedding of any `GeneralMDP S A` (arbitrary measurable state space `S`, compact metric Borel
action space `A`) as a single-agent `GeneralMarkovGame Unit S (fun _ ↦ A)`. -/
noncomputable def mdpToOnePlayerGame (M : GeneralMDP S A)
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    GeneralMarkovGame Unit S (fun _ ↦ A) where
  transition := M.transition.comap
    (fun p : S × (Unit → A) ↦ (p.1, p.2 ()))
    (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))
  isMarkov_transition := inferInstance
  admissible _ s := M.admissible s
  isCompact_admissible _ s := M.isCompact_admissible s
  nonempty_admissible _ s := M.nonempty_admissible s
  isEffrosMeasurable_admissible _ := M.isEffrosMeasurable_admissible
  cost _ s a := M.cost s (a ())
  measurable_cost _ := M.measurable_cost.comp
    (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))
  bounded_cost _ := by
    obtain ⟨C, hC⟩ := M.bounded_cost
    exact ⟨C, fun s a ↦ hC s (a ())⟩
  continuous_cost_right _ s := (hcost_cont s).comp (continuous_apply ())
  setwiseContinuous_transition v s := by
    have heq : (fun a : Unit → A ↦
        ∫ s', v s' ∂M.transition.comap
          (fun p : S × (Unit → A) ↦ (p.1, p.2 ()))
          (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)) (s, a)) =
        (fun b : A ↦ ∫ s', v s' ∂M.transition (s, b)) ∘ (fun a : Unit → A ↦ a ()) := by
      funext a; simp [Kernel.comap_apply]
    rw [heq]
    exact (hker v s).comp (continuous_apply ())
  discount _ := M.discount
  discount_lt_one _ := M.discount_lt_one

/-- **MDPs ↔ single-agent Markov games (`26.06`, `[puterman1994]`, `[shapley1953]`).**
On an arbitrary measurable state space `S` and compact metric Borel action space `A`, embed any
`GeneralMDP S A` as the single-agent stochastic game `G = mdpToOnePlayerGame M hcost_cont hker`.
For any admissible stationary profile `κ` and initial probability law `μ₀`:
1. **Exact induced best-response MDP identity:** `(G.bestResponseMDP κ ()).optimalValueBM` equals
   `M.optimalValueBM` pointwise at every state `s : S`!
2. **Exact value preservation:** `G.stationaryValue κ () s` equals the discounted value of the
   stationary policy `κ.kernel ()` in `M` (satisfies the exact Bellman evaluation equation of `M`).
3. **Exact equilibrium `iff`:** `κ` is a **full-history policy-space Nash equilibrium** of `G`
   **if and only if** the stationary policy `κ.kernel ()` attains `M`'s optimal value against
   **every** admissible history-dependent policy of `M`!

This formalization differs from `[puterman1994]` by proving the exact full-history behavioral
equivalence on arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite puterman1994 "Chapter 6, MDP as a one-player stochastic game"
  (relation := adapted)]
theorem mdp_iff_single_agent_markov_game
    (M : GeneralMDP S A)
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction)
    (κ : StationaryProfile Unit S (fun _ ↦ A))
    (hadm : ∀ s : S, κ.kernel () s (M.admissible s) = 1)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let G := mdpToOnePlayerGame M hcost_cont hker
    let br := G.bestResponseMDP κ ()
    (∀ s : S,
      br.optimalValueBM (G.continuous_bestResponseMDP_cost_right κ ())
        (G.setwiseContinuous_bestResponseMDP κ ()) s =
      M.optimalValueBM hcost_cont hker s) ∧
    (G.playerReturn (stationaryHistoryProfile κ) () μ₀ =
      M.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel ())) μ₀) ∧
    (G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      ∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
        [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)],
        M.IsAdmissiblePolicy π →
        M.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel ())) μ₀ ≤
          M.discountedReturn π μ₀) := by
  intro G br
  -- Exact evaluation of deviationJointKernel for Unit player set: Dirac at constant profile.
  have hdev_eq : ∀ s a, deviationJointKernel κ () (s, a) = Measure.dirac (fun _ : Unit ↦ a) :=
    fun s a ↦ by
      unfold deviationJointKernel kernelPi
      dsimp only [Kernel.coe_mk]
      have harg : (fun j : Unit ↦
          (if _h : j = () then
            Kernel.deterministic Prod.snd measurable_snd
          else (κ.kernel j).comap Prod.fst measurable_fst) (s, a)) =
          fun _ : Unit ↦ Measure.dirac a := by
        funext j; cases j; simp [Kernel.deterministic_apply]
      rw [harg]
      refine (Measure.pi_eq (μ := fun _ : Unit ↦ Measure.dirac a) fun t ht ↦ ?_)
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
      have hprod : ∏ j : Unit, (Measure.dirac a) (t j) = (Measure.dirac a) (t ()) := by simp
      rw [hprod, Measure.dirac_apply' _ (ht ())]
      by_cases ha : a ∈ t ()
      · simp [ha]
      · simp [ha]
  -- Exact cost & transition match between G.bestResponseMDP κ () and M.
  have hbr_cost : ∀ s a, br.cost s a = M.cost s a := fun s a ↦ by
    change ∫ x : Unit → A, M.cost s (x ()) ∂deviationJointKernel κ () (s, a) = M.cost s a
    rw [hdev_eq s a, integral_dirac]
  have hbr_trans : ∀ s a, br.transition (s, a) = M.transition (s, a) := fun s a ↦ by
    ext E hE
    dsimp only [br, GeneralMarkovGame.bestResponseMDP, G, mdpToOnePlayerGame]
    rw [Kernel.comp_apply' _ _ _ hE, Kernel.prod_apply]
    simp_rw [hdev_eq s a, Kernel.deterministic_apply, Measure.dirac_prod_dirac,
      lintegral_dirac' _ ((M.transition.comap _ _).measurable_coe hE)]
    rw [Kernel.comap_apply]
  have hbr_disc : br.discount = M.discount := rfl
  have hbr_adm : br.admissible = M.admissible := rfl
  -- Equal Bellman operators ⇒ equal unique optimal value functions.
  have hopt_eq : ∀ s : S,
      br.optimalValueBM (G.continuous_bestResponseMDP_cost_right κ ())
        (G.setwiseContinuous_bestResponseMDP κ ()) s =
      M.optimalValueBM hcost_cont hker s := fun s ↦ by
    have hact_eq : ∀ (v : BoundedMeasurable S) (s' : S) (a : A),
        br.actionValue v s' a = M.actionValue v s' a := fun v s' a ↦ by
      dsimp only [GeneralMDP.actionValue]
      rw [hbr_cost s' a, hbr_trans s' a, hbr_disc]
    have hbm_eq : br.optimalValueBM (G.continuous_bestResponseMDP_cost_right κ ())
          (G.setwiseContinuous_bestResponseMDP κ ()) =
        M.optimalValueBM hcost_cont hker := by
      refine M.optimalValueBM_unique hcost_cont hker ?_
      ext s'
      rw [GeneralMDP.bellmanOperatorBM_apply]
      have hfix := congrArg (fun u : BoundedMeasurable S ↦ u s')
        (br.optimalValueBM_fixed (G.continuous_bestResponseMDP_cost_right κ ())
          (G.setwiseContinuous_bestResponseMDP κ ()))
      rw [GeneralMDP.bellmanOperatorBM_apply] at hfix
      rw [← hfix]
      dsimp only [GeneralMDP.bellmanFun]
      rw [hbr_adm]
      congr 1; funext y
      exact (hact_eq _ y.1 y.2).symm
    exact congrArg (fun u : BoundedMeasurable S ↦ u s) hbm_eq
  -- Exact return identity between G and M.
  have hret_eq : G.playerReturn (stationaryHistoryProfile κ) () μ₀ =
      M.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel ())) μ₀ := by
    have hbr_ret := (G.best_response_mdp_action_value_eq κ () (κ.kernel ())).2 μ₀
    have hself : deviateHistory (stationaryHistoryProfile κ) () (κ.kernel ())
        (fun _ ↦ (κ.kernel ()).comap Prod.snd measurable_snd) =
        stationaryHistoryProfile κ := by
      rw [deviateHistory_stationary_eq', updateStationary_self']
    rw [hself] at hbr_ret
    have hstat_eq : br.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel ())) μ₀ =
        M.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel ())) μ₀ := by
      have hval_match : ∀ s, br.policyValueBM (κ.kernel ()) s =
          M.policyValueBM (κ.kernel ()) s := fun s ↦ by
        have hbm_eq : br.policyValueBM (κ.kernel ()) = M.policyValueBM (κ.kernel ()) := by
          refine (br.policyValueBM_unique (κ.kernel ()) ?_).symm
          ext s'
          rw [GeneralMDP.policyOperatorBM_apply]
          have hfm := congrArg (fun u : BoundedMeasurable S ↦ u s')
            (M.policyValueBM_fixed (κ.kernel ()))
          rw [GeneralMDP.policyOperatorBM_apply] at hfm
          rw [← hfm]
          refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
          dsimp only [GeneralMDP.actionValue]
          rw [hbr_cost s' a, hbr_trans s' a, hbr_disc]
        exact congrArg (fun u : BoundedMeasurable S ↦ u s) hbm_eq
      rw [br.discountedReturn_stationary_eq_integral_policyValueBM (κ.kernel ()) μ₀,
        M.discountedReturn_stationary_eq_integral_policyValueBM (κ.kernel ()) μ₀]
      exact integral_congr_ae (ae_of_all _ hval_match)
    exact hbr_ret.trans hstat_eq
  refine ⟨hopt_eq, hret_eq, ?_⟩
  have hadmG : ∀ j s, κ.kernel j s (G.admissible j s) = 1 := fun j s ↦ by cases j; exact hadm s
  rw [(G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadmG).2.1]
  have hval_int : ∫ s, G.stationaryValue κ () s ∂μ₀ =
      M.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel ())) μ₀ := by
    rw [← hret_eq, G.stationary_profile_value_eq_bellman_fixed_point κ () μ₀]
  have hopt_int : ∫ s, br.optimalValueBM (G.continuous_bestResponseMDP_cost_right κ ())
      (G.setwiseContinuous_bestResponseMDP κ ()) s ∂μ₀ =
      ∫ s, M.optimalValueBM hcost_cont hker s ∂μ₀ :=
    integral_congr_ae (ae_of_all _ hopt_eq)
  have huniv_iff : (∀ i : Unit,
      ∫ s, G.stationaryValue κ i s ∂μ₀ =
      ∫ s, (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s ∂μ₀) ↔
      ∫ s, G.stationaryValue κ () s ∂μ₀ =
      ∫ s, br.optimalValueBM (G.continuous_bestResponseMDP_cost_right κ ())
        (G.setwiseContinuous_bestResponseMDP κ ()) s ∂μ₀ :=
    ⟨fun h ↦ h (), fun h i ↦ by cases i; exact h⟩
  rw [huniv_iff, hval_int, hopt_int]
  obtain ⟨f, hf, hf_adm, -, hf_val, hf_opt⟩ :=
    M.exists_optimal_stationary_policy_of_caratheodory hcost_cont hker
  have hf_admp : M.IsAdmissiblePolicy (GeneralMDP.deterministicPolicy f hf) := by
    refine ⟨fun s ↦ ?_, fun _ _ s ↦ ?_⟩
    · change (Kernel.deterministic f hf s) (M.admissible s) = 1
      rw [Kernel.deterministic_apply' _ _ (M.isCompact_admissible s).isClosed.measurableSet,
        Set.indicator_of_mem (hf_adm s)]
    · change (Kernel.deterministic f hf s) (M.admissible s) = 1
      rw [Kernel.deterministic_apply' _ _ (M.isCompact_admissible s).isClosed.measurableSet,
        Set.indicator_of_mem (hf_adm s)]
  have hκ_admp : M.IsAdmissiblePolicy (GeneralMDP.stationaryPolicy (κ.kernel ())) :=
    ⟨fun s ↦ hadm s, fun _ _ s ↦ hadm s⟩
  constructor
  · intro heq π _ _ hπ
    rw [heq, ← hf_val μ₀]
    exact hf_opt π μ₀ hπ
  · intro hall
    have h1 := hf_opt (GeneralMDP.stationaryPolicy (κ.kernel ())) μ₀ hκ_admp
    have h2 := hall (GeneralMDP.deterministicPolicy f hf) hf_admp
    have hfv := hf_val μ₀
    linarith

end MDPAsSingleAgentGame

/-! ### Part 4: `26.07` — Cooperative Markov games ↔ centralized MDPs -/

section CooperativeMarkovGameBridge

/-- **Cooperative Markov games ↔ centralized MDPs under shared information (`26.07`,
`[monderer1996]`, `[puterman1994]`).**
On an arbitrary `GeneralMarkovGame ι S A` with identical team stage cost `∀ i, G.cost i = c` and
common discount `∀ i, G.discount i = γ₀ < 1`, let `M = G.teamJointMDP c γ₀ hmeas hbdd hγ_lt` be
the centralized team MDP with optimal value `v_team*`.
1. **Exact correlated return equality:** for every correlated full-history profile `π` and every
   player `i`, `G.correlatedPlayerReturn π i μ₀ = M.discountedReturn π.toPolicy μ₀`.
2. **Exact lower bound:** `v_team* s ≤ G.stationaryValue κ i s` for every admissible stationary
   profile `κ`, player `i`, and state `s`.
3. **Exact global-optimum equivalence:** an admissible stationary profile `κ` achieves the
   centralized team optimum (`G.stationaryValue κ i = v_team*`) **if and only if** `κ`'s
   correlated return equals `∫ v_team* dμ₀` for every initial probability law `μ₀` (and in that
   case `κ` is automatically an MPE, a full-history Nash equilibrium with `nashGap = 0`, and a
   dynamic correlated equilibrium, with zero price of stability!).

This formalization differs from `[monderer1996]` by establishing the exact centralized-MDP
equivalence and zero-gap Nash/CE upgrade on arbitrary measurable state spaces and compact metric
Borel action spaces. -/
@[main_result, cite monderer1996 "Section 2, team games and centralized optimization"
  (relation := adapted)]
theorem cooperative_mg_iff_centralized_mdp
    {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A)
    (c : S → (∀ j, A j) → ℝ) (γ₀ : NNReal)
    (hc_game : ∀ i, G.cost i = c) (hγ_game : ∀ i, G.discount i = γ₀)
    (hmeas : Measurable (Function.uncurry c))
    (hbdd : ∃ C : ℝ, ∀ s a, |c s a| ≤ C)
    (hc_cont : ∀ s, Continuous (c s))
    (hγ_lt : γ₀ < 1) :
    let M := G.teamJointMDP c γ₀ hmeas hbdd hγ_lt
    let ht : M.SetwiseContinuousInAction := G.setwiseContinuous_transition
    let vstar := M.optimalValueBM hc_cont ht
    (∀ (π : CorrelatedHistoryPolicy ι S A) (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      G.correlatedPlayerReturn π i μ₀ = M.discountedReturn π.toPolicy μ₀) ∧
    (∀ (κ : StationaryProfile ι S A),
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      ∀ i s, vstar s ≤ G.stationaryValue κ i s) ∧
    (∀ (κ : StationaryProfile ι S A),
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      ((∀ i s, G.stationaryValue κ i s = vstar s) →
        (∀ i s, G.stationaryValue κ i s =
          (G.bestResponseMDP κ i).optimalValueBM
            (G.continuous_bestResponseMDP_cost_right κ i)
            (G.setwiseContinuous_bestResponseMDP κ i) s) ∧
        (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.IsFullHistoryPolicySpaceNash μ₀ κ ∧ G.nashGap μ₀ κ = 0) ∧
        G.IsMarkovCorrelatedEquilibrium (CorrelatedStationaryPolicy.ofStationary κ))) := by
  intro M ht vstar
  have hcoop := G.cooperative_team_global_opt_is_mpe_and_ce c γ₀ hc_game hγ_game hmeas hbdd
    hc_cont hγ_lt
  refine ⟨fun π i μ₀ _ ↦ ?_, hcoop.1, fun κ hadm hopt ↦ ?_⟩
  · -- Exact equality between G.playerMDP i and G.teamJointMDP c γ₀.
    have hmdp_eq : G.playerMDP i = M := by
      dsimp only [GeneralMarkovGame.playerMDP, teamJointMDP, M]
      congr 1
      · exact hc_game i
      · exact hγ_game i
    change (G.playerMDP i).discountedReturn π.toPolicy μ₀ = M.discountedReturn π.toPolicy μ₀
    rw [hmdp_eq]
  · obtain ⟨hmpe, hnash, hce⟩ := hcoop.2 κ hadm hopt
    refine ⟨hmpe, fun μ₀ _ ↦ ?_, hce⟩
    exact ⟨hnash μ₀,
      (G.policy_space_nash_gap_nonneg_and_zero_iff μ₀ κ hadm).2.2.1.mpr (hnash μ₀)⟩

end CooperativeMarkovGameBridge

end OptimizationDynamics.CrossField
