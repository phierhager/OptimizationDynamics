/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneral
public import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.Meta.Provenance

/-!
# Cost and Reward Sign-Convention Unification (`27.05`)

Functorial cost-to-reward sign-negation bridge across all four optimization paradigms in the
repository, without duplicating any underlying model definition:

1. **General measurable discounted MDPs (`GeneralMDP`)**:
   - `GeneralMDP.negate`: negates stage cost while keeping transitions, admissible sets, and
     discount fixed; exact involution (`mdp_negate_involution`).
   - `mdp_discounted_return_negate`: `M.negate.discountedReturn π μ = -M.discountedReturn π μ` for
     every full-history randomized policy `π` and initial measure `μ`.
   - `mdp_bellman_min_eq_neg_max`: exact min-cost ↔ max-reward Bellman optimality duality.
   - `mdp_optimal_policy_cost_iff_reward`: minimizing expected discounted cost in `M` is equivalent
     to maximizing expected discounted reward in `M.negate`.
2. **Normal-form games (`Game`)**:
   - `game_nash_cost_iff_utility`: `x` is a Nash equilibrium of `G` iff `x` maximizes utilities
     `u i x = -G.loss i x`.
3. **General measurable-state compact-metric zero-sum stochastic games (`GeneralZeroSumGame`)**:
   - `GeneralZeroSumGame.flip`: swaps players `(A, B) ↦ (B, A)` and negates stage costs.
   - `zero_sum_shapley_flip_eq_neg`: `G.flip.shapleyOperator (-v) = -(G.shapleyOperator v)`.
   - `zero_sum_value_flip_eq_neg`: `G.flip.value = -G.value` (exact min-max ↔ max-min involution).
4. **Continuous-time Carathéodory optimal control (`OptimalControl`)**:
   - `optimal_control_bolza_negate` & `optimal_control_min_iff_max_reward`: exact cost-minimization
     ↔ reward-maximization duality for `bolzaCost` and `reducedBolzaCost`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace OptimizationDynamics.Unification

section MDPBridge

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]

/-- Negate the stage cost of a general measurable discounted MDP to switch between cost
minimization and reward maximization. -/
def mdpNegate (M : GeneralMDP S A) : GeneralMDP S A where
  toControlledMarkovProcess := M.toControlledMarkovProcess
  admissible := M.admissible
  nonempty_admissible := M.nonempty_admissible
  isCompact_admissible := M.isCompact_admissible
  isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
  cost s a := -M.cost s a
  measurable_cost := M.measurable_cost.neg
  bounded_cost := by
    obtain ⟨C, hC⟩ := M.bounded_cost
    exact ⟨C, fun s a ↦ by simpa only [abs_neg] using hC s a⟩
  discount := M.discount
  discount_lt_one := M.discount_lt_one

/-- Negating stage costs twice recovers the exact original `GeneralMDP` (`[puterman1994]`).
This statement differs from `[puterman1994]` by expressing cost-reward duality as a strict
involution on arbitrary measurable-state `GeneralMDP` structures. -/
@[main_result, cite puterman1994 "Section 6.1, cost-reward sign convention" (relation := adapted)]
theorem mdp_negate_involution (M : GeneralMDP S A) :
    mdpNegate (mdpNegate M) = M := by
  cases M
  simp [mdpNegate]

/-- Expected discounted return negates identically under `mdpNegate` for every full-history
randomized policy `π` and initial measure `μ` (`[puterman1994]`).
This statement differs from `[puterman1994]` by lifting sign duality to full-history
Ionescu–Tulcea trajectory returns on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Section 6.1, discounted return sign duality"
  (relation := adapted)]
theorem mdp_discounted_return_negate (M : GeneralMDP S A)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) :
    (mdpNegate M).discountedReturn π μ = -M.discountedReturn π μ := by
  dsimp only [GeneralMDP.discountedReturn, GeneralMDP.stageCost]
  have hterm : ∀ n : ℕ,
      ((mdpNegate M).discount : ℝ) ^ n *
        (∫ ω, (mdpNegate M).cost (ω n).1 (ω n).2
          ∂(mdpNegate M).stateActionTrajectoryMeasure π μ) =
      -((M.discount : ℝ) ^ n *
        (∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ)) := fun n ↦ by
    change (M.discount : ℝ) ^ n *
        (∫ ω, -M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ) = _
    rw [integral_neg, mul_neg]
  simp_rw [hterm, tsum_neg]

/-- Exact Bellman optimality min-cost ↔ max-reward duality on arbitrary measurable state spaces
(`[puterman1994]`).
This statement differs from `[puterman1994]` by proving the pointwise `sInf`–`sSup` involution
directly on `GeneralMDP.bellmanFun` with state-dependent compact action sets. -/
@[main_result, cite puterman1994 "Theorem 6.2.5, Bellman min-max sign duality"
  (relation := adapted)]
theorem mdp_bellman_min_eq_neg_max (M : GeneralMDP S A) (v : S → ℝ) (s : S) :
    M.bellmanFun v s = -⨆ a : M.admissible s, (mdpNegate M).actionValue (-v) s a.1 := by
  dsimp only [GeneralMDP.bellmanFun]
  have hact : ∀ a : A, (mdpNegate M).actionValue (-v) s a = -M.actionValue v s a := fun a ↦ by
    change -M.cost s a + (M.discount : ℝ) * ∫ s', -v s' ∂M.transition (s, a) =
      -(M.cost s a + (M.discount : ℝ) * ∫ s', v s' ∂M.transition (s, a))
    rw [integral_neg]; ring
  simp_rw [hact]
  have hset : ((fun a ↦ M.actionValue v s a) '' M.admissible s) =
      -(((fun a : M.admissible s ↦ -M.actionValue v s a.1) '' Set.univ)) := by
    ext r; simp [Set.mem_neg]
  change sInf ((fun a ↦ M.actionValue v s a) '' M.admissible s) = _
  rw [hset, Real.sInf_neg]
  congr 1
  rw [sSup_image']
  exact congrArg sSup (by ext r; simp)

/-- A policy minimizes expected discounted cost in `M` iff it maximizes expected discounted reward
in `mdpNegate M` (`[puterman1994]`).
This statement differs from `[puterman1994]` by quantifying over all admissible full-history
randomized `StateActionPolicy` policies on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Section 6.2, optimal policy sign equivalence"
  (relation := adapted)]
theorem mdp_optimal_policy_cost_iff_reward (M : GeneralMDP S A)
    (μ : Measure S)
    (πStar : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (πStar.continuation n)] :
    (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
        [∀ n, IsMarkovKernel (π.continuation n)],
      M.IsAdmissiblePolicy π → M.discountedReturn πStar μ ≤ M.discountedReturn π μ) ↔
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
        [∀ n, IsMarkovKernel (π.continuation n)],
      (mdpNegate M).IsAdmissiblePolicy π →
        (mdpNegate M).discountedReturn π μ ≤ (mdpNegate M).discountedReturn πStar μ) := by
  have hadm : ∀ π, (mdpNegate M).IsAdmissiblePolicy π ↔ M.IsAdmissiblePolicy π := fun _ ↦ Iff.rfl
  constructor
  · intro h π _ hπ
    rw [mdp_discounted_return_negate, mdp_discounted_return_negate]
    exact neg_le_neg (h π ((hadm π).mp hπ))
  · intro h π _ hπ
    have := h π ((hadm π).mpr hπ)
    rw [mdp_discounted_return_negate, mdp_discounted_return_negate] at this
    linarith

end MDPBridge

section NormalFormGameBridge

/-- Nash equilibria of a utility-maximization game coincide identically with Nash equilibria of
its negated-loss representation `Game.ofUtility` (`[puterman1994]`).
This statement differs from `[puterman1994]` by linking `Game.ofUtility` directly to
`Game.IsNashEquilibrium` on arbitrary player and strategy types. -/
@[main_result, cite puterman1994 "Section 1.2, loss and utility convention" (relation := adapted)]
theorem game_nash_cost_iff_utility {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (strategies : ∀ i, Set (E i)) (u : ι → (∀ j, E j) → ℝ) (x : ∀ i, E i) :
    (Game.ofUtility strategies u).IsNashEquilibrium x ↔
      x ∈ Set.univ.pi strategies ∧
        ∀ i, ∀ y ∈ strategies i, u i (Game.deviate x i y) ≤ u i x := by
  unfold Game.IsNashEquilibrium Game.ofUtility Game.profiles
  simp only [neg_le_neg_iff]

end NormalFormGameBridge

section ZeroSumBridge

variable {S A B : Type*} [MeasurableSpace S]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]

/-- Swap the two players and negate stage costs of a general measurable-state compact-metric
zero-sum stochastic game (`(A, B, c) ↦ (B, A, -c)`). -/
noncomputable def zeroSumFlip (G : GeneralZeroSumGame S A B) : GeneralZeroSumGame S B A :=
  GeneralZeroSumGame.ofCompact
    { transition := G.jointModel.transition.comp
        (Kernel.deterministic (fun sba : S × (B × A) ↦ (sba.1, (sba.2.2, sba.2.1)))
          (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)))
      isMarkov_transition := by infer_instance }
    (fun s ba ↦ -G.jointModel.cost s (ba.2, ba.1))
    ((G.jointModel.measurable_cost.comp
      (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))).neg)
    (by
      obtain ⟨C, hC⟩ := G.jointModel.bounded_cost
      exact ⟨C, fun s ba ↦ by simpa only [abs_neg] using hC s (ba.2, ba.1)⟩)
    (fun s ↦ (G.continuous_cost_right s).comp continuous_swap |>.neg)
    (fun v s ↦ by
      have h := G.setwiseContinuous_transition v s
      refine (h.comp continuous_swap).congr fun ba ↦ ?_
      change (∫ s', v s' ∂G.jointModel.transition (s, (ba.2, ba.1))) = _
      congr 1
      ext E hE
      rw [Kernel.comp_apply' _ _ _ hE, Kernel.deterministic_apply,
        lintegral_dirac' _ (G.jointModel.transition.measurable_coe hE)])
    G.jointModel.discount
    G.jointModel.discount_lt_one

/-- Exact sign-and-player-swap symmetry of `mixedPayoff` under `zeroSumFlip`. -/
theorem zero_sum_mixed_payoff_flip (G : GeneralZeroSumGame S A B)
    (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    (zeroSumFlip G).mixedPayoff (-v) s ν μ = -G.mixedPayoff v s μ ν := by
  have hact : ∀ (a : A) (b : B),
      (zeroSumFlip G).jointModel.actionValue (-v) s (b, a) =
        -G.jointModel.actionValue v s (a, b) := fun a b ↦ by
    have hker : (zeroSumFlip G).jointModel.transition (s, (b, a)) =
        G.jointModel.transition (s, (a, b)) := by
      ext E hE
      change (G.jointModel.transition.comp _ (s, (b, a))) E = _
      rw [Kernel.comp_apply' _ _ _ hE, Kernel.deterministic_apply,
        lintegral_dirac' _ (G.jointModel.transition.measurable_coe hE)]
    change -G.jointModel.cost s (a, b) +
        (G.jointModel.discount : ℝ) *
          (∫ s', -v s' ∂(zeroSumFlip G).jointModel.transition (s, (b, a))) =
      -(G.jointModel.cost s (a, b) +
        (G.jointModel.discount : ℝ) * ∫ s', v s' ∂G.jointModel.transition (s, (a, b)))
    rw [hker, integral_neg]; ring
  dsimp only [GeneralZeroSumGame.mixedPayoff]
  have hcoer : ⇑(-v) = -⇑v := rfl
  rw [hcoer]
  have h1 : (∫ b, (∫ a, (zeroSumFlip G).jointModel.actionValue (-⇑v) s (b, a) ∂(μ : Measure A))
      ∂(ν : Measure B)) =
      -(∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) ∂(ν : Measure B)) := by
    have hinner : ∀ b, (∫ a, (zeroSumFlip G).jointModel.actionValue (-⇑v) s (b, a) ∂(μ : Measure A))
        = -(∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) := fun b ↦ by
      have hswap : (fun a ↦ (zeroSumFlip G).jointModel.actionValue (-⇑v) s (b, a)) =
          fun a ↦ -G.jointModel.actionValue v s (a, b) := funext fun a ↦ hact a b
      rw [hswap, integral_neg]
    simp_rw [hinner]; exact integral_neg _
  rw [h1]
  exact congrArg Neg.neg (G.mixedPayoff_eq_swap v s μ ν).symm

/-- Exact min-max ↔ max-min involution of the measurable Shapley operator under `zeroSumFlip`
(`[shapley1953]`, `[maitra1996]`).
This statement differs from `[shapley1953]` by proving the pointwise operator involution directly
on `GeneralZeroSumGame.shapleyOperator` over arbitrary measurable state spaces and compact metric
action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, zero-sum stochastic game duality" (relation := adapted)]
theorem zero_sum_shapley_flip_eq_neg (G : GeneralZeroSumGame S A B)
    (v : BoundedMeasurable S) :
    (zeroSumFlip G).shapleyOperator (-v) = -(G.shapleyOperator v) := by
  ext s
  obtain ⟨μ, ν, hsad⟩ := G.exists_one_stage_saddle v s
  have hsad_flip : IsSaddlePointOn Set.univ Set.univ
      ((zeroSumFlip G).mixedPayoff (-v) s) ν μ := by
    intro ν' _ μ' _
    rw [zero_sum_mixed_payoff_flip, zero_sum_mixed_payoff_flip]
    have h1 := hsad μ (Set.mem_univ μ) ν' (Set.mem_univ ν')
    have h2 := hsad μ' (Set.mem_univ μ') ν (Set.mem_univ ν)
    linarith
  change (zeroSumFlip G).shapleyFun (-v) s = -(G.shapleyFun v s)
  rw [(zeroSumFlip G).shapleyFun_eq_of_saddle (-v) s hsad_flip,
    G.shapleyFun_eq_of_saddle v s hsad, zero_sum_mixed_payoff_flip]

/-- Exact min-max ↔ max-min value involution for general measurable-state compact-metric zero-sum
stochastic games (`(zeroSumFlip G).value = -G.value`, `[shapley1953]`, `[maitra1996]`).
This statement differs from `[maitra1996]` by deriving exact value negation directly from
uniqueness of the `GeneralZeroSumGame.shapleyOperator` fixed point. -/
@[main_result, cite shapley1953 "Theorem 1, zero-sum stochastic game value symmetry"
  (relation := adapted)]
theorem zero_sum_value_flip_eq_neg (G : GeneralZeroSumGame S A B) :
    (zeroSumFlip G).value = -G.value := by
  symm
  refine (zeroSumFlip G).value_unique ?_
  rw [zero_sum_shapley_flip_eq_neg, G.value_fixed]

end ZeroSumBridge

section OptimalControlBridge

/-- Exact sign negation of finite-horizon Bolza costs into Bolza rewards (`[bardi1997]`).
This statement differs from `[bardi1997]` by expressing sign duality directly on
`OptimalControl.bolzaCost` for arbitrary real normed state spaces. -/
@[main_result, cite bardi1997 "Chapter III, cost and payoff sign convention" (relation := adapted),
  nolint unusedArguments]
theorem optimal_control_bolza_negate {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → E → U → ℝ) (Φ : E → ℝ) (a b : ℝ)
    (x : ℝ → E) (u : ℝ → U) :
    OptimalControl.bolzaCost (fun t x u ↦ -L t x u) (fun x ↦ -Φ x) a b x u =
      -OptimalControl.bolzaCost L Φ a b x u := by
  dsimp only [OptimalControl.bolzaCost]
  rw [intervalIntegral.integral_neg]; ring

/-- Minimizing reduced Bolza cost is equivalent to maximizing negated reduced Bolza reward
across all admissible open-loop controls (`[bardi1997]`).
This statement differs from `[bardi1997]` by establishing the exact equivalence over
`OptimalControl.IsOpenLoopAdmissible` controls on complete real Banach spaces. -/
@[main_result, cite bardi1997 "Chapter III, optimal control cost-reward equivalence"
  (relation := adapted)]
theorem optimal_control_min_iff_max_reward {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace U]
    (C : OptimalControl.ControlledCaratheodorySystem E U)
    (L : ℝ → E → U → ℝ) (Φ : E → ℝ) (x₀ : E)
    {uStar : ℝ → U} (huStar : OptimalControl.IsOpenLoopAdmissible C.admissible C.a C.b uStar) :
    (∀ u (hu : OptimalControl.IsOpenLoopAdmissible C.admissible C.a C.b u),
      OptimalControl.reducedBolzaCost C L Φ x₀ huStar ≤
        OptimalControl.reducedBolzaCost C L Φ x₀ hu) ↔
    (∀ u (hu : OptimalControl.IsOpenLoopAdmissible C.admissible C.a C.b u),
      OptimalControl.reducedBolzaCost C (fun t x u ↦ -L t x u) (fun x ↦ -Φ x) x₀ hu ≤
        OptimalControl.reducedBolzaCost C (fun t x u ↦ -L t x u) (fun x ↦ -Φ x) x₀ huStar) := by
  have hneg : ∀ u (hu : OptimalControl.IsOpenLoopAdmissible C.admissible C.a C.b u),
      OptimalControl.reducedBolzaCost C (fun t x u ↦ -L t x u) (fun x ↦ -Φ x) x₀ hu =
        -OptimalControl.reducedBolzaCost C L Φ x₀ hu := fun u hu ↦
    optimal_control_bolza_negate L Φ C.a C.b (C.state x₀ hu) u
  constructor
  · intro h u hu; rw [hneg, hneg]; exact neg_le_neg (h u hu)
  · intro h u hu; have := h u hu; rw [hneg, hneg] at this; linarith

end OptimalControlBridge

end OptimizationDynamics.Unification
