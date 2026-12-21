/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.FiniteHorizon
public import OptimizationDynamics.OptimalControl.OpenLoop
public import OptimizationDynamics.Convergence.RL.PolicyMirrorDescent
public import OptimizationDynamics.Geometry.Simplex.Fisher
import OptimizationDynamics.Convergence.MARL.PolicySpaceMirrorDescent
import OptimizationDynamics.Convergence.RL.NaturalPolicyGradient

/-!
# Optimal Control, Policy Mirror Descent, and Fisher Geometry Bridges (`26.09`, `26.13`, `26.14`)

Genuine cross-field equivalences and unification theorems directly composing existing repository
libraries without duplicating underlying models:

* **`26.09` — Optimal control ↔ trajectory-space optimization:**
  1. `finite_horizon_control_eq_trajectory_opt`: exact `IsLeast` equality between closed-loop
     feedback dynamic programming (`FiniteHorizonControl.value`) and open-loop trajectory-space
     optimization over feasible state–action rollouts `(x, u)`.
  2. `finite_horizon_optimal_feedback_matches_trajectory_min`: bidirectional bridge showing that
     `optimalFeedback` rolls out to a global trajectory minimizer and every optimal trajectory
     attains `C.value` and satisfies Bellman optimality at every stage.
  3. `continuous_control_eq_reduced_trajectory_opt`: on arbitrary complete real Banach spaces `E`,
     exact equivalence between optimizing `reducedBolzaCost` over admissible open-loop controls
     and optimizing `bolzaCost` over the feasible state–control trajectory manifold.

* **`26.13` — Policy mirror descent ↔ Bregman proximal methods:**
  4. `pmd_step_iff_bregman_proximal_subproblem`: exact `iff` proving `IsPMDStep D η adv π π'` is
     equivalent at every state `s ∈ S` to `π'.prob s` minimizing the Bregman proximal objective
     `p ↦ η * ∑ a, p a * adv s a + D.div p (π.prob s)` over `Δ(A)` for any differentiable/convex
     `SimplexBregman A` whose optimality condition matches the Bregman three-point inequality.
  5. `pmd_kl_step_eq_softmax_proximal_min`: exact unification of `klSimplexBregman`, `IsPMDStep`,
     `mirrorStep`, and the unique entropy-regularized Bregman proximal minimizer on `Δ(A)`.
  6. `pmd_bregman_proximal_descent_and_improvement`: connects the pointwise Bregman proximal
     subproblem directly to `GeneralMDP.pmd_monotone_policy_improvement` on arbitrary `S`.

* **`26.14` — Natural policy gradient ↔ Fisher geometry:**
  7. `npg_fisher_natural_gradient_iff_replicator`: exact `iff` proving `v = replicator p (-adv)`
     iff `v ∈ simplexTangent A` solves the Fisher–Rao metric equation
     `simplexFisher p v u = ∑ a, (-adv a) * u a` for all `u ∈ simplexTangent A`.
  8. `npg_trust_region_eq_kl_second_order_step`: bridges Kakade's Fisher trust-region steepest
     descent (`RL.npg_fisher_steepest_descent`) on arbitrary real inner-product spaces `Θ` to
     exact uniqueness and the simplex Fisher quadratic form.
  9. `npg_continuous_flow_is_fisher_replicator`: bridges `RL.npg_exact_softmax_is_mirror_descent`
     and `softmax_hasReplicatorVelocity` into the equivalence between score-space NPG flow and
     Fisher–Rao steepest-descent replicator flow on `positiveSimplex A`.

## References

* [bellman1957] for finite-horizon dynamic programming and principle of optimality.
* [yongzhou1999] for continuous-time Bolza optimal control and trajectory formulations.
* [xiao2022] and [beck2003] for policy mirror descent and Bregman proximal updates.
* [amari1998], [kakade2001], and [mertikopoulos2016] for Fisher natural gradient geometry.
-/

@[expose] public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace OptimizationDynamics.Unification

open OptimizationDynamics.GeneralMDP
open OptimizationDynamics.OptimalControl
open OptimizationDynamics.RL
open OptimizationDynamics.MARL

/-! ### `26.09`: Optimal control ↔ trajectory-space optimization -/

section ControlTrajectoryBridge

variable {S : Type*} {A : S → Type*}

/-- A feasible finite-horizon open-loop trajectory `(x, u)` starting at `(t, s)` for
`C : FiniteHorizonControl S A`. -/
@[nolint provenance]
def IsFeasibleTrajectory (C : FiniteHorizonControl S A) (n t : ℕ) (s : S)
    (x : Fin (n + 1) → S) (u : (k : Fin n) → A (x k.castSucc)) : Prop :=
  x 0 = s ∧ ∀ k : Fin n, x k.succ = C.nextState (t + k.val) (x k.castSucc) (u k)

/-- Total Bolza cost along a finite-horizon open-loop trajectory `(x, u)`. -/
def trajectoryCost (C : FiniteHorizonControl S A) (n t : ℕ)
    (x : Fin (n + 1) → S) (u : (k : Fin n) → A (x k.castSucc)) : ℝ :=
  (∑ k : Fin n, C.runningCost (t + k.val) (x k.castSucc) (u k)) + C.terminalCost (x (Fin.last n))

/-- Recursive state rollout induced by a feedback policy `π`. -/
def rolloutState (C : FiniteHorizonControl S A)
    (π : FiniteHorizonControl.Feedback (S := S) (A := A))
    (n t : ℕ) (s : S) : Fin (n + 1) → S :=
  fun k ↦ Nat.rec (motive := fun _ ↦ S) s
    (fun j sj ↦ C.nextState (t + j) sj (π (n - j) (t + j) sj)) k.val

/-- Action sequence induced by a feedback policy `π` along `rolloutState`. -/
def rolloutAction (C : FiniteHorizonControl S A)
    (π : FiniteHorizonControl.Feedback (S := S) (A := A))
    (n t : ℕ) (s : S) : (k : Fin n) → A (rolloutState C π n t s k.castSucc) :=
  fun k ↦ π (n - k.val) (t + k.val) (rolloutState C π n t s k.castSucc)

private lemma rolloutState_isFeasible (C : FiniteHorizonControl S A)
    (π : FiniteHorizonControl.Feedback (S := S) (A := A)) (n t : ℕ) (s : S) :
    IsFeasibleTrajectory C n t s (rolloutState C π n t s) (rolloutAction C π n t s) :=
  ⟨rfl, fun _ ↦ rfl⟩

private lemma trajectoryCost_rollout_eq_feedbackCost (C : FiniteHorizonControl S A)
    (π : FiniteHorizonControl.Feedback (S := S) (A := A)) (n t : ℕ) (s : S) :
    trajectoryCost C n t (rolloutState C π n t s) (rolloutAction C π n t s) =
      C.feedbackCost π n t s := by
  induction n generalizing t s with
  | zero =>
    simp [trajectoryCost, rolloutState, FiniteHorizonControl.feedbackCost]
  | succ n ih =>
    dsimp only [trajectoryCost, FiniteHorizonControl.feedbackCost]
    rw [Fin.sum_univ_succ]
    have hhead : C.runningCost (t + (0 : Fin (n + 1)).val)
        (rolloutState C π (n + 1) t s (0 : Fin (n + 1)).castSucc)
        (rolloutAction C π (n + 1) t s 0) = C.runningCost t s (π (n + 1) t s) := by
      simp [rolloutState, rolloutAction]
    let s₁ := C.nextState t s (π (n + 1) t s)
    have hstate_tail : ∀ (j : ℕ) (hj : j ≤ n),
        rolloutState C π (n + 1) t s ⟨j + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ =
          rolloutState C π n (t + 1) s₁ ⟨j, Nat.lt_succ_of_le hj⟩ := by
      intro j hj
      induction j with
      | zero => simp [rolloutState, s₁]
      | succ j ihj =>
        have hprev := ihj (Nat.le_of_succ_le hj)
        have hsub : n + 1 - (j + 1) = n - j := by omega
        have hadd : t + (j + 1) = t + 1 + j := by omega
        have hj1 : j + 1 < n + 1 + 1 := by omega
        have hj0 : j < n + 1 := by omega
        change C.nextState (t + (j + 1))
            (rolloutState C π (n + 1) t s ⟨j + 1, hj1⟩)
            (π (n + 1 - (j + 1)) (t + (j + 1)) (rolloutState C π (n + 1) t s ⟨j + 1, hj1⟩)) =
          C.nextState (t + 1 + j) (rolloutState C π n (t + 1) s₁ ⟨j, hj0⟩)
            (π (n - j) (t + 1 + j) (rolloutState C π n (t + 1) s₁ ⟨j, hj0⟩))
        simp only [hsub, hadd]
        exact congrArg (fun x ↦ C.nextState (t + 1 + j) x (π (n - j) (t + 1 + j) x)) hprev
    have hterm : C.terminalCost (rolloutState C π (n + 1) t s (Fin.last (n + 1))) =
        C.terminalCost (rolloutState C π n (t + 1) s₁ (Fin.last n)) := by
      congr 1; exact hstate_tail n le_rfl
    have hsum_tail :
        (∑ k : Fin n, C.runningCost (t + k.succ.val)
            (rolloutState C π (n + 1) t s k.succ.castSucc)
            (rolloutAction C π (n + 1) t s k.succ)) =
        ∑ k : Fin n, C.runningCost (t + 1 + k.val)
            (rolloutState C π n (t + 1) s₁ k.castSucc)
            (rolloutAction C π n (t + 1) s₁ k) := by
      refine sum_congr rfl fun k _ ↦ ?_
      have hk := hstate_tail k.val k.isLt.le
      have hsub : n + 1 - (k.val + 1) = n - k.val := by omega
      have hadd : t + (k.val + 1) = t + 1 + k.val := by omega
      dsimp only [rolloutAction, Fin.val_succ]
      simp only [hsub, hadd]
      have : ∀ (x₁ x₂ : S) (heq : x₁ = x₂) (m r : ℕ),
          C.runningCost r x₁ (π m r x₁) = C.runningCost r x₂ (π m r x₂) := by
        rintro x₁ _ rfl _ _; rfl
      exact this _ _ hk _ _
    rw [hhead, hsum_tail, hterm, add_assoc]
    exact congrArg (C.runningCost t s (π (n + 1) t s) + ·) (ih (t + 1) s₁)

private lemma value_le_trajectoryCost [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (C : FiniteHorizonControl S A) (n t : ℕ) (s : S)
    (x : Fin (n + 1) → S) (u : (k : Fin n) → A (x k.castSucc))
    (hfeas : IsFeasibleTrajectory C n t s x u) :
    C.value n t s ≤ trajectoryCost C n t x u := by
  induction n generalizing t s with
  | zero =>
    have hx0 : x 0 = s := hfeas.1
    simp [trajectoryCost, FiniteHorizonControl.value, Fin.last, hx0]
  | succ n ih =>
    rcases hfeas with ⟨rfl, hdyn⟩
    let x' : Fin (n + 1) → S := fun k ↦ x k.succ
    let u' : (k : Fin n) → A (x' k.castSucc) := fun k ↦ u k.succ
    have hfeas' : IsFeasibleTrajectory C n (t + 1) (C.nextState t (x 0) (u 0)) x' u' := by
      refine ⟨?_, fun k ↦ ?_⟩
      · simpa [x'] using hdyn 0
      · have hk := hdyn k.succ
        have hadd : t + (k.val + 1) = t + 1 + k.val := by omega
        simpa [x', u', hadd] using hk
    have htail := ih (t + 1) (C.nextState t (x 0) (u 0)) x' u' hfeas'
    have hstep := C.value_le_step n t (x 0) (u 0)
    have hsplit : trajectoryCost C (n + 1) t x u =
        C.runningCost t (x 0) (u 0) + trajectoryCost C n (t + 1) x' u' := by
      dsimp only [trajectoryCost, x', u']
      rw [Fin.sum_univ_succ, add_assoc]
      have hsum :
          (∑ k : Fin n, C.runningCost (t + k.succ.val) (x k.succ.castSucc) (u k.succ)) =
            ∑ k : Fin n, C.runningCost (t + 1 + k.val) (x k.castSucc.succ) (u k.succ) :=
        sum_congr rfl fun k _ ↦ by
          have hadd : t + k.succ.val = t + 1 + k.val := by dsimp; omega
          rw [hadd]; rfl
      rw [hsum]
      rfl
    rw [hsplit]
    exact hstep.trans (add_le_add_right htail _)

/-- **Optimal control equals trajectory-space optimization (`26.09`).** For any discrete-time
control problem `C : FiniteHorizonControl S A` on an arbitrary state space `S` with finite nonempty
action spaces `A s`, the attained minimum over closed-loop feedback policies equals the attained
minimum over all feasible open-loop state–action trajectories `(x, u)` — both equal `C.value n t s`.

Adapted from [bellman1957], Chapter III: differs from the source by proving exact equality of the
`IsLeast` feedback-value set and the open-loop trajectory-cost set. -/
@[main_result, cite bellman1957 "Chapter III, equivalence of DP and trajectory optimization"
  (relation := adapted)]
theorem finite_horizon_control_eq_trajectory_opt [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (C : FiniteHorizonControl S A) (n t : ℕ) (s : S) :
    IsLeast {r | ∃ π : FiniteHorizonControl.Feedback (S := S) (A := A), C.feedbackCost π n t s = r}
      (C.value n t s) ∧
    IsLeast {r | ∃ (x : Fin (n + 1) → S) (u : (k : Fin n) → A (x k.castSucc)),
        IsFeasibleTrajectory C n t s x u ∧ trajectoryCost C n t x u = r}
      (C.value n t s) := by
  refine ⟨C.value_isLeast n t s, ?_, ?_⟩
  · exact ⟨rolloutState C C.optimalFeedback n t s, rolloutAction C C.optimalFeedback n t s,
      rolloutState_isFeasible C C.optimalFeedback n t s,
      (trajectoryCost_rollout_eq_feedbackCost C C.optimalFeedback n t s).trans
        (C.feedbackCost_optimalFeedback n t s)⟩
  · rintro r ⟨x, u, hfeas, rfl⟩
    exact value_le_trajectoryCost C n t s x u hfeas

/-- **Bidirectional optimal-feedback ↔ optimal-trajectory characterization (`26.09`).**
1. The rollout of `C.optimalFeedback` is a globally optimal trajectory from `(t, s)`.
2. A feasible trajectory `(x, u)` achieves `C.value n t s` iff it satisfies the Bellman optimality
   step `V_{n-k, t+k}(x_k) = c_{t+k}(x_k, u_k) + V_{n-k-1, t+k+1}(x_{k+1})` at every stage `k < n`.

Adapted from [bellman1957], Chapter III: differs from the source by giving the explicit iff
characterization of trajectory minimality via stagewise Bellman optimality. -/
@[main_result, cite bellman1957 "Chapter III, principle of optimality on trajectories"
  (relation := adapted)]
theorem finite_horizon_optimal_feedback_matches_trajectory_min
    [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (C : FiniteHorizonControl S A) (n t : ℕ) (s : S) :
    (trajectoryCost C n t (rolloutState C C.optimalFeedback n t s)
        (rolloutAction C C.optimalFeedback n t s) = C.value n t s) ∧
    (∀ (x : Fin (n + 1) → S) (u : (k : Fin n) → A (x k.castSucc)),
      IsFeasibleTrajectory C n t s x u →
      (trajectoryCost C n t x u = C.value n t s ↔
        ∀ k : Fin n,
          C.value (n - k.val) (t + k.val) (x k.castSucc) =
            C.runningCost (t + k.val) (x k.castSucc) (u k) +
              C.value (n - k.val - 1) (t + k.val + 1) (x k.succ))) := by
  refine ⟨(trajectoryCost_rollout_eq_feedbackCost C C.optimalFeedback n t s).trans
    (C.feedbackCost_optimalFeedback n t s), fun x u hfeas ↦ ?_⟩
  induction n generalizing t s with
  | zero =>
    simp [trajectoryCost, FiniteHorizonControl.value, Fin.last, hfeas.1]
  | succ n ih =>
    rcases hfeas with ⟨rfl, hdyn⟩
    let x' : Fin (n + 1) → S := fun k ↦ x k.succ
    let u' : (k : Fin n) → A (x' k.castSucc) := fun k ↦ u k.succ
    have hfeas' : IsFeasibleTrajectory C n (t + 1) (C.nextState t (x 0) (u 0)) x' u' := by
      refine ⟨by simpa [x'] using hdyn 0, fun k ↦ ?_⟩
      have hadd : t + (k.val + 1) = t + 1 + k.val := by omega
      simpa [x', u', hadd] using hdyn k.succ
    have hsplit : trajectoryCost C (n + 1) t x u =
        C.runningCost t (x 0) (u 0) + trajectoryCost C n (t + 1) x' u' := by
      dsimp only [trajectoryCost, x', u']
      rw [Fin.sum_univ_succ, add_assoc]
      have hsum :
          (∑ k : Fin n, C.runningCost (t + k.succ.val) (x k.succ.castSucc) (u k.succ)) =
            ∑ k : Fin n, C.runningCost (t + 1 + k.val) (x k.castSucc.succ) (u k.succ) :=
        sum_congr rfl fun k _ ↦ by
          have hadd : t + k.succ.val = t + 1 + k.val := by dsimp; omega
          rw [hadd]; rfl
      rw [hsum]
      rfl
    have hstep0 : C.value (n + 1) t (x 0) ≤
        C.runningCost t (x 0) (u 0) + C.value n (t + 1) (C.nextState t (x 0) (u 0)) :=
      C.value_le_step n t (x 0) (u 0)
    have htail_le : C.value n (t + 1) (C.nextState t (x 0) (u 0)) ≤
        trajectoryCost C n (t + 1) x' u' :=
      value_le_trajectoryCost C n (t + 1) (C.nextState t (x 0) (u 0)) x' u' hfeas'
    have hhead_eq : (C.value (n + 1 - 0) (t + 0) (x 0) =
          C.runningCost (t + 0) (x 0) (u 0) + C.value (n + 1 - 0 - 1) (t + 0 + 1) (x 1)) ↔
        C.value (n + 1) t (x 0) =
          C.runningCost t (x 0) (u 0) + C.value n (t + 1) (C.nextState t (x 0) (u 0)) := by
      have h1 : x 1 = C.nextState t (x 0) (u 0) := by simpa using hdyn 0
      simp [h1]
    constructor
    · intro hopt k
      have h0_eq : C.value (n + 1) t (x 0) =
          C.runningCost t (x 0) (u 0) + C.value n (t + 1) (C.nextState t (x 0) (u 0)) := by
        linarith
      have htail_eq : trajectoryCost C n (t + 1) x' u' =
          C.value n (t + 1) (C.nextState t (x 0) (u 0)) := by
        linarith
      refine Fin.cases ?_ ?_ k
      · exact hhead_eq.mpr h0_eq
      · intro j
        have hj := (ih (t + 1) (C.nextState t (x 0) (u 0)) x' u' hfeas').mp htail_eq j
        have hsub1 : n + 1 - j.succ.val = n - j.val := by dsimp; omega
        have hadd1 : t + j.succ.val = t + 1 + j.val := by dsimp; omega
        have hadd2 : t + j.succ.val + 1 = t + 1 + j.val + 1 := by dsimp; omega
        rw [hsub1, hadd2]
        have hl : C.value (n - j.val) (t + j.succ.val) (x j.succ.castSucc) =
            C.value (n - j.val) (t + 1 + j.val) (x' j.castSucc) := by rw [hadd1]; rfl
        have hr : C.runningCost (t + j.succ.val) (x j.succ.castSucc) (u j.succ) =
            C.runningCost (t + 1 + j.val) (x' j.castSucc) (u' j) := by rw [hadd1]; rfl
        rw [hl, hr]
        exact hj
    · intro hall
      have h0_eq := hhead_eq.mp (hall 0)
      have htail_all : ∀ j : Fin n,
          C.value (n - j.val) (t + 1 + j.val) (x' j.castSucc) =
            C.runningCost (t + 1 + j.val) (x' j.castSucc) (u' j) +
              C.value (n - j.val - 1) (t + 1 + j.val + 1) (x' j.succ) := fun j ↦ by
        have hj := hall j.succ
        have hsub1 : n + 1 - j.succ.val = n - j.val := by dsimp; omega
        have hadd1 : t + j.succ.val = t + 1 + j.val := by dsimp; omega
        have hadd2 : t + j.succ.val + 1 = t + 1 + j.val + 1 := by dsimp; omega
        rw [hsub1, hadd2] at hj
        have hl : C.value (n - j.val) (t + j.succ.val) (x j.succ.castSucc) =
            C.value (n - j.val) (t + 1 + j.val) (x' j.castSucc) := by rw [hadd1]; rfl
        have hr : C.runningCost (t + j.succ.val) (x j.succ.castSucc) (u j.succ) =
            C.runningCost (t + 1 + j.val) (x' j.castSucc) (u' j) := by rw [hadd1]; rfl
        rw [hl, hr] at hj
        exact hj
      have htail_eq := (ih (t + 1) (C.nextState t (x 0) (u 0)) x' u' hfeas').mpr htail_all
      linarith

/-- **Continuous-time optimal control equals reduced trajectory-space optimization (`26.09`).**
For any `ControlledCaratheodorySystem E U` on an arbitrary complete real Banach space `E`, the set
of feasible Bolza objective values over state–control pairs `(x, u)` with `x = S.state x₀ hu` equals
the set of reduced control-only objectives `reducedBolzaCost S L Φ x₀ hu`, and hence `IsLeast`
transfers identically between both formulations.

Adapted from [yongzhou1999], Chapter 2: differs from the source by stating the exact set equality
for arbitrary Banach-space `ControlledCaratheodorySystem E U`. -/
@[main_result, cite yongzhou1999 "Chapter 2, control-to-state trajectory optimization equivalence"
  (relation := adapted)]
theorem continuous_control_eq_reduced_trajectory_opt
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ) (Φ : E → ℝ) (x₀ : E) :
    {r | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
        reducedBolzaCost S L Φ x₀ hu = r} =
      {r | ∃ (x : ℝ → E) (u : ℝ → U) (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
        x = S.state x₀ hu ∧ bolzaCost L Φ S.a S.b x u = r} ∧
    (∀ (uStar : ℝ → U) (huStar : IsOpenLoopAdmissible S.admissible S.a S.b uStar),
      IsLeast {r | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
          reducedBolzaCost S L Φ x₀ hu = r} (reducedBolzaCost S L Φ x₀ huStar) ↔
      IsLeast {r | ∃ (x : ℝ → E) (u : ℝ → U) (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
          x = S.state x₀ hu ∧ bolzaCost L Φ S.a S.b x u = r}
        (bolzaCost L Φ S.a S.b (S.state x₀ huStar) uStar)) := by
  have hset :
      {r | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
          reducedBolzaCost S L Φ x₀ hu = r} =
        {r | ∃ (x : ℝ → E) (u : ℝ → U) (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
          x = S.state x₀ hu ∧ bolzaCost L Φ S.a S.b x u = r} := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨S.state x₀ hu, u, hu, rfl, rfl⟩
    · rintro ⟨_, u, hu, rfl, rfl⟩
      exact ⟨u, hu, rfl⟩
  exact ⟨hset, fun _ _ ↦ by rw [hset]; rfl⟩

end ControlTrajectoryBridge

/-! ### `26.13`: Policy mirror descent ↔ Bregman proximal methods -/

section PMDBregmanProxBridge

/-- **Policy mirror descent step iff Bregman proximal subproblem (`26.13`).** For any
`SimplexBregman A` divergence generated on `Δ(A)` by a function `φ : (A → ℝ) → ℝ` with directional
gradient `gφ : (A → ℝ) → A → ℝ` along simplex segments
(`D.div p q = φ p - φ q - ∑ a, gφ q a * (p a - q a)`):
`IsPMDStep D η adv π π'` holds **if and only if** at every state `s ∈ S`, `π'.prob s` globally
minimizes the linearized Bregman proximal objective
`p ↦ η * ∑ a, p a * adv s a + D.div p (π.prob s)` over the probability simplex `Δ(A)`.

*Forward* follows directly from `D.nonneg`; *backward* differentiates along the feasible segment
`t ↦ π'_s + t • (p - π'_s)` on `[0, 1]` and applies the exact Bregman three-point identity
`D(p, r) - D(p, q) - D(q, r) = ⟨gφ q - gφ r, p - q⟩`.

Adapted from [xiao2022] and [beck2003]: differs from the sources by deriving the exact iff from any
directionally differentiable Bregman generator on `Δ(A)` over arbitrary measurable `S`. -/
@[main_result, cite xiao2022 "Equivalence of PMD and Bregman proximal subproblem"
  (relation := adapted)]
theorem pmd_step_iff_bregman_proximal_subproblem {S A : Type*}
    [MeasurableSpace S] [Fintype A]
    (D : SimplexBregman A) (φ : (A → ℝ) → ℝ) (gφ : (A → ℝ) → A → ℝ)
    (hdiv : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      D.div p q = φ p - φ q - ∑ a, gφ q a * (p a - q a))
    (hdiff : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 < q a) → ∑ a, q a = 1 →
      HasDerivWithinAt (fun t : ℝ ↦ φ (q + t • (p - q)))
        (∑ a, gφ q a * (p a - q a)) (Set.Icc 0 1) 0)
    (η : ℝ) (adv : S → A → ℝ) (π π' : PosFinitePolicy S A) :
    IsPMDStep D η adv π π' ↔
      ∀ (s : S) (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
        η * ∑ a, π'.prob s a * adv s a + D.div (π'.prob s) (π.prob s) ≤
          η * ∑ a, p a * adv s a + D.div p (π.prob s) := by
  constructor
  · intro h s p hp hp1
    have h3 := h s p hp hp1
    have hd_nn := D.nonneg hp hp1 (fun a ↦ (π'.prob_pos s a).le) (π'.sum_prob s)
    have hsplit : η * ∑ a, (π'.prob s a - p a) * adv s a =
        η * (∑ a, π'.prob s a * adv s a) - η * (∑ a, p a * adv s a) := by
      simp_rw [sub_mul, sum_sub_distrib]; ring
    linarith
  · intro hprox s p hp hp1
    let q := π'.prob s
    let r := π.prob s
    have hq_pos : ∀ a, 0 < q a := π'.prob_pos s
    have hq_nn : ∀ a, 0 ≤ q a := fun a ↦ (hq_pos a).le
    have hq1 : ∑ a, q a = 1 := π'.sum_prob s
    have hr_nn : ∀ a, 0 ≤ r a := fun a ↦ (π.prob_pos s a).le
    have hr1 : ∑ a, r a = 1 := π.sum_prob s
    have h3pt : D.div p r - D.div p q - D.div q r =
        ∑ a, (gφ q a - gφ r a) * (p a - q a) := by
      rw [hdiv hp hp1 hr_nn hr1, hdiv hp hp1 hq_nn hq1, hdiv hq_nn hq1 hr_nn hr1]
      have hl : (∑ a, gφ q a * (p a - q a)) - (∑ a, gφ r a * (p a - q a)) =
          ∑ a, (gφ q a - gφ r a) * (p a - q a) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
      have hr : (∑ a, gφ r a * (p a - r a)) - (∑ a, gφ r a * (q a - r a)) =
          ∑ a, gφ r a * (p a - q a) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
      linarith
    let ψ : ℝ → ℝ := fun t ↦
      η * (∑ a, (q a + t * (p a - q a)) * adv s a) +
        (φ (q + t • (p - q)) - φ r - ∑ a, gφ r a * (q a + t * (p a - q a) - r a))
    let ψ' : ℝ :=
      η * (∑ a, (p a - q a) * adv s a) + ∑ a, (gφ q a - gφ r a) * (p a - q a)
    have hψ_deriv : HasDerivWithinAt ψ ψ' (Set.Icc 0 1) 0 := by
      have hd_lin1 : HasDerivWithinAt
          (fun t : ℝ ↦ η * ∑ a, (q a + t * (p a - q a)) * adv s a)
          (η * ∑ a, (p a - q a) * adv s a) (Set.Icc 0 1) 0 := by
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ ?_).const_mul η
          |>.hasDerivWithinAt
        have := ((hasDerivAt_id' (0 : ℝ)).mul_const (p a - q a)).const_add (q a)
        simpa [one_mul] using this.mul_const (adv s a)
      have hd_lin2 : HasDerivWithinAt
          (fun t : ℝ ↦ ∑ a, gφ r a * (q a + t * (p a - q a) - r a))
          (∑ a, gφ r a * (p a - q a)) (Set.Icc 0 1) 0 := by
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ ?_).hasDerivWithinAt
        have := (((hasDerivAt_id' (0 : ℝ)).mul_const (p a - q a)).const_add (q a)).sub_const (r a)
        simpa [one_mul] using this.const_mul (gφ r a)
      have hd_φ := hdiff hp hp1 hq_pos hq1
      have hcomb := hd_lin1.add ((hd_φ.sub_const (φ r)).sub hd_lin2)
      refine hcomb.congr_deriv ?_
      dsimp only [ψ']
      have : (∑ a, gφ q a * (p a - q a)) - (∑ a, gφ r a * (p a - q a)) =
          ∑ a, (gφ q a - gφ r a) * (p a - q a) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
      linarith
    have hψ_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ 0 ≤ ψ t := fun t ht ↦ by
      have hpt_nn : ∀ a, 0 ≤ (q + t • (p - q)) a := fun a ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        nlinarith [ht.1, ht.2, hq_nn a, hp a]
      have hpt_sum : ∑ a, (q + t • (p - q)) a = 1 := by
        have : ∑ a, (q + t • (p - q)) a =
            (∑ a, q a) + t * ((∑ a, p a) - ∑ a, q a) := by
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
            ← mul_sum, sum_sub_distrib]
        rw [this, hq1, hp1]; ring
      have h0 : ψ 0 = η * ∑ a, q a * adv s a + D.div q r := by
        simp [ψ, hdiv hq_nn hq1 hr_nn hr1]
      have ht_eq : ψ t = η * ∑ a, (q + t • (p - q)) a * adv s a + D.div (q + t • (p - q)) r := by
        rw [hdiv hpt_nn hpt_sum hr_nn hr1]
        simp [ψ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [h0, ht_eq]
      exact hprox s (q + t • (p - q)) hpt_nn hpt_sum
    have hnonneg : 0 ≤ ψ' := by
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; infer_instance
      have hslope : Filter.Tendsto (slope ψ 0) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ψ') :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv).mono_left
          (nhdsWithin_mono 0 fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩)
      exact ge_of_tendsto hslope (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [slope_def_field, sub_zero]
        exact div_nonneg (sub_nonneg.mpr (hψ_min t ⟨ht.1.le, ht.2.le⟩)) ht.1.le)
    have hsplit : η * ∑ a, (q a - p a) * adv s a = -η * ∑ a, (p a - q a) * adv s a := by
      rw [show ∑ a, (q a - p a) * adv s a = -∑ a, (p a - q a) * adv s a by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun a _ ↦ by ring]
      ring
    dsimp only [ψ'] at hnonneg
    linarith [h3pt, hsplit, hnonneg]

/-- **KL policy mirror descent equals unique softmax Bregman proximal minimizer (`26.13`).**
For any strictly positive policy `π : PosFinitePolicy S A`, advantage function `adv`, step size
`η : ℝ`, and multiplicative-weights update `π'.prob s a = mirrorStep (π.prob s) (adv s) η a`:
1. `π'` satisfies the exact Bregman three-point PMD condition `IsPMDStep (klSimplexBregman A) ...`.
2. At every state `s`, `π'.prob s` satisfies the exact proximal gap identity
   `η ⟨p, adv s⟩ + KL(p ‖ π_s) = (η ⟨π'_s, adv s⟩ + KL(π'_s ‖ π_s)) + KL(p ‖ π'_s)`
   for every `p ∈ Δ(A)` (hence `π'_s` is the unique KL-proximal minimizer!).

Adapted from [xiao2022] and [beck2003]: differs from the sources by uniting
`ma_pmd_kl_multiplicative_weights_step` with the exact KL proximal optimality gap identity on
arbitrary measurable state spaces `S`. -/
@[main_result, cite beck2003 "Mirror descent as KL Bregman proximal minimization"
  (relation := adapted)]
theorem pmd_kl_step_eq_softmax_proximal_min {S A : Type*}
    [MeasurableSpace S] [Fintype A] [Nonempty A]
    (η : ℝ) (adv : S → A → ℝ) (π π' : PosFinitePolicy S A)
    (hupd : ∀ s a, π'.prob s a = mirrorStep (π.prob s) (adv s) η a) :
    IsPMDStep (klSimplexBregman A) η adv π π' ∧
    (∀ (s : S) (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, p a * adv s a + klDiv p (π.prob s) =
        (η * ∑ a, π'.prob s a * adv s a + klDiv (π'.prob s) (π.prob s)) +
          klDiv p (π'.prob s)) := by
  refine ⟨ma_pmd_kl_multiplicative_weights_step η adv π π' hupd, fun s p _ hp1 ↦ ?_⟩
  have hπ_pos := π.prob_pos s
  have hπ'_pos := π'.prob_pos s
  have hZ_pos : 0 < mirrorZ (π.prob s) (adv s) η := mirrorZ_pos hπ_pos (adv s) η
  have hkl_id : ∀ (r : A → ℝ), ∑ a, r a = 1 →
      η * ∑ a, r a * adv s a + klDiv r (π.prob s) - klDiv r (π'.prob s) =
        -Real.log (mirrorZ (π.prob s) (adv s) η) := fun r hr1 ↦ by
    dsimp only [klDiv]
    have hlog_const : -Real.log (mirrorZ (π.prob s) (adv s) η) =
        ∑ a : A, r a * (-Real.log (mirrorZ (π.prob s) (adv s) η)) := by
      rw [← sum_mul, hr1, one_mul]
    rw [hlog_const, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hra : r a = 0
    · simp [hra]
    · have h1 := hupd s a
      dsimp only [mirrorStep] at h1
      rw [h1, Real.log_div hra (hπ_pos a).ne',
        Real.log_div hra (div_pos (mul_pos (hπ_pos a) (Real.exp_pos _)) hZ_pos).ne',
        Real.log_div (mul_pos (hπ_pos a) (Real.exp_pos _)).ne' hZ_pos.ne',
        Real.log_mul (hπ_pos a).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
  have hp_id := hkl_id p hp1
  have hπ'_id := hkl_id (π'.prob s) (π'.sum_prob s)
  have hself : klDiv (π'.prob s) (π'.prob s) = 0 := klDiv_self
  linarith

/-- **Bregman proximal policy updates guarantee monotonic MDP value improvement (`26.13`).**
Bridges the Bregman proximal subproblem directly to `GeneralMDP.pmd_monotone_policy_improvement`
on arbitrary measurable state spaces `S`: for any `SimplexBregman A` generated by a directionally
differentiable potential `φ` with gradient `gφ`, any policy `π'` globally minimizing the pointwise
Bregman proximal objective improves the stationary value at every state `s ∈ S`.

Adapted from [xiao2022], Lemma 5: differs from the source by deriving `IsPMDStep` directly from
the Bregman proximal optimality subproblem via `pmd_step_iff_bregman_proximal_subproblem`. -/
@[main_result, cite xiao2022 "Lemma 5, Bregman proximal monotonic policy improvement"
  (relation := adapted)]
theorem pmd_bregman_proximal_descent_and_improvement {S A : Type*}
    [MeasurableSpace S] [MetricSpace A] [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A]
    (M : GeneralMDP S A) (D : SimplexBregman A)
    (φ : (A → ℝ) → ℝ) (gφ : (A → ℝ) → A → ℝ)
    (hdiv : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      D.div p q = φ p - φ q - ∑ a, gφ q a * (p a - q a))
    (hdiff : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 < q a) → ∑ a, q a = 1 →
      HasDerivWithinAt (fun t : ℝ ↦ φ (q + t • (p - q)))
        (∑ a, gφ q a * (p a - q a)) (Set.Icc 0 1) 0)
    {η : ℝ} (hη : 0 < η) (π π' : PosFinitePolicy S A)
    (hprox : ∀ (s : S) (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, π'.prob s a * M.policyAdvantageBM π.toKernel s a + D.div (π'.prob s) (π.prob s) ≤
        η * ∑ a, p a * M.policyAdvantageBM π.toKernel s a + D.div p (π.prob s))
    (s : S) :
    M.policyValueBM π'.toKernel s ≤ M.policyValueBM π.toKernel s := by
  have hstep := (pmd_step_iff_bregman_proximal_subproblem D φ gφ hdiv hdiff η
    (M.policyAdvantageBM π.toKernel) π π').mpr hprox
  exact M.pmd_monotone_policy_improvement D hη hstep s

end PMDBregmanProxBridge

/-! ### `26.14`: Natural policy gradient ↔ Fisher geometry -/

section NPGFisherBridge

/-- **Natural policy gradient iff Fisher–Rao replicator direction (`26.14`).** On any finite
action space `A` and positive simplex policy `p ∈ positiveSimplex A`, a vector `v : A → ℝ` equals
the replicator direction `replicator p (-adv)` if and only if `v ∈ simplexTangent A` and `v` is the
Fisher–Rao natural gradient representing `-adv` on the tangent space:
`∀ u ∈ simplexTangent A, simplexFisher p v u = ∑ a, (-adv a) * u a`.

Adapted from [amari1998] and [kakade2001]: differs from the sources by stating the exact iff
equivalence reusing `simplexFisher_replicator` and `eq_replicator_of_simplexFisher`. -/
@[main_result, cite amari1998 "Section 2, natural gradient iff Fisher-Rao representation"
  (relation := adapted)]
theorem npg_fisher_natural_gradient_iff_replicator {A : Type*} [Fintype A]
    {p : A → ℝ} (hp : p ∈ positiveSimplex A) (adv v : A → ℝ) :
    v = replicator p (-adv) ↔
      v ∈ simplexTangent A ∧
        ∀ u ∈ simplexTangent A, simplexFisher p v u = ∑ a : A, (-adv a) * u a := by
  constructor
  · rintro rfl
    exact ⟨replicator_mem_simplexTangent (positiveSimplex_subset_simplex hp) (-adv),
      fun _ hu ↦ simplexFisher_replicator hp (-adv) hu⟩
  · rintro ⟨hv, h⟩
    exact eq_replicator_of_simplexFisher hp (-adv) hv h

/-- **Fisher trust-region steepest descent bridges parameter-space NPG and simplex Fisher metric
(`26.14`).** Composes `RL.npg_fisher_steepest_descent` on arbitrary real inner-product spaces `Θ`
with `simplexFisher_replicator` on positive simplex policies `p ∈ positiveSimplex A`:
1. In parameter space `Θ`, `d* = -(ε / √⟪w, F w⟫) • w` uniquely minimizes `⟪g, d⟫` over the Fisher
   ellipsoid `{d | ⟪d, F d⟫ ≤ ε²}` with value `-ε * √⟪w, F w⟫`.
2. In tabular simplex coordinates, the Fisher-metric steepest-descent norm squared of
   `replicator p (-adv)` equals the exact advantage variance `Var_p(adv)`.

Adapted from [kakade2001], Section 2: differs from the source by uniting the abstract Hilbert-space
trust-region solution and the exact simplex Fisher-norm variance identity. -/
@[main_result, cite kakade2001 "Section 2, Fisher trust-region and variance identity"
  (relation := adapted)]
theorem npg_trust_region_eq_kl_second_order_step
    {Θ A : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [Fintype A]
    (F : Θ →ₗ[ℝ] Θ) (hsymm : ∀ u v : Θ, ⟪u, F v⟫ = ⟪F u, v⟫)
    (hpd : ∀ u : Θ, u ≠ 0 → 0 < ⟪u, F u⟫)
    (g w : Θ) (hFw : F w = g) (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {p : A → ℝ} (hp : p ∈ positiveSimplex A) (adv : A → ℝ) :
    let n := Real.sqrt ⟪w, F w⟫
    let dStar := -(ε / n) • w
    (⟪dStar, F dStar⟫ = ε ^ 2 ∧ ⟪g, dStar⟫ = -ε * n ∧
      (∀ d : Θ, ⟪d, F d⟫ ≤ ε ^ 2 → ⟪g, dStar⟫ ≤ ⟪g, d⟫) ∧
      (∀ d : Θ, ⟪d, F d⟫ ≤ ε ^ 2 → ⟪g, d⟫ = ⟪g, dStar⟫ → d = dStar)) ∧
    simplexFisher p (replicator p (-adv)) (replicator p (-adv)) =
      ∑ a : A, p a * (adv a - ∑ b : A, p b * adv b) ^ 2 := by
  refine ⟨npg_fisher_steepest_descent F hsymm hpd g w hFw hw hε, ?_⟩
  have hmem := replicator_mem_simplexTangent (positiveSimplex_subset_simplex hp) (-adv)
  rw [simplexFisher_replicator hp (-adv) hmem,
    sum_mul_replicator_eq_variance (positiveSimplex_subset_simplex hp) (-adv)]
  refine sum_congr rfl fun a _ ↦ ?_
  have hmean : ∑ b : A, p b * (-adv) b = -∑ b : A, p b * adv b := by
    simp [Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [hmean, Pi.neg_apply]
  ring

/-- **Continuous-time NPG equals Fisher–Rao replicator flow (`26.14`).** Unifies
`RL.npg_exact_softmax_is_mirror_descent` and `softmax_hasReplicatorVelocity` on any finite nonempty
action space `A`: for any differentiable score trajectory `y : ℝ → A → ℝ` with `y' t = -adv`,
the softmax policy path `s ↦ softmax (y s)` moves along the unique Fisher–Rao natural gradient
`replicator (softmax (y t)) (-adv)`, matching the `t = 0` tangent velocity of `mirrorStep`.

Adapted from [kakade2001] and [mertikopoulos2016]: differs from the sources by composing
`npg_exact_softmax_is_mirror_descent` and `softmax_hasReplicatorVelocity` into a single bridge. -/
@[main_result, cite mertikopoulos2016 "Continuous-time NPG as Fisher-Rao replicator flow"
  (relation := adapted)]
theorem npg_continuous_flow_is_fisher_replicator {A : Type*} [Fintype A] [Nonempty A]
    {y : ℝ → A → ℝ} {t : ℝ} {adv : A → ℝ} (hy : HasDerivAt y (-adv) t) :
    let p := softmax (y t)
    (∀ a : A, HasDerivAt (fun s ↦ softmax (y s) a) (replicator p (-adv) a) t) ∧
    (∀ a : A, HasDerivAt (fun s : ℝ ↦ mirrorStep p adv s a) (replicator p (-adv) a) 0) ∧
    (∀ v ∈ simplexTangent A,
      (∀ u ∈ simplexTangent A, simplexFisher p v u = ∑ a : A, (-adv a) * u a) →
        v = replicator p (-adv)) := by
  intro p
  have hp : p ∈ positiveSimplex A := softmax_mem_positiveSimplex (y t)
  have hmd := npg_exact_softmax_is_mirror_descent hp adv
  exact ⟨fun a ↦ softmax_hasReplicatorVelocity hy a, hmd.2, hmd.1⟩

end NPGFisherBridge

end OptimizationDynamics.Unification
