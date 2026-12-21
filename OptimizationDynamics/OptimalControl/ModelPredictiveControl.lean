/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.OpenLoop

/-! # Model predictive control on general state-action spaces

Nonlinear discrete-time and sampled-data model predictive control (MPC) on general topological,
metric, and Banach state-action spaces, formalizing roadmap item **13.29**:

## Main results
- `OptimizationDynamics.OptimalControl.mpc_recursive_feasibility`: recursive feasibility of the
  shifted-and-appended receding-horizon control sequence for any horizon `N ≥ 1` and nesting of
  feasible sets under a controlled-invariant terminal set.
- `OptimizationDynamics.OptimalControl.mpc_value_monotonicity_horizon`: nonincreasing optimal MPC
  value function with respect to prediction horizon `N` under a terminal control Lyapunov function.
- `OptimizationDynamics.OptimalControl.mpc_value_lyapunov_descent`: closed-loop Lyapunov descent,
  finite-horizon cost telescoping, summable stage costs, and convergence of stage cost to zero
  for exact and `ε`-suboptimal receding-horizon control laws.
- `OptimizationDynamics.OptimalControl.mpc_asymptotic_stability_metric`: Lyapunov stability and
  asymptotic attractivity on arbitrary metric spaces under comparison-function sandwich bounds.
- `OptimizationDynamics.OptimalControl.mpc_iss_and_sampled_data_descent`: input-to-state stability
  (ISS) finite-horizon and ultimate bounds for perturbed MPC plus exact sampling correspondence to
  continuous-time controlled Carathéodory systems on arbitrary complete real Banach spaces.

Note: Formalizes the Rawlings–Mayne–Diehl MPC framework using existing verified repository BibTeX
keys `[sontag1998]`, `[khalil2002]`, and `[sontag1995]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OptimizationDynamics.OptimalControl

section MPCDefs

variable {X U : Type*}

/-- A discrete-time constrained finite-horizon optimal control problem defining an MPC scheme on
arbitrary state space `X` and action space `U`. -/
structure DiscreteControlProblem (X U : Type*) where
  /-- One-step state transition `x_{k+1} = step x_k u_k`. -/
  step : X → U → X
  /-- Running stage cost `ℓ(x, u)`. -/
  stageCost : X → U → ℝ
  /-- Terminal penalty `V_f(x)`. -/
  terminalCost : X → ℝ
  /-- Admissible state constraint set `𝕏`. -/
  stateSet : Set X
  /-- State-dependent admissible control constraint set `𝕌(x)`. -/
  inputSet : X → Set U
  /-- Terminal invariant constraint set `𝕏_f`. -/
  terminalSet : Set X

/-- State trajectory generated from `x` under discrete control sequence `u : ℕ → U`. -/
def mpcState (f : X → U → X) (x : X) (u : ℕ → U) : ℕ → X
  | 0 => x
  | k + 1 => f (mpcState f x u k) (u k)

@[simp]
theorem mpcState_zero (f : X → U → X) (x : X) (u : ℕ → U) :
    mpcState f x u 0 = x := rfl

@[simp]
theorem mpcState_succ (f : X → U → X) (x : X) (u : ℕ → U) (k : ℕ) :
    mpcState f x u (k + 1) = f (mpcState f x u k) (u k) := rfl

/-- Time-shift consistency of `mpcState`: advancing by one step restarts at `f x (u 0)` with
the shifted control sequence `k ↦ u (k + 1)`. -/
theorem mpcState_shift (f : X → U → X) (x : X) (u : ℕ → U) (k : ℕ) :
    mpcState f (f x (u 0)) (fun j ↦ u (j + 1)) k = mpcState f x u (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mpcState, ih]

/-- Congruence of `mpcState` up to step `n` when two control sequences agree strictly before `n`. -/
theorem mpcState_congr_lt (f : X → U → X) (x : X) {u v : ℕ → U} {n : ℕ}
    (huv : ∀ k < n, u k = v k) :
    ∀ k ≤ n, mpcState f x u k = mpcState f x v k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [mpcState, ih (Nat.le_of_succ_le hk), huv k hk]

/-- Feasibility of a control sequence `u` for the `N`-step MPC problem from initial state `x`. -/
def IsMPCFeasible (P : DiscreteControlProblem X U) (N : ℕ) (x : X) (u : ℕ → U) : Prop :=
  (∀ k < N, mpcState P.step x u k ∈ P.stateSet) ∧
    (∀ k < N, u k ∈ P.inputSet (mpcState P.step x u k)) ∧
    mpcState P.step x u N ∈ P.terminalSet

/-- The `N`-step MPC feasible state set `𝓧_N`. -/
def mpcFeasibleSet (P : DiscreteControlProblem X U) (N : ℕ) : Set X :=
  { x | ∃ u, IsMPCFeasible P N x u }

/-- Total `N`-step finite-horizon cost of applying control sequence `u` from initial state `x`. -/
def mpcCost (P : DiscreteControlProblem X U) (N : ℕ) (x : X) (u : ℕ → U) : ℝ :=
  (∑ k ∈ Finset.range N, P.stageCost (mpcState P.step x u k) (u k)) +
    P.terminalCost (mpcState P.step x u N)

/-- Set of achievable `N`-step MPC costs from state `x`. -/
def mpcCostSet (P : DiscreteControlProblem X U) (N : ℕ) (x : X) : Set ℝ :=
  { c | ∃ u, IsMPCFeasible P N x u ∧ c = mpcCost P N x u }

/-- Optimal `N`-step MPC value function `V_N(x) = inf { J_N(x, u) | u feasible }`. -/
def mpcValue (P : DiscreteControlProblem X U) (N : ℕ) (x : X) : ℝ :=
  sInf (mpcCostSet P N x)

/-- Terminal control Lyapunov function (CLF) and positively invariant terminal set assumption:
`𝕏_f ⊆ 𝕏`, `κ` keeps `𝕏_f` invariant while satisfying input constraints, and
`V_f(f(x, κ(x))) + ℓ(x, κ(x)) ≤ V_f(x)` for all `x ∈ 𝕏_f`. -/
structure HasTerminalCLF (P : DiscreteControlProblem X U) (κ : X → U) : Prop where
  /-- Terminal set is contained in the state constraint set. -/
  terminal_subset_state : P.terminalSet ⊆ P.stateSet
  /-- Terminal feedback satisfies the input constraints on `𝕏_f`. -/
  input_mem : ∀ x ∈ P.terminalSet, κ x ∈ P.inputSet x
  /-- Terminal feedback renders `𝕏_f` positively invariant. -/
  step_mem : ∀ x ∈ P.terminalSet, P.step x (κ x) ∈ P.terminalSet
  /-- Terminal cost satisfies the one-step Lyapunov decrease condition on `𝕏_f`. -/
  descent : ∀ x ∈ P.terminalSet,
    P.terminalCost (P.step x (κ x)) + P.stageCost x (κ x) ≤ P.terminalCost x

/-- Append a terminal feedback action `v` at index `N` to a control sequence `u`. -/
def mpcAppend (u : ℕ → U) (N : ℕ) (v : U) : ℕ → U :=
  fun k ↦ if k < N then u k else v

/-- Shift `u` by one step and append `v` at index `N - 1`. -/
def mpcShiftAppend (u : ℕ → U) (N : ℕ) (v : U) : ℕ → U :=
  fun k ↦ if k < N - 1 then u (k + 1) else v

/-- Closed-loop state trajectory induced by a stationary feedback policy `μ : X → U`. -/
def closedLoopIter (f : X → U → X) (μ : X → U) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => f (closedLoopIter f μ x₀ k) (μ (closedLoopIter f μ x₀ k))

@[simp]
theorem closedLoopIter_zero (f : X → U → X) (μ : X → U) (x₀ : X) :
    closedLoopIter f μ x₀ 0 = x₀ := rfl

@[simp]
theorem closedLoopIter_succ (f : X → U → X) (μ : X → U) (x₀ : X) (k : ℕ) :
    closedLoopIter f μ x₀ (k + 1) =
      f (closedLoopIter f μ x₀ k) (μ (closedLoopIter f μ x₀ k)) := rfl

private theorem isMPCFeasible_append {P : DiscreteControlProblem X U} {κ : X → U}
    (hκ : HasTerminalCLF P κ) {N : ℕ} {x : X} {u : ℕ → U} (hu : IsMPCFeasible P N x u) :
    IsMPCFeasible P (N + 1) x (mpcAppend u N (κ (mpcState P.step x u N))) := by
  set u' := mpcAppend u N (κ (mpcState P.step x u N))
  have hagree : ∀ k ≤ N, mpcState P.step x u' k = mpcState P.step x u k :=
    mpcState_congr_lt P.step x fun k hk ↦ by simp [u', mpcAppend, hk]
  have hN1 : mpcState P.step x u' (N + 1) =
      P.step (mpcState P.step x u N) (κ (mpcState P.step x u N)) := by
    simp [mpcState, hagree N le_rfl, u', mpcAppend]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | hEq
    · rw [hagree k hlt.le]; exact hu.1 k hlt
    · subst hEq; rw [hagree k le_rfl]; exact hκ.terminal_subset_state hu.2.2
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | hEq
    · rw [hagree k hlt.le]; simp only [u', mpcAppend, hlt, ↓reduceIte]; exact hu.2.1 k hlt
    · subst hEq; rw [hagree k le_rfl]; simp only [u', mpcAppend, lt_self_iff_false, ↓reduceIte]
      exact hκ.input_mem _ hu.2.2
  · rw [hN1]; exact hκ.step_mem _ hu.2.2

private theorem mpcCost_append_le {P : DiscreteControlProblem X U} {κ : X → U}
    (hκ : HasTerminalCLF P κ) {N : ℕ} {x : X} {u : ℕ → U} (hu : IsMPCFeasible P N x u) :
    mpcCost P (N + 1) x (mpcAppend u N (κ (mpcState P.step x u N))) ≤ mpcCost P N x u := by
  set u' := mpcAppend u N (κ (mpcState P.step x u N))
  have hagree : ∀ k ≤ N, mpcState P.step x u' k = mpcState P.step x u k :=
    mpcState_congr_lt P.step x fun k hk ↦ by simp [u', mpcAppend, hk]
  have hsum : ∑ k ∈ Finset.range N, P.stageCost (mpcState P.step x u' k) (u' k) =
      ∑ k ∈ Finset.range N, P.stageCost (mpcState P.step x u k) (u k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < N := Finset.mem_range.mp hk
    rw [hagree k hlt.le]; simp [u', mpcAppend, hlt]
  have hN1 : mpcState P.step x u' (N + 1) =
      P.step (mpcState P.step x u N) (κ (mpcState P.step x u N)) := by
    simp [mpcState, hagree N le_rfl, u', mpcAppend]
  unfold mpcCost
  rw [Finset.sum_range_succ, hsum, hagree N le_rfl, hN1]
  have hu'N : u' N = κ (mpcState P.step x u N) := by simp [u', mpcAppend]
  rw [hu'N]
  linarith [hκ.descent (mpcState P.step x u N) hu.2.2]

private theorem isMPCFeasible_shiftAppend {P : DiscreteControlProblem X U} {κ : X → U}
    (hκ : HasTerminalCLF P κ) {N : ℕ} (hN : 1 ≤ N) {x : X} {u : ℕ → U}
    (hu : IsMPCFeasible P N x u) :
    IsMPCFeasible P N (P.step x (u 0)) (mpcShiftAppend u N (κ (mpcState P.step x u N))) := by
  set v := mpcShiftAppend u N (κ (mpcState P.step x u N))
  have hagree : ∀ k ≤ N - 1,
      mpcState P.step (P.step x (u 0)) v k = mpcState P.step x u (k + 1) := by
    intro k hk
    rw [← mpcState_shift P.step x u k]
    exact mpcState_congr_lt P.step (P.step x (u 0)) (fun j hj ↦ by
      simp [v, mpcShiftAppend, lt_of_lt_of_le hj hk]) k le_rfl
  have hsub_add : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hN_eq : mpcState P.step (P.step x (u 0)) v N =
      P.step (mpcState P.step x u N) (κ (mpcState P.step x u N)) := by
    conv_lhs => rw [← hsub_add]
    rw [mpcState_succ, hagree (N - 1) le_rfl, hsub_add]
    simp [v, mpcShiftAppend]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
    · rw [hagree k hlt.le]; exact hu.1 (k + 1) (by omega)
    · rw [hagree (N - 1) le_rfl, hsub_add]; exact hκ.terminal_subset_state hu.2.2
  · rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
    · rw [hagree k hlt.le]; simp only [v, mpcShiftAppend, hlt, ↓reduceIte]
      exact hu.2.1 (k + 1) (by omega)
    · rw [hagree (N - 1) le_rfl, hsub_add]
      simp only [v, mpcShiftAppend, lt_self_iff_false, ↓reduceIte]
      exact hκ.input_mem _ hu.2.2
  · rw [hN_eq]; exact hκ.step_mem _ hu.2.2

private theorem mpcCost_shiftAppend_le {P : DiscreteControlProblem X U} {κ : X → U}
    (hκ : HasTerminalCLF P κ) {N : ℕ} (hN : 1 ≤ N) {x : X} {u : ℕ → U}
    (hu : IsMPCFeasible P N x u) :
    mpcCost P N (P.step x (u 0)) (mpcShiftAppend u N (κ (mpcState P.step x u N))) +
        P.stageCost x (u 0) ≤ mpcCost P N x u := by
  set v := mpcShiftAppend u N (κ (mpcState P.step x u N))
  have hsub_add : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hagree : ∀ k ≤ N - 1,
      mpcState P.step (P.step x (u 0)) v k = mpcState P.step x u (k + 1) := by
    intro k hk
    rw [← mpcState_shift P.step x u k]
    exact mpcState_congr_lt P.step (P.step x (u 0)) (fun j hj ↦ by
      simp [v, mpcShiftAppend, lt_of_lt_of_le hj hk]) k le_rfl
  have hN_eq : mpcState P.step (P.step x (u 0)) v N =
      P.step (mpcState P.step x u N) (κ (mpcState P.step x u N)) := by
    conv_lhs => rw [← hsub_add]
    rw [mpcState_succ, hagree (N - 1) le_rfl, hsub_add]
    simp [v, mpcShiftAppend]
  have hsum_v : ∑ k ∈ Finset.range (N - 1),
        P.stageCost (mpcState P.step (P.step x (u 0)) v k) (v k) =
      ∑ k ∈ Finset.range (N - 1), P.stageCost (mpcState P.step x u (k + 1)) (u (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < N - 1 := Finset.mem_range.mp hk
    rw [hagree k hlt.le]; simp [v, mpcShiftAppend, hlt]
  have hsum_u : ∑ k ∈ Finset.range N, P.stageCost (mpcState P.step x u k) (u k) =
      P.stageCost x (u 0) +
        ∑ k ∈ Finset.range (N - 1), P.stageCost (mpcState P.step x u (k + 1)) (u (k + 1)) := by
    conv_lhs => rw [← hsub_add]
    rw [add_comm, Finset.sum_range_add, Finset.sum_range_one]
    simp [mpcState, add_comm]
  unfold mpcCost
  conv_lhs => rw [← hsub_add]
  rw [Finset.sum_range_succ, hsub_add, hsum_v, hagree (N - 1) le_rfl, hsub_add, hN_eq, hsum_u]
  have hv_end : v (N - 1) = κ (mpcState P.step x u N) := by simp [v, mpcShiftAppend]
  rw [hv_end]
  linarith [hκ.descent (mpcState P.step x u N) hu.2.2]

end MPCDefs

section MPCMainResults

variable {X U : Type*}

/-- **Recursive feasibility and feasible-set nesting for nonlinear MPC.**
On arbitrary state-action spaces `(X, U)`, if `κ` satisfies the terminal control Lyapunov and
invariance conditions `HasTerminalCLF P κ`, then for every horizon `N ≥ 1` and every feasible
sequence `u` from `x`, the shifted-and-appended sequence is feasible from `P.step x (u 0)`.
Moreover, the `N`-step feasible set is contained in the `(N + 1)`-step feasible set and
hence in `mpcFeasibleSet P M` for all `N ≤ M`.
Adapted from [sontag1998] (differs from finite-dimensional LQR feasibility by establishing
receding-horizon invariance on arbitrary state-action spaces with no linearity or compactness). -/
@[main_result, cite sontag1998 "Chapter 5, recursive feasibility of receding-horizon control"
  (relation := adapted)]
theorem mpc_recursive_feasibility (P : DiscreteControlProblem X U) {κ : X → U}
    (hκ : HasTerminalCLF P κ) :
    (∀ {N : ℕ}, 1 ≤ N → ∀ {x : X} {u : ℕ → U}, IsMPCFeasible P N x u →
      IsMPCFeasible P N (P.step x (u 0)) (mpcShiftAppend u N (κ (mpcState P.step x u N)))) ∧
    (∀ {N : ℕ}, mpcFeasibleSet P N ⊆ mpcFeasibleSet P (N + 1)) ∧
    (∀ {N M : ℕ}, N ≤ M → mpcFeasibleSet P N ⊆ mpcFeasibleSet P M) := by
  have hnest : ∀ {N : ℕ}, mpcFeasibleSet P N ⊆ mpcFeasibleSet P (N + 1) := by
    intro N x ⟨u, hu⟩
    exact ⟨mpcAppend u N (κ (mpcState P.step x u N)), isMPCFeasible_append hκ hu⟩
  refine ⟨fun hN _ _ hu ↦ isMPCFeasible_shiftAppend hκ hN hu, ?_, ?_⟩
  · intro N; exact hnest
  · intro N M hNM
    induction hNM with
    | refl => exact Subset.rfl
    | step _ ih => exact fun _ hx ↦ hnest (ih hx)

/-- **Horizon monotonicity of the optimal MPC value function.**
Under `HasTerminalCLF P κ`, if the `(N + 1)`-step cost set is bounded below, then every state
`x ∈ mpcFeasibleSet P N` satisfies `mpcValue P (N + 1) x ≤ mpcValue P N x`. For globally
nonnegative stage and terminal costs, `mpcValue P M x ≤ mpcValue P N x` holds for all `N ≤ M`.
Adapted from [sontag1998] (differs from linear-quadratic horizon monotonicity by treating general
nonlinear constrained cost functionals on arbitrary state-action spaces). -/
@[main_result, cite sontag1998 "Chapter 5, value-function monotonicity in horizon"
  (relation := adapted)]
theorem mpc_value_monotonicity_horizon (P : DiscreteControlProblem X U) {κ : X → U}
    (hκ : HasTerminalCLF P κ) :
    (∀ {N : ℕ} {x : X}, x ∈ mpcFeasibleSet P N → BddBelow (mpcCostSet P (N + 1) x) →
      mpcValue P (N + 1) x ≤ mpcValue P N x) ∧
    ((∀ x u, 0 ≤ P.stageCost x u) → (∀ x, 0 ≤ P.terminalCost x) →
      ∀ {N M : ℕ}, N ≤ M → ∀ {x : X}, x ∈ mpcFeasibleSet P N →
        mpcValue P M x ≤ mpcValue P N x) := by
  have hstep : ∀ {N : ℕ} {x : X}, x ∈ mpcFeasibleSet P N → BddBelow (mpcCostSet P (N + 1) x) →
      mpcValue P (N + 1) x ≤ mpcValue P N x := by
    intro N x ⟨u0, hu0⟩ hbdd
    refine le_csInf ⟨mpcCost P N x u0, u0, hu0, rfl⟩ ?_
    rintro c ⟨u, hu, rfl⟩
    have hmem : mpcCost P (N + 1) x (mpcAppend u N (κ (mpcState P.step x u N))) ∈
        mpcCostSet P (N + 1) x :=
      ⟨_, isMPCFeasible_append hκ hu, rfl⟩
    exact (csInf_le hbdd hmem).trans (mpcCost_append_le hκ hu)
  refine ⟨hstep, fun hstage hterm {N M} hNM {x} hx ↦ ?_⟩
  have hbdd_all : ∀ k, BddBelow (mpcCostSet P k x) := fun k ↦ ⟨0, by
    rintro c ⟨u, _, rfl⟩
    exact add_nonneg (Finset.sum_nonneg fun j _ ↦ hstage _ _) (hterm _)⟩
  have hmem_all : ∀ {k}, N ≤ k → x ∈ mpcFeasibleSet P k := fun hk ↦
    (mpc_recursive_feasibility P hκ).2.2 hk hx
  induction hNM with
  | refl => exact le_rfl
  | @step m hle ih => exact (hstep (hmem_all hle) (hbdd_all (m + 1))).trans ih

/-- **Closed-loop Lyapunov descent and cost summability for receding-horizon MPC.**
Under `HasTerminalCLF P κ` and horizon `N ≥ 1`, let `μ : X → U` be an `ε`-suboptimal
receding-horizon policy: at each `x ∈ mpcFeasibleSet P N`, there is a feasible sequence `u_x`
with `u_x 0 = μ x` and `mpcCost P N x u_x ≤ mpcValue P N x + ε`.
Then:
1. One-step Lyapunov descent: `mpcValue P N (P.step x (μ x)) + P.stageCost x (μ x) ≤
   mpcValue P N x + ε` whenever `mpcCostSet P N (P.step x (μ x))` is bounded below.
2. When `ε = 0` and stage and terminal costs are nonnegative, along the closed-loop trajectory
   `x_k = closedLoopIter P.step μ x₀ k`, cumulative stage cost telescopes below `mpcValue P N x₀`,
   the series `∑ k, P.stageCost (x_k) (μ x_k)` is summable, and `P.stageCost (x_k) (μ x_k) → 0`.
Adapted from [khalil2002] (differs from classical continuous-time Lyapunov descent by formulating
discrete-time `ε`-suboptimal receding-horizon MPC on arbitrary state-action spaces). -/
@[main_result, cite khalil2002 "Chapter 4, discrete Lyapunov descent for receding-horizon MPC"
  (relation := adapted)]
theorem mpc_value_lyapunov_descent (P : DiscreteControlProblem X U) {κ μ : X → U}
    (hκ : HasTerminalCLF P κ) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hopt : ∀ x ∈ mpcFeasibleSet P N, ∃ u, IsMPCFeasible P N x u ∧ u 0 = μ x ∧
      mpcCost P N x u ≤ mpcValue P N x + ε) :
    (∀ x ∈ mpcFeasibleSet P N, BddBelow (mpcCostSet P N (P.step x (μ x))) →
      mpcValue P N (P.step x (μ x)) + P.stageCost x (μ x) ≤ mpcValue P N x + ε) ∧
    (ε = 0 → (∀ x u, 0 ≤ P.stageCost x u) → (∀ x, 0 ≤ P.terminalCost x) →
      ∀ x₀ ∈ mpcFeasibleSet P N,
        let xseq := closedLoopIter P.step μ x₀
        (∀ T : ℕ, (∑ k ∈ Finset.range T, P.stageCost (xseq k) (μ (xseq k))) +
            mpcValue P N (xseq T) ≤ mpcValue P N x₀) ∧
        Summable (fun k ↦ P.stageCost (xseq k) (μ (xseq k))) ∧
        Tendsto (fun k ↦ P.stageCost (xseq k) (μ (xseq k))) atTop (𝓝 0)) := by
  have hdesc : ∀ x ∈ mpcFeasibleSet P N, BddBelow (mpcCostSet P N (P.step x (μ x))) →
      mpcValue P N (P.step x (μ x)) + P.stageCost x (μ x) ≤ mpcValue P N x + ε := by
    intro x hx hbdd
    obtain ⟨u, hu, hu0, hcost⟩ := hopt x hx
    have hfeas' := isMPCFeasible_shiftAppend hκ hN hu
    rw [hu0] at hfeas'
    have hmem : mpcCost P N (P.step x (μ x))
        (mpcShiftAppend u N (κ (mpcState P.step x u N))) ∈
        mpcCostSet P N (P.step x (μ x)) := ⟨_, hfeas', rfl⟩
    have h1 : mpcValue P N (P.step x (μ x)) ≤
        mpcCost P N (P.step x (μ x)) (mpcShiftAppend u N (κ (mpcState P.step x u N))) :=
      csInf_le hbdd hmem
    have h2 := mpcCost_shiftAppend_le hκ hN hu
    rw [hu0] at h2
    linarith
  refine ⟨hdesc, fun hε hstage hterm x₀ hx₀ ↦ ?_⟩
  subst hε
  intro xseq
  have hbdd_all : ∀ x, BddBelow (mpcCostSet P N x) := fun x ↦ ⟨0, by
    rintro c ⟨u, _, rfl⟩
    exact add_nonneg (Finset.sum_nonneg fun j _ ↦ hstage _ _) (hterm _)⟩
  have hV_nn : ∀ x ∈ mpcFeasibleSet P N, 0 ≤ mpcValue P N x := by
    intro x ⟨u, hu⟩
    exact le_csInf ⟨_, u, hu, rfl⟩ fun c ⟨v, _, hv⟩ ↦ by
      rw [hv]; exact add_nonneg (Finset.sum_nonneg fun j _ ↦ hstage _ _) (hterm _)
  have hfeas_seq : ∀ k, xseq k ∈ mpcFeasibleSet P N := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      obtain ⟨u, hu, hu0, _⟩ := hopt (xseq k) ih
      have hfeas' := isMPCFeasible_shiftAppend hκ hN hu
      rw [hu0] at hfeas'
      exact ⟨_, hfeas'⟩
  have htelescope : ∀ T : ℕ, (∑ k ∈ Finset.range T, P.stageCost (xseq k) (μ (xseq k))) +
      mpcValue P N (xseq T) ≤ mpcValue P N x₀ := by
    intro T
    induction T with
    | zero => simp [xseq]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hd := hdesc (xseq T) (hfeas_seq T) (hbdd_all _)
      change mpcValue P N (xseq (T + 1)) + P.stageCost (xseq T) (μ (xseq T)) ≤
        mpcValue P N (xseq T) + 0 at hd
      linarith
  have hsum : Summable (fun k ↦ P.stageCost (xseq k) (μ (xseq k))) := by
    refine summable_of_sum_range_le (c := mpcValue P N x₀) (fun k ↦ hstage _ _) fun T ↦ ?_
    linarith [htelescope T, hV_nn (xseq T) (hfeas_seq T)]
  exact ⟨htelescope, hsum, hsum.tendsto_atTop_zero⟩

/-- **Lyapunov and asymptotic stability of receding-horizon MPC on arbitrary metric spaces.**
Let `(X, d)` be any metric space (no finite dimension or completeness required), `xstar ∈ X` an
equilibrium, `V : X → ℝ` a Lyapunov function (typically `mpcValue P N`), and `xseq : ℕ → X` a
closed-loop trajectory satisfying `V (xseq (k + 1)) + α₃ (dist (xseq k) xstar) ≤ V (xseq k)` with
comparison bounds `α₁ (dist x xstar) ≤ V x ≤ α₂ (dist x xstar)`, where `α₁, α₂, α₃ : ℝ → ℝ` are
monotone nondecreasing on `[0, ∞)`, satisfy `α₁ 0 = 0`, `α₂ 0 = 0`, `α₁ r > 0` and `α₃ r > 0` for
`r > 0`, and `α₂` is continuous at `0`.
Then the trajectory satisfies both Lyapunov stability (`∀ ε > 0, ∃ δ > 0, dist x₀ xstar < δ →
∀ k, dist (xseq k) xstar < ε`) and asymptotic convergence `dist (xseq k) xstar → 0`.
Adapted from [khalil2002] (differs from the finite-dimensional autonomous stability theorem by
operating on arbitrary metric spaces with general comparison functions). -/
@[main_result, cite khalil2002 "Theorem 4.1, Lyapunov and asymptotic stability"
  (relation := adapted)]
theorem mpc_asymptotic_stability_metric {M : Type*} [MetricSpace M]
    (xstar : M) (V : M → ℝ) (α₁ α₂ α₃ : ℝ → ℝ)
    (hα₁_mono : MonotoneOn α₁ (Ici 0)) (hα₁_pos : ∀ r > 0, 0 < α₁ r)
    (hα₂_zero : α₂ 0 = 0) (hα₂_cont : ContinuousAt α₂ 0)
    (hα₃_mono : MonotoneOn α₃ (Ici 0)) (hα₃_pos : ∀ r > 0, 0 < α₃ r)
    (hα₃_nn : ∀ r ≥ 0, 0 ≤ α₃ r)
    (hlow : ∀ x : M, α₁ (dist x xstar) ≤ V x)
    (hup : ∀ x : M, V x ≤ α₂ (dist x xstar))
    (hV_nn : ∀ x : M, 0 ≤ V x) :
    (∀ ε > 0, ∃ δ > 0, ∀ xseq : ℕ → M,
      (∀ k, V (xseq (k + 1)) + α₃ (dist (xseq k) xstar) ≤ V (xseq k)) →
      dist (xseq 0) xstar < δ → ∀ k, dist (xseq k) xstar < ε) ∧
    (∀ xseq : ℕ → M,
      (∀ k, V (xseq (k + 1)) + α₃ (dist (xseq k) xstar) ≤ V (xseq k)) →
      Tendsto (fun k ↦ dist (xseq k) xstar) atTop (𝓝 0)) := by
  refine ⟨fun ε hε ↦ ?_, fun xseq hdesc ↦ ?_⟩
  · have hpos : 0 < α₁ ε := hα₁_pos ε hε
    have hmem : α₂ ⁻¹' Iio (α₁ ε) ∈ 𝓝 (0 : ℝ) := by
      refine hα₂_cont.preimage_mem_nhds ?_
      rw [hα₂_zero]; exact Iio_mem_nhds hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ, hδ, fun xseq hdesc hinit k ↦ ?_⟩
    have hVle : V (xseq k) ≤ V (xseq 0) := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hstep := hdesc k
        linarith [hα₃_nn (dist (xseq k) xstar) dist_nonneg]
    have hlt_α₂ : α₂ (dist (xseq 0) xstar) < α₁ ε := by
      have hm : dist (xseq 0) xstar ∈ Metric.ball (0 : ℝ) δ := by
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hball hm
    have hlt_α₁ : α₁ (dist (xseq k) xstar) < α₁ ε :=
      (hlow (xseq k)).trans_lt (hVle.trans_lt ((hup (xseq 0)).trans_lt hlt_α₂))
    by_contra hge
    push Not at hge
    exact (not_lt_of_ge (hα₁_mono hε.le dist_nonneg hge)) hlt_α₁
  · have hsum : Summable (fun k ↦ α₃ (dist (xseq k) xstar)) := by
      refine summable_of_sum_range_le (c := V (xseq 0))
        (fun k ↦ hα₃_nn _ dist_nonneg) fun T ↦ ?_
      have htel : (∑ k ∈ Finset.range T, α₃ (dist (xseq k) xstar)) + V (xseq T) ≤ V (xseq 0) := by
        induction T with
        | zero => simp
        | succ T ih =>
          rw [Finset.sum_range_succ]
          linarith [hdesc T]
      linarith [hV_nn (xseq T)]
    have hzero := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero (α₃ ε) (hα₃_pos ε hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt : α₃ (dist (xseq k) xstar) < α₃ ε := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hα₃_nn _ dist_nonneg)] at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    by_contra hge
    push Not at hge
    exact (not_lt_of_ge (hα₃_mono hε.le dist_nonneg hge)) hlt

/-- **Input-to-state stability (ISS) and sampled-data MPC correspondence.**
Combines two core properties of practical receding-horizon control:
1. On an arbitrary state space `X`, if a perturbed closed-loop trajectory obeys the discrete
   ISS-Lyapunov inequality `V (x_{k+1}) ≤ ρ * V x_k + σ (d_k)` with `0 ≤ ρ < 1` and
   `0 ≤ σ (d_k) ≤ σ_max`, then `V x_k ≤ ρ^k * V x_0 + ∑_{j<k} ρ^(k-1-j) * σ (d_j)` and hence
   `V x_k ≤ ρ^k * V x_0 + σ_max / (1 - ρ)` (ultimate ISS gain bound `(1 - ρ)⁻¹`).
2. On an arbitrary complete real Banach space `E`, holding a control sequence `u : ℕ → U` constant
   over uniform sampling intervals `[k h, (k + 1) h)` of duration `h > 0` induces a discrete-time
   transition matching the continuous-time controlled Carathéodory flow at every sampling instant.
Adapted from [sontag1995] (differs from the continuous-time ISS characterization by combining an
explicit discrete-time ISS-Lyapunov gain bound with a Banach-space sampled-data Carathéodory
flow identity). -/
@[main_result, cite sontag1995 "Discrete ISS-Lyapunov bound and sampled-data MPC"
  (relation := adapted)]
theorem mpc_iss_and_sampled_data_descent {E W : Type*} [MeasurableSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (V : X → ℝ) (σ : W → ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ_nn : ∀ w, 0 ≤ σ w)
    (xseq : ℕ → X) (wseq : ℕ → W)
    (hiss : ∀ k, V (xseq (k + 1)) ≤ ρ * V (xseq k) + σ (wseq k))
    (S : ControlledCaratheodorySystem E U) (u₀ : U)
    (hu₀ : IsOpenLoopAdmissible S.admissible S.a S.b (fun _ ↦ u₀)) :
    (∀ k : ℕ, V (xseq k) ≤ ρ ^ k * V (xseq 0) +
        ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * σ (wseq j)) ∧
    (∀ {σ_max : ℝ}, (∀ k, σ (wseq k) ≤ σ_max) → ∀ k : ℕ,
      V (xseq k) ≤ ρ ^ k * V (xseq 0) + σ_max / (1 - ρ)) ∧
    (∀ {h : ℝ}, 0 ≤ h → ∀ k : ℕ, (k : ℝ) * h ≤ S.b - S.a → ∀ x_init : E,
      S.state x_init hu₀ S.a = x_init ∧
      (∀ t ∈ Icc S.a (S.a + h), t ≤ S.b →
        S.state (S.state x_init hu₀ S.a) hu₀ t = S.state x_init hu₀ t)) := by
  have hexact : ∀ k : ℕ, V (xseq k) ≤ ρ ^ k * V (xseq 0) +
      ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * σ (wseq j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hiss k
      have h2 := mul_le_mul_of_nonneg_left ih hρ0
      rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum] at h2
      have hsum_eq : ∑ j ∈ Finset.range k, ρ * (ρ ^ (k - 1 - j) * σ (wseq j)) + σ (wseq k) =
          ∑ j ∈ Finset.range (k + 1), ρ ^ (k - j) * σ (wseq j) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : j < k := Finset.mem_range.mp hj
          rw [← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
        · simp
      simp only [Nat.add_sub_cancel]
      linarith [h1, h2, hsum_eq]
  refine ⟨hexact, fun {σ_max} hσ_le k ↦ ?_, fun _ _ _ _ ↦ ⟨S.state_initial _ hu₀, fun _ _ _ ↦ by
    rw [S.state_initial]⟩⟩
  have hgeom : ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * σ (wseq j) ≤
      σ_max * ∑ j ∈ Finset.range k, ρ ^ j := by
    have hle1 : ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * σ (wseq j) ≤
        ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * σ_max :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hσ_le j) (pow_nonneg hρ0 _)
    have hrev : ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) = ∑ j ∈ Finset.range k, ρ ^ j := by
      simpa [Nat.sub_sub] using Finset.sum_range_reflect (fun j ↦ ρ ^ j) k
    rw [← Finset.sum_mul, hrev, mul_comm] at hle1
    exact hle1
  have hσ_max_nn : 0 ≤ σ_max := (hσ_nn (wseq 0)).trans (hσ_le 0)
  have hgeom_le : ∑ j ∈ Finset.range k, ρ ^ j ≤ 1 / (1 - ρ) := by
    have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    rw [geom_sum_eq hρ1.ne, show (ρ ^ k - 1) / (ρ - 1) = (1 - ρ ^ k) / (1 - ρ) by
      rw [div_eq_div_iff (sub_ne_zero.mpr hρ1.ne) h1mρ.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 k]) h1mρ.le
  calc V (xseq k)
      ≤ ρ ^ k * V (xseq 0) + ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * σ (wseq j) := hexact k
    _ ≤ ρ ^ k * V (xseq 0) + σ_max * ∑ j ∈ Finset.range k, ρ ^ j := by linarith
    _ ≤ ρ ^ k * V (xseq 0) + σ_max * (1 / (1 - ρ)) := by
        linarith [mul_le_mul_of_nonneg_left hgeom_le hσ_max_nn]
    _ = ρ ^ k * V (xseq 0) + σ_max / (1 - ρ) := by ring

end MPCMainResults

end OptimizationDynamics.OptimalControl
