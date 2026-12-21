/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.ModelPredictiveControl

/-! # Robust control: dissipativity, `H_∞` gain, and tube-based robust MPC

Dissipation inequalities, Willems available storage functions, discrete- and continuous-time
`L²`-gain / `H_∞` disturbance attenuation, small-gain interconnection bounds, and tube-based
robust model predictive control on arbitrary real normed spaces, formalizing roadmap item **13.31**:

## Main results
- `OptimizationDynamics.OptimalControl.willems_storage_function_characterization`: exact existence
  and minimality of Willems' available storage function for discrete-time dissipative systems on
  arbitrary state-disturbance spaces.
- `OptimizationDynamics.OptimalControl.l2_gain_hinf_dissipation_discrete`: discrete-time `ℓ²`-gain
  and `H_∞` disturbance-attenuation inequality, `ℓ²` output summability, and worst-case min-max
  bound on arbitrary real normed spaces.
- `OptimizationDynamics.OptimalControl.l2_gain_hinf_dissipation_continuous`: continuous-time
  `L²`-gain dissipation inequality and closed-loop small-gain theorem (`γ₁ * γ₂ < 1`) on arbitrary
  real normed spaces.
- `OptimizationDynamics.OptimalControl.tube_robust_mpc_invariance_and_feasibility`: exact error
  recursion, RPI error-tube containment, Pontryagin-difference constraint satisfaction, and
  recursive feasibility of tube-based robust MPC on arbitrary real normed spaces.
- `OptimizationDynamics.OptimalControl.tube_robust_mpc_exponential_ball_rpi`: explicit contractive
  RPI error ball `closedBall 0 (w_max / (1 - ρ))`, exponential tube convergence, and robust
  ultimate boundedness of the true disturbed closed-loop plant.

Note: Cites existing verified repository BibTeX keys `[sontag1998]`, `[khalil2002]`, and
`[sontag1995]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OptimizationDynamics.OptimalControl

section Dissipativity

variable {X W : Type*}

/-- State trajectory driven by disturbance sequence `w : ℕ → W`. -/
def distState (f : X → W → X) (x : X) (w : ℕ → W) : ℕ → X
  | 0 => x
  | k + 1 => f (distState f x w k) (w k)

@[simp]
theorem distState_zero (f : X → W → X) (x : X) (w : ℕ → W) :
    distState f x w 0 = x := rfl

@[simp]
theorem distState_succ (f : X → W → X) (x : X) (w : ℕ → W) (k : ℕ) :
    distState f x w (k + 1) = f (distState f x w k) (w k) := rfl

theorem distState_shift (f : X → W → X) (x : X) (w : ℕ → W) (k : ℕ) :
    distState f (f x (w 0)) (fun j ↦ w (j + 1)) k = distState f x w (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [distState, ih]

/-- Discrete-time dissipation inequality `V (f x w) - V x ≤ s x w` for storage function `V` and
supply rate `s`. -/
def IsDissipativeStorage (f : X → W → X) (s : X → W → ℝ) (V : X → ℝ) : Prop :=
  ∀ x w, V (f x w) - V x ≤ s x w

/-- Set of negated cumulative supplies extracted from initial state `x`. -/
def availableSupplySet (f : X → W → X) (s : X → W → ℝ) (x : X) : Set ℝ :=
  { r | ∃ (n : ℕ) (w : ℕ → W), r = - ∑ k ∈ Finset.range n, s (distState f x w k) (w k) }

/-- Willems' available storage function
`V_a(x) = sup { - ∑_{k < n} s(x_k, w_k) | n : ℕ, w : ℕ → W }`. -/
def availableStorage (f : X → W → X) (s : X → W → ℝ) (x : X) : ℝ :=
  sSup (availableSupplySet f s x)

/-- **Willems' storage-function characterization for discrete dissipative systems.**
On arbitrary state and disturbance spaces `(X, W)` (no topology, linearity, or finite dimension):
1. A nonnegative storage function `V : X → ℝ` satisfying `V (f x w) - V x ≤ s x w` exists **if and
   only if** `availableSupplySet f s x` is bounded above for every `x : X`.
2. When bounded above, `availableStorage f s` is nonnegative, satisfies the dissipation inequality,
   and is the **minimal** nonnegative storage function: `availableStorage f s x ≤ V x` for every
   nonnegative storage function `V`.
Adapted from [sontag1998] (differs from continuous-time Willems dissipativity by establishing the
exact discrete-time available-storage characterization on arbitrary spaces). -/
@[main_result, cite sontag1998 "Chapter 5, Willems dissipation and available storage"
  (relation := adapted)]
theorem willems_storage_function_characterization [Nonempty W]
    (f : X → W → X) (s : X → W → ℝ) :
    ((∃ V : X → ℝ, (∀ x, 0 ≤ V x) ∧ IsDissipativeStorage f s V) ↔
      ∀ x, BddAbove (availableSupplySet f s x)) ∧
    ((∀ x, BddAbove (availableSupplySet f s x)) →
      (∀ x, 0 ≤ availableStorage f s x) ∧
      IsDissipativeStorage f s (availableStorage f s) ∧
      (∀ V : X → ℝ, (∀ x, 0 ≤ V x) → IsDissipativeStorage f s V →
        ∀ x, availableStorage f s x ≤ V x)) := by
  have hzero_mem : ∀ x, (0 : ℝ) ∈ availableSupplySet f s x := fun x ↦
    ⟨0, fun _ ↦ Classical.arbitrary W, by simp⟩
  have hmin : ∀ (V : X → ℝ), (∀ x, 0 ≤ V x) → IsDissipativeStorage f s V →
      ∀ x, ∀ r ∈ availableSupplySet f s x, r ≤ V x := by
    intro V hVnn hVdiss x r ⟨n, w, hr⟩
    rw [hr]
    clear hr r
    have htel : V (distState f x w n) - V x ≤
        ∑ k ∈ Finset.range n, s (distState f x w k) (w k) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hd : V (distState f x w (n + 1)) - V (distState f x w n) ≤
            s (distState f x w n) (w n) := hVdiss (distState f x w n) (w n)
        linarith
    linarith [hVnn (distState f x w n)]
  have hVa_nn : (∀ x, BddAbove (availableSupplySet f s x)) →
      ∀ x, 0 ≤ availableStorage f s x := fun hbdd x ↦
    le_csSup (hbdd x) (hzero_mem x)
  have hVa_diss : (∀ x, BddAbove (availableSupplySet f s x)) →
      IsDissipativeStorage f s (availableStorage f s) := by
    intro hbdd x w₀
    have hle : ∀ r ∈ availableSupplySet f s (f x w₀),
        r - s x w₀ ≤ availableStorage f s x := by
      rintro r ⟨n, w, hr⟩
      let w' : ℕ → W := fun j ↦ match j with | 0 => w₀ | j + 1 => w j
      have hsum : ∑ k ∈ Finset.range (n + 1), s (distState f x w' k) (w' k) =
          s x w₀ + ∑ k ∈ Finset.range n, s (distState f (f x w₀) w k) (w k) := by
        conv_lhs => rw [add_comm, Finset.sum_range_add, Finset.sum_range_one]
        simp only [distState_zero, w', add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have htr : distState f x w' (k + 1) = distState f (f x w₀) w k :=
          (distState_shift f x w' k).symm
        rw [htr]
      have hmem : (- ∑ k ∈ Finset.range (n + 1), s (distState f x w' k) (w' k)) ∈
          availableSupplySet f s x := ⟨n + 1, w', rfl⟩
      have hsup : - ∑ k ∈ Finset.range (n + 1), s (distState f x w' k) (w' k) ≤
          availableStorage f s x := le_csSup (hbdd x) hmem
      linarith [hr, hsum, hsup]
    have hne : (availableSupplySet f s (f x w₀)).Nonempty := ⟨0, hzero_mem _⟩
    have hVa_le : availableStorage f s (f x w₀) ≤ availableStorage f s x + s x w₀ :=
      csSup_le hne fun r hr ↦ by linarith [hle r hr]
    linarith
  refine ⟨⟨?_, fun hbdd ↦ ⟨availableStorage f s, hVa_nn hbdd, hVa_diss hbdd⟩⟩,
    fun hbdd ↦ ⟨hVa_nn hbdd, hVa_diss hbdd, fun V hVnn hVdiss x ↦
      csSup_le ⟨0, hzero_mem x⟩ (hmin V hVnn hVdiss x)⟩⟩
  rintro ⟨V, hVnn, hVdiss⟩ x
  exact ⟨V x, hmin V hVnn hVdiss x⟩

end Dissipativity

section HInfinityAndSmallGain

variable {E W Y : Type*} [NormedAddCommGroup W] [NormedAddCommGroup Y]

/-- **Discrete-time `ℓ²`-gain / `H_∞` disturbance attenuation and min-max bound.**
On arbitrary real normed spaces `E, W, Y`, let `V : E → ℝ` be a nonnegative storage function
satisfying the `H_∞` dissipation inequality
`V (f x w) - V x ≤ γ ^ 2 * ‖w‖ ^ 2 - ‖h x w‖ ^ 2` for all `x, w`.
Then:
1. For every `N : ℕ`, initial state `x₀`, and disturbance sequence `w : ℕ → W`:
   `∑ k ∈ range N, ‖h x_k w_k‖ ^ 2 ≤ γ ^ 2 * ∑ k ∈ range N, ‖w_k‖ ^ 2 + V x₀ - V x_N`.
2. If `Summable (fun k ↦ ‖w k‖ ^ 2)`, then the output energy is summable and
   `tsum (‖y_k‖ ^ 2) ≤ γ ^ 2 * tsum (‖w_k‖ ^ 2) + V x₀`.
3. **Worst-case `H_∞` min-max bound:** For `J(u, w) = ∑_{k < N} (‖y_k‖² - γ² ‖w_k‖²)`,
   any feedback policy achieving the dissipation inequality guarantees `sup_w J(u, w) ≤ V x₀`.
Adapted from [sontag1998] (differs from finite-dimensional linear `H_∞` control by treating
nonlinear systems on arbitrary real normed spaces). -/
@[main_result, cite sontag1998 "Chapter 5, discrete H-infinity disturbance attenuation"
  (relation := adapted)]
theorem l2_gain_hinf_dissipation_discrete
    (f : E → W → E) (h : E → W → Y) (V : E → ℝ) (γ : ℝ)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hdiss : IsDissipativeStorage f (fun x w ↦ γ ^ 2 * ‖w‖ ^ 2 - ‖h x w‖ ^ 2) V) :
    (∀ x₀ w N, (∑ k ∈ Finset.range N, ‖h (distState f x₀ w k) (w k)‖ ^ 2) ≤
      γ ^ 2 * (∑ k ∈ Finset.range N, ‖w k‖ ^ 2) + V x₀ - V (distState f x₀ w N)) ∧
    (∀ x₀ w, Summable (fun k ↦ ‖w k‖ ^ 2) →
      Summable (fun k ↦ ‖h (distState f x₀ w k) (w k)‖ ^ 2) ∧
      (∑' k, ‖h (distState f x₀ w k) (w k)‖ ^ 2) ≤ γ ^ 2 * (∑' k, ‖w k‖ ^ 2) + V x₀) ∧
    (∀ x₀ N, ∀ w : ℕ → W,
      (∑ k ∈ Finset.range N, (‖h (distState f x₀ w k) (w k)‖ ^ 2 - γ ^ 2 * ‖w k‖ ^ 2)) ≤ V x₀) := by
  have hfin : ∀ x₀ w N, (∑ k ∈ Finset.range N, ‖h (distState f x₀ w k) (w k)‖ ^ 2) ≤
      γ ^ 2 * (∑ k ∈ Finset.range N, ‖w k‖ ^ 2) + V x₀ - V (distState f x₀ w N) := by
    intro x₀ w N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hd : V (distState f x₀ w (N + 1)) - V (distState f x₀ w N) ≤
          γ ^ 2 * ‖w N‖ ^ 2 - ‖h (distState f x₀ w N) (w N)‖ ^ 2 :=
        hdiss (distState f x₀ w N) (w N)
      linarith
  refine ⟨hfin, fun x₀ w hsum_w ↦ ?_, fun x₀ N w ↦ ?_⟩
  · have hbound : ∀ N, (∑ k ∈ Finset.range N, ‖h (distState f x₀ w k) (w k)‖ ^ 2) ≤
        γ ^ 2 * (∑' k, ‖w k‖ ^ 2) + V x₀ := by
      intro N
      have hw_le : ∑ k ∈ Finset.range N, ‖w k‖ ^ 2 ≤ ∑' k, ‖w k‖ ^ 2 :=
        hsum_w.sum_le_tsum (Finset.range N) (fun k _ ↦ sq_nonneg _)
      have hmul : γ ^ 2 * (∑ k ∈ Finset.range N, ‖w k‖ ^ 2) ≤ γ ^ 2 * (∑' k, ‖w k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hw_le (sq_nonneg _)
      linarith [hfin x₀ w N, hV_nn (distState f x₀ w N)]
    have hsum_y : Summable (fun k ↦ ‖h (distState f x₀ w k) (w k)‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbound
    exact ⟨hsum_y, hsum_y.tsum_le_of_sum_range_le hbound⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hfin x₀ w N, hV_nn (distState f x₀ w N)]

/-- **Continuous-time `L²`-gain dissipation inequality and small-gain theorem.**
On arbitrary real normed spaces `E, W, Y`:
1. **Dissipation energy bound:** If `V(x T) - V(x 0) ≤ ∫ r in 0..T, (γ² ‖w r‖² - ‖y r‖²)`
   with `V (x T) ≥ 0`, then `∫ r in 0..T, ‖y r‖ ^ 2 ≤ γ ^ 2 * ∫ r in 0..T, ‖w r‖ ^ 2 + V (x 0)`.
2. **Feedback small-gain theorem:** For two interconnected systems with gains `γ₁, γ₂ ≥ 0`
   satisfying the small-gain condition `γ₁ * γ₂ < 1` and initial-energy biases `β₁, β₂`:
   if `y₁_norm ≤ γ₁ * (u₁_norm + y₂_norm) + β₁` and `y₂_norm ≤ γ₂ * (u₂_norm + y₁_norm) + β₂`,
   then the closed-loop interconnection is unconditionally finite-gain stable with explicit bound
   `y₁_norm ≤ (1 - γ₁ * γ₂)⁻¹ * (γ₁ * u₁_norm + γ₁ * γ₂ * u₂_norm + β₁ + γ₁ * β₂)`.
Adapted from [khalil2002] (differs from the finite-dimensional `L₂` small-gain theorem by stating
the exact dissipation energy inequality and small-gain bound on arbitrary real normed spaces). -/
@[main_result, cite khalil2002 "Theorem 5.6, L2-gain dissipation and small-gain theorem"
  (relation := adapted)]
theorem l2_gain_hinf_dissipation_continuous
    (V : E → ℝ) (x : ℝ → E) (w : ℝ → W) (y : ℝ → Y) (γ T : ℝ)
    (hV_nn : 0 ≤ V (x T))
    (hw_int : IntervalIntegrable (fun r ↦ ‖w r‖ ^ 2) volume 0 T)
    (hy_int : IntervalIntegrable (fun r ↦ ‖y r‖ ^ 2) volume 0 T)
    (hdiss : V (x T) - V (x 0) ≤ ∫ r in (0 : ℝ)..T, (γ ^ 2 * ‖w r‖ ^ 2 - ‖y r‖ ^ 2)) :
    (∫ r in (0 : ℝ)..T, ‖y r‖ ^ 2) ≤ γ ^ 2 * (∫ r in (0 : ℝ)..T, ‖w r‖ ^ 2) + V (x 0) ∧
    (∀ {γ₁ γ₂ u₁ u₂ y₁ y₂ β₁ β₂ : ℝ}, 0 ≤ γ₁ → γ₁ * γ₂ < 1 →
      y₁ ≤ γ₁ * (u₁ + y₂) + β₁ → y₂ ≤ γ₂ * (u₂ + y₁) + β₂ →
      y₁ ≤ (γ₁ * u₁ + γ₁ * γ₂ * u₂ + β₁ + γ₁ * β₂) / (1 - γ₁ * γ₂)) := by
  refine ⟨?_, fun {γ₁ γ₂ u₁ u₂ y₁ y₂ β₁ β₂} hγ₁ hsg h1 h2 ↦ ?_⟩
  · have heq : (∫ r in (0 : ℝ)..T, (γ ^ 2 * ‖w r‖ ^ 2 - ‖y r‖ ^ 2)) =
        γ ^ 2 * (∫ r in (0 : ℝ)..T, ‖w r‖ ^ 2) - ∫ r in (0 : ℝ)..T, ‖y r‖ ^ 2 := by
      rw [intervalIntegral.integral_sub (hw_int.const_mul (γ ^ 2)) hy_int,
        intervalIntegral.integral_const_mul]
    rw [heq] at hdiss
    linarith
  · have hpos : 0 < 1 - γ₁ * γ₂ := sub_pos.mpr hsg
    rw [le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left h2 hγ₁]

end HInfinityAndSmallGain

section TubeRobustMPC

variable {E U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Pontryagin set difference `S ⊖ Z := { z | ∀ e ∈ Z, z + e ∈ S }`. -/
def pontryaginDiff (S Z : Set E) : Set E :=
  { z | ∀ e ∈ Z, z + e ∈ S }

/-- A set `Z : Set E` is robustly positively invariant (RPI) for `e_{k+1} = M e_k + w_k` under
disturbances `W_set : Set E`. -/
def IsRPISet (M : E →L[ℝ] E) (W_set Z : Set E) : Prop :=
  ∀ e ∈ Z, ∀ w ∈ W_set, M e + w ∈ Z

/-- Nominal state trajectory `z_{k+1} = A z_k + B v_k`. -/
def nominalState (A : E →L[ℝ] E) (B : U →L[ℝ] E) (z₀ : E) (v : ℕ → U) : ℕ → E
  | 0 => z₀
  | k + 1 => A (nominalState A B z₀ v k) + B (v k)

/-- Disturbed plant state trajectory driven by feedback `u_k = v_k + K (x_k - z_k)` and
additive disturbance `w_k`. -/
def disturbedTubeState (A : E →L[ℝ] E) (B : U →L[ℝ] E) (K : E →L[ℝ] U)
    (x₀ z₀ : E) (v : ℕ → U) (w : ℕ → E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    let xk := disturbedTubeState A B K x₀ z₀ v w k
    let zk := nominalState A B z₀ v k
    A xk + B (v k + K (xk - zk)) + w k

/-- **Tube-based robust MPC invariance and constraint satisfaction on arbitrary normed spaces.**
Consider the disturbed linear plant `x_{k+1} = A x_k + B u_k + w_k` on an arbitrary real normed
space `E` and input space `U` (no finite dimension assumed), with ancillary feedback
`u_k = v_k + K (x_k - z_k)`, nominal dynamics `z_{k+1} = A z_k + B v_k`, and closed-loop error
matrix `A_K = A + B ∘ K`. If `Z` is an RPI error set for `(A_K, W_set)` and `x₀ - z₀ ∈ Z`:
1. The tracking error `e_k = x_k - z_k` satisfies the exact decoupled recursion
   `e_{k+1} = A_K e_k + w_k` and stays in `Z` for all `k` and all `w_k ∈ W_set`.
2. Whenever the nominal trajectory satisfies tightened constraints `z_k ∈ pontryaginDiff X_set Z`
   and `v_k ∈ { u | ∀ e ∈ Z, u + K e ∈ U_set }`, the **true disturbed plant** satisfies
   `x_k ∈ X_set` and `u_k ∈ U_set` for all `k` and all admissible disturbances `w_k ∈ W_set`.
3. Recursive feasibility of the tightened nominal `DiscreteControlProblem` (with `HasTerminalCLF`)
   guarantees recursive feasibility and true plant constraint satisfaction for all `k`.
Adapted from [sontag1998] (differs from finite-dimensional tube MPC by operating on arbitrary real
normed spaces with bounded linear operators `A, B, K`). -/
@[main_result, cite sontag1998 "Chapter 5, tube-based robust MPC invariance and feasibility"
  (relation := adapted)]
theorem tube_robust_mpc_invariance_and_feasibility
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (K : E →L[ℝ] U)
    (W_set X_set Z : Set E) (U_set : Set U)
    (hRPI : IsRPISet (A + B.comp K) W_set Z)
    (x₀ z₀ : E) (v : ℕ → U) (w : ℕ → E)
    (he₀ : x₀ - z₀ ∈ Z) (hw : ∀ k, w k ∈ W_set) :
    let x := disturbedTubeState A B K x₀ z₀ v w
    let z := nominalState A B z₀ v
    (∀ k, x (k + 1) - z (k + 1) = (A + B.comp K) (x k - z k) + w k) ∧
    (∀ k, x k - z k ∈ Z) ∧
    (∀ k, z k ∈ pontryaginDiff X_set Z → x k ∈ X_set) ∧
    (∀ k, (∀ e ∈ Z, v k + K e ∈ U_set) → v k + K (x k - z k) ∈ U_set) ∧
    (∀ (P_nom : DiscreteControlProblem E U) (κ : E → U),
      HasTerminalCLF P_nom κ → P_nom.stateSet = pontryaginDiff X_set Z →
      ∀ {N : ℕ}, 1 ≤ N → ∀ {z' : E} {u' : ℕ → U}, IsMPCFeasible P_nom N z' u' →
      IsMPCFeasible P_nom N (P_nom.step z' (u' 0))
        (mpcShiftAppend u' N (κ (mpcState P_nom.step z' u' N)))) := by
  intro x z
  have hrec : ∀ k, x (k + 1) - z (k + 1) = (A + B.comp K) (x k - z k) + w k := by
    intro k
    dsimp only [x, z, disturbedTubeState, nominalState]
    simp only [map_add, map_sub, add_apply, ContinuousLinearMap.comp_apply]
    abel
  have hmem : ∀ k, x k - z k ∈ Z := by
    intro k
    induction k with
    | zero => exact he₀
    | succ k ih => rw [hrec k]; exact hRPI _ ih _ (hw k)
  refine ⟨hrec, hmem, fun k hz ↦ ?_, fun k hu ↦ hu _ (hmem k),
    fun P_nom κ hκ _ _ hN _ _ hu ↦ (mpc_recursive_feasibility P_nom hκ).1 hN hu⟩
  have hadd := hz (x k - z k) (hmem k)
  simpa only [add_sub_cancel] using hadd

/-- **Explicit contractive RPI error ball and robust ultimate boundedness.**
On an arbitrary real normed space `E`, suppose the ancillary feedback renders `A_K = A + B ∘ K`
uniformly contractive with `‖A_K‖ ≤ ρ < 1`, and disturbances satisfy `‖w‖ ≤ w_max` on `W_set`
(with `0 ≤ w_max`). Then:
1. `Metric.closedBall (0 : E) (w_max / (1 - ρ))` is an explicit RPI error set for `(A_K, W_set)`.
2. For any initial error `x₀ - z₀` and admissible disturbance sequence `w_k ∈ W_set`,
   `‖x_k - z_k‖ ≤ ρ ^ k * ‖x₀ - z₀‖ + (1 - ρ ^ k) * (w_max / (1 - ρ))` for all `k : ℕ`.
3. If the nominal trajectory satisfies `z_k → 0`, then the true disturbed plant is robustly
   ultimately bounded: `∀ ε > 0, ∀ᶠ k in atTop, ‖x_k‖ < w_max / (1 - ρ) + ε`.
Adapted from [sontag1995] (differs from abstract ISS by providing an explicit contractive RPI
error ball and robust ultimate bound for tube-based MPC on arbitrary real normed spaces). -/
@[main_result, cite sontag1995 "Contractive RPI ball and ISS ultimate bound for tube MPC"
  (relation := adapted)]
theorem tube_robust_mpc_exponential_ball_rpi
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (K : E →L[ℝ] U)
    (W_set : Set E) {ρ w_max : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hw_nn : 0 ≤ w_max)
    (hAK : ‖A + B.comp K‖ ≤ ρ) (hw_bd : ∀ w ∈ W_set, ‖w‖ ≤ w_max) :
    IsRPISet (A + B.comp K) W_set (Metric.closedBall (0 : E) (w_max / (1 - ρ))) ∧
    (∀ x₀ z₀ v w, (∀ k, w k ∈ W_set) → ∀ k : ℕ,
      ‖disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k‖ ≤
        ρ ^ k * ‖x₀ - z₀‖ + (1 - ρ ^ k) * (w_max / (1 - ρ))) ∧
    (∀ x₀ z₀ v w, (∀ k, w k ∈ W_set) →
      Tendsto (nominalState A B z₀ v) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ k in atTop,
        ‖disturbedTubeState A B K x₀ z₀ v w k‖ < w_max / (1 - ρ) + ε) := by
  set AK := A + B.comp K
  set r := w_max / (1 - ρ)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hr_eq : ρ * r + w_max = r := by
    dsimp only [r]; field_simp; ring
  have hRPI : IsRPISet AK W_set (Metric.closedBall (0 : E) r) := by
    intro e he w hw
    rw [Metric.mem_closedBall, dist_zero_right] at he ⊢
    calc ‖AK e + w‖ ≤ ‖AK e‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖AK‖ * ‖e‖ + w_max := add_le_add (AK.le_opNorm e) (hw_bd w hw)
      _ ≤ ρ * r + w_max := add_le_add
          (mul_le_mul hAK he (norm_nonneg _) hρ0) le_rfl
      _ = r := hr_eq
  have hbound : ∀ x₀ z₀ v w, (∀ k, w k ∈ W_set) → ∀ k : ℕ,
      ‖disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k‖ ≤
        ρ ^ k * ‖x₀ - z₀‖ + (1 - ρ ^ k) * r := by
    intro x₀ z₀ v w hw k
    induction k with
    | zero => simp [disturbedTubeState, nominalState]
    | succ k ih =>
      have hrec : disturbedTubeState A B K x₀ z₀ v w (k + 1) -
          nominalState A B z₀ v (k + 1) =
          AK (disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k) + w k := by
        dsimp only [AK, disturbedTubeState, nominalState]
        simp only [map_add, map_sub, add_apply, ContinuousLinearMap.comp_apply]
        abel
      rw [hrec]
      calc ‖AK (disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k) + w k‖
          ≤ ‖AK (disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k)‖ + ‖w k‖ :=
            norm_add_le _ _
        _ ≤ ρ * ‖disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k‖ + w_max :=
            add_le_add ((AK.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hAK (norm_nonneg _))) (hw_bd _ (hw k))
        _ ≤ ρ * (ρ ^ k * ‖x₀ - z₀‖ + (1 - ρ ^ k) * r) + w_max :=
            add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl
        _ = ρ ^ (k + 1) * ‖x₀ - z₀‖ + (1 - ρ ^ (k + 1)) * r := by
            have hw_eq : w_max = (1 - ρ) * r := by dsimp only [r]; field_simp
            rw [hw_eq, pow_succ']; ring
  refine ⟨hRPI, hbound, fun x₀ z₀ v w hw hz ε hε ↦ ?_⟩
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k * ‖x₀ - z₀‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ‖x₀ - z₀‖
  have hnorm_z : Tendsto (fun k ↦ ‖nominalState A B z₀ v k‖) atTop (𝓝 0) :=
    hz.norm.trans (by simp)
  filter_upwards [hpow.eventually (gt_mem_nhds (half_pos hε)),
    hnorm_z.eventually (gt_mem_nhds (half_pos hε))] with k hk1 hk2
  have htri : ‖disturbedTubeState A B K x₀ z₀ v w k‖ ≤
      ‖disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k‖ +
      ‖nominalState A B z₀ v k‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k)
        (nominalState A B z₀ v k)
  have hr_nn : 0 ≤ r := div_nonneg hw_nn h1mρ.le
  have h1mr : (1 - ρ ^ k) * r ≤ r := by
    nlinarith [pow_nonneg hρ0 k]
  linarith [hbound x₀ z₀ v w hw k]

end TubeRobustMPC

end OptimizationDynamics.OptimalControl
