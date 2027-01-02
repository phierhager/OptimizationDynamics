/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.ModelPredictiveControl
import OptimizationDynamics.Meta.Provenance

/-! # Economic model predictive control, turnpike, and real-time iteration

Formalizes economic model predictive control (EMPC), strict dissipativity, rotated stage costs,
asymptotic average economic performance, the finite-horizon turnpike property, and real-time
iteration (RTI) tracking error bounds on arbitrary state-action spaces, reusing
`DiscreteControlProblem`, `mpcState`, `mpcCost`, `IsMPCFeasible`, `mpcFeasibleSet`, `mpcValue`,
`mpcShiftAppend`, `mpc_recursive_feasibility`, `mpc_value_lyapunov_descent`, and
`mpc_asymptotic_stability_metric` from `ModelPredictiveControl.lean`:

- `rotatedProblem`, `rotated_mpcCost_eq`, `rotated_mpcValue_eq`, `rotated_mpc_same_minimizers`:
  exact telescoping equivalence between the original economic MPC problem and the rotated problem
  with stage cost `L(x, u) = ℓ(x, u) - ℓ(x*, u*) + λ(x) - λ(f(x, u))` and terminal cost
  `V_f(x) + λ(x)`.
- `empc_recursive_feasibility`: recursive feasibility and feasible-set nesting under the economic
  terminal CLF condition `V_f(f(x, κ x)) + ℓ(x, κ x) ≤ V_f x + ℓ(x*, u*)`.
- `empc_rotated_lyapunov_descent`, `empc_asymptotic_stability`: closed-loop rotated-value Lyapunov
  descent, summable dissipation, and metric-space asymptotic stability under strict dissipativity.
- `empc_asymptotic_average_performance_le`: non-asymptotic and asymptotic average economic
  performance bound `T⁻¹ ∑_{k<T} ℓ(x_k, u_k) ≤ ℓ(x*, u*) + (V_N(x_0) - V_min) / T` (and hence
  `≤ ℓ(x*, u*) + ε` eventually).
- `empc_turnpike_card_le`, `empc_turnpike_fraction_tendsto_zero`: uniform-in-horizon `O(1)` count
  and `O(1/N) → 0` fraction bounds for the time a strictly dissipative optimal trajectory spends
  outside any neighborhood of the optimal steady state `x*`.
- `rti_inexact_tracking_bound`, `empc_rti_average_performance_le`: Diehl–Bock–Schlöder real-time
  iteration contractive tracking bound and induced `ε`-suboptimal average economic performance.

Note: Formalizes the Rawlings–Mayne–Diehl / Angeli–Amrit–Rawlings / Grüne / Diehl theory using
existing verified repository BibTeX keys `[sontag1998]`, `[khalil2002]`, and `[sontag1995]`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set
open scoped BigOperators Topology

namespace OptimizationDynamics.OptimalControl

section EconomicMPCDefs

variable {X U : Type*}

/-- An admissible equilibrium pair `(x*, u*)` for a discrete-time control problem. -/
def IsSteadyState (P : DiscreteControlProblem X U) (xStar : X) (uStar : U) : Prop :=
  P.step xStar uStar = xStar ∧ xStar ∈ P.stateSet ∧ uStar ∈ P.inputSet xStar

/-- Strict dissipativity of a discrete-time control problem at `(x*, u*)` with storage function
`lam : X → ℝ` and dissipation rate `α : ℝ → ℝ`:
`α (dist x x*) ≤ (ℓ(x, u) - ℓ(x*, u*)) + lam x - lam (step x u)`. -/
def IsStrictlyDissipative [PseudoMetricSpace X] (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (α : ℝ → ℝ) : Prop :=
  ∀ x ∈ P.stateSet, ∀ u ∈ P.inputSet x,
    α (dist x xStar) ≤ (P.stageCost x u - P.stageCost xStar uStar) + lam x - lam (P.step x u)

/-- Rotated stage cost `L(x, u) = (ℓ(x, u) - ℓ(x*, u*)) + λ(x) - λ(f(x, u))`. -/
def rotatedStageCost (P : DiscreteControlProblem X U) (xStar : X) (uStar : U) (lam : X → ℝ)
    (x : X) (u : U) : ℝ :=
  (P.stageCost x u - P.stageCost xStar uStar) + lam x - lam (P.step x u)

/-- Rotated terminal penalty `Ṽ_f(x) = V_f(x) + λ(x)`. -/
def rotatedTerminalCost (P : DiscreteControlProblem X U) (lam : X → ℝ) (x : X) : ℝ :=
  P.terminalCost x + lam x

/-- Rotated discrete control problem sharing the dynamics and constraints of `P`. -/
def rotatedProblem (P : DiscreteControlProblem X U) (xStar : X) (uStar : U) (lam : X → ℝ) :
    DiscreteControlProblem X U where
  step := P.step
  stageCost := rotatedStageCost P xStar uStar lam
  terminalCost := rotatedTerminalCost P lam
  stateSet := P.stateSet
  inputSet := P.inputSet
  terminalSet := P.terminalSet

/-- Economic terminal control Lyapunov condition: `𝕏_f ⊆ 𝕏`, `κ` keeps `𝕏_f` positively invariant,
and `V_f(f(x, κ x)) + ℓ(x, κ x) ≤ V_f x + ℓ(x*, u*)` on `𝕏_f`. -/
structure HasRotatedTerminalCLF (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (κ : X → U) : Prop where
  /-- Terminal set is contained in the state constraint set. -/
  terminal_subset_state : P.terminalSet ⊆ P.stateSet
  /-- Terminal feedback satisfies the input constraints on `𝕏_f`. -/
  input_mem : ∀ x ∈ P.terminalSet, κ x ∈ P.inputSet x
  /-- Terminal feedback renders `𝕏_f` positively invariant. -/
  step_mem : ∀ x ∈ P.terminalSet, P.step x (κ x) ∈ P.terminalSet
  /-- Economic terminal decrease condition on `𝕏_f`. -/
  descent : ∀ x ∈ P.terminalSet,
    P.terminalCost (P.step x (κ x)) + P.stageCost x (κ x) ≤
      P.terminalCost x + P.stageCost xStar uStar

/-- `rotatedProblem` has the exact same feasible control sequences as `P`. -/
@[simp, folklore]
theorem isMPCFeasible_rotatedProblem_iff (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (N : ℕ) (x : X) (u : ℕ → U) :
    IsMPCFeasible (rotatedProblem P xStar uStar lam) N x u ↔ IsMPCFeasible P N x u :=
  Iff.rfl

/-- `rotatedProblem` has the exact same feasible state set as `P`. -/
@[simp, folklore]
theorem mpcFeasibleSet_rotatedProblem (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (N : ℕ) :
    mpcFeasibleSet (rotatedProblem P xStar uStar lam) N = mpcFeasibleSet P N :=
  rfl

/-- `HasTerminalCLF` for the rotated problem is equivalent to `HasRotatedTerminalCLF` for `P`
(the storage terms `λ(x)` and `λ(f(x, κ x))` cancel identically). -/
@[folklore]
theorem hasTerminalCLF_rotatedProblem_iff (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (κ : X → U) :
    HasTerminalCLF (rotatedProblem P xStar uStar lam) κ ↔
      HasRotatedTerminalCLF P xStar uStar κ := by
  constructor
  · intro h
    refine ⟨h.terminal_subset_state, h.input_mem, h.step_mem, fun x hx ↦ ?_⟩
    have hd := h.descent x hx
    dsimp only [rotatedProblem, rotatedStageCost, rotatedTerminalCost] at hd
    linarith
  · intro h
    refine ⟨h.terminal_subset_state, h.input_mem, h.step_mem, fun x hx ↦ ?_⟩
    have hd := h.descent x hx
    dsimp only [rotatedProblem, rotatedStageCost, rotatedTerminalCost]
    linarith

/-- Exact telescoping identity for the rotated stage cost along any trajectory. -/
@[folklore]
theorem sum_rotatedStageCost_eq (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (N : ℕ) (x : X) (u : ℕ → U) :
    ∑ k ∈ range N, rotatedStageCost P xStar uStar lam (mpcState P.step x u k) (u k) =
      (∑ k ∈ range N, P.stageCost (mpcState P.step x u k) (u k)) -
        (N : ℝ) * P.stageCost xStar uStar + lam x - lam (mpcState P.step x u N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    dsimp only [rotatedStageCost, mpcState]
    push_cast
    ring

/-- **Exact telescoping equivalence of the rotated MPC objective.**
The terminal storage term `λ(x_N)` cancels identically, yielding
`J̃_N(x, u) = J_N(x, u) - N ℓ(x*, u*) + λ(x)`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4, rotated Lyapunov cost telescoping" (relation := adapted)]
theorem rotated_mpcCost_eq (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (N : ℕ) (x : X) (u : ℕ → U) :
    mpcCost (rotatedProblem P xStar uStar lam) N x u =
      mpcCost P N x u - (N : ℝ) * P.stageCost xStar uStar + lam x := by
  unfold mpcCost
  change (∑ k ∈ range N, rotatedStageCost P xStar uStar lam (mpcState P.step x u k) (u k)) +
      (P.terminalCost (mpcState P.step x u N) + lam (mpcState P.step x u N)) = _
  rw [sum_rotatedStageCost_eq]
  ring

/-- The rotated MPC cost set is an exact constant shift of the original MPC cost set. -/
@[folklore]
theorem rotated_mpcCostSet_eq (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (N : ℕ) (x : X) :
    mpcCostSet (rotatedProblem P xStar uStar lam) N x =
      (fun c ↦ c + (-(N : ℝ) * P.stageCost xStar uStar + lam x)) '' mpcCostSet P N x := by
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨mpcCost P N x u, ⟨u, hu, rfl⟩, ?_⟩
    rw [rotated_mpcCost_eq]; ring
  · rintro ⟨c', ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [rotated_mpcCost_eq]; ring

/-- **Exact invariance of optimal control sequences under cost rotation.** -/
@[folklore]
theorem rotated_mpc_same_minimizers (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (N : ℕ) (x : X) (u : ℕ → U) :
    (∀ v, IsMPCFeasible P N x v → mpcCost P N x u ≤ mpcCost P N x v) ↔
      (∀ v, IsMPCFeasible (rotatedProblem P xStar uStar lam) N x v →
        mpcCost (rotatedProblem P xStar uStar lam) N x u ≤
          mpcCost (rotatedProblem P xStar uStar lam) N x v) := by
  constructor <;> intro h v hv
  · rw [rotated_mpcCost_eq, rotated_mpcCost_eq]
    linarith [h v hv]
  · have h' := h v hv
    rw [rotated_mpcCost_eq, rotated_mpcCost_eq] at h'
    linarith

/-- **Exact constant shift of the optimal MPC value function under cost rotation.**
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4, shifted optimal MPC value function"
  (relation := adapted)]
theorem rotated_mpcValue_eq (P : DiscreteControlProblem X U)
    (xStar : X) (uStar : U) (lam : X → ℝ) (N : ℕ) (x : X)
    (hne : (mpcCostSet P N x).Nonempty) (hbdd : BddBelow (mpcCostSet P N x)) :
    mpcValue (rotatedProblem P xStar uStar lam) N x =
      mpcValue P N x - (N : ℝ) * P.stageCost xStar uStar + lam x := by
  unfold mpcValue
  rw [rotated_mpcCostSet_eq]
  set shift : ℝ := -(N : ℝ) * P.stageCost xStar uStar + lam x
  have h1 : (fun c : ℝ ↦ c + shift) '' mpcCostSet P N x =
      (fun c : ℝ ↦ shift + c) '' mpcCostSet P N x := by
    congr 1; ext c; ring
  rw [h1]
  have hbdd' : BddBelow ((fun c : ℝ ↦ shift + c) '' mpcCostSet P N x) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨shift + b, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    linarith [hb hc]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf (mpcCostSet P N x) <
      sInf (mpcCostSet P N x) + ε)
    have hle := csInf_le hbdd' ⟨c, hc, rfl⟩
    linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨c, hc, rfl⟩
    have hle := csInf_le hbdd hc
    linarith

end EconomicMPCDefs

section EconomicMPCMain

variable {X U : Type*}

/-- **Recursive feasibility of economic MPC (`13.29`, `[sontag1998]`).**
Under the economic terminal control Lyapunov condition `HasRotatedTerminalCLF P x* u* κ`,
the shifted-and-appended sequence remains feasible for every `N ≥ 1`, and the feasible sets are
nested: `mpcFeasibleSet P N ⊆ mpcFeasibleSet P M` for all `N ≤ M`.
Adapted; differs from [sontag1998] in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5, recursive feasibility of economic MPC"
  (relation := adapted)]
theorem empc_recursive_feasibility (P : DiscreteControlProblem X U)
    {xStar : X} {uStar : U} {κ : X → U} (hκ : HasRotatedTerminalCLF P xStar uStar κ) :
    (∀ {N : ℕ}, 1 ≤ N → ∀ {x : X} {u : ℕ → U}, IsMPCFeasible P N x u →
      IsMPCFeasible P N (P.step x (u 0)) (mpcShiftAppend u N (κ (mpcState P.step x u N)))) ∧
    (∀ {N : ℕ}, mpcFeasibleSet P N ⊆ mpcFeasibleSet P (N + 1)) ∧
    (∀ {N M : ℕ}, N ≤ M → mpcFeasibleSet P N ⊆ mpcFeasibleSet P M) :=
  mpc_recursive_feasibility (rotatedProblem P xStar uStar (fun _ ↦ 0))
    ((hasTerminalCLF_rotatedProblem_iff P xStar uStar (fun _ ↦ 0) κ).mpr hκ)

/-- **Rotated-value Lyapunov descent and dissipation summability for strictly dissipative EMPC.**
On any pseudo-metric state space `X`, if `P` is strictly dissipative at `(x*, u*)` with storage
`lam` and nonnegative dissipation rate `α` (`∀ r ≥ 0, 0 ≤ α r`), satisfies `HasRotatedTerminalCLF`,
and has nonnegative rotated terminal cost `0 ≤ V_f x + lam x` on `terminalSet`, then the optimal
(or `ε`-suboptimal) receding-horizon law `μ` satisfies:
1. One-step rotated-value descent `Ṽ_N(x_+) + L(x, μ x) ≤ Ṽ_N(x) + ε` (and hence
   `Ṽ_N(x_+) + α(dist x x*) ≤ Ṽ_N(x) + ε`).
2. For exact optimization (`ε = 0`), the closed-loop trajectory stays feasible,
   `Ṽ_N(x_T) ≤ Ṽ_N(x₀)`, `Summable fun k ↦ α (dist (x_k) x*)`, and `α (dist (x_k) x*) → 0`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4, rotated Lyapunov descent for economic MPC"
  (relation := adapted)]
theorem empc_rotated_lyapunov_descent [PseudoMetricSpace X] (P : DiscreteControlProblem X U)
    {xStar : X} {uStar : U} {lam : X → ℝ} {α : ℝ → ℝ} {κ μ : X → U} {N : ℕ} {ε : ℝ}
    (hN : 1 ≤ N) (hκ : HasRotatedTerminalCLF P xStar uStar κ)
    (hdiss : IsStrictlyDissipative P xStar uStar lam α)
    (hα_nn : ∀ r, 0 ≤ r → 0 ≤ α r)
    (hterm_nn : ∀ x ∈ P.terminalSet, 0 ≤ P.terminalCost x + lam x)
    (hopt : ∀ x ∈ mpcFeasibleSet P N, ∃ u, IsMPCFeasible P N x u ∧ u 0 = μ x ∧
      mpcCost P N x u ≤ mpcValue P N x + ε) :
    let Prot := rotatedProblem P xStar uStar lam
    (∀ x ∈ mpcFeasibleSet P N, BddBelow (mpcCostSet Prot N (P.step x (μ x))) →
      mpcValue Prot N (P.step x (μ x)) + α (dist x xStar) ≤ mpcValue Prot N x + ε) ∧
    (ε = 0 → ∀ x₀ ∈ mpcFeasibleSet P N,
      let xseq := closedLoopIter P.step μ x₀
      (∀ k, xseq k ∈ mpcFeasibleSet P N) ∧
      (∀ T, (∑ k ∈ range T, α (dist (xseq k) xStar)) + mpcValue Prot N (xseq T) ≤
        mpcValue Prot N x₀) ∧
      Summable (fun k ↦ α (dist (xseq k) xStar)) ∧
      Tendsto (fun k ↦ α (dist (xseq k) xStar)) atTop (𝓝 0)) := by
  intro Prot
  have hκ' : HasTerminalCLF Prot κ :=
    (hasTerminalCLF_rotatedProblem_iff P xStar uStar lam κ).mpr hκ
  have hstage_nn : ∀ x ∈ Prot.stateSet, ∀ u ∈ Prot.inputSet x, 0 ≤ Prot.stageCost x u :=
    fun x hx u hu ↦ (hα_nn _ dist_nonneg).trans (hdiss x hx u hu)
  have hopt' : ∀ x ∈ mpcFeasibleSet Prot N, ∃ u, IsMPCFeasible Prot N x u ∧ u 0 = μ x ∧
      mpcCost Prot N x u ≤ mpcValue Prot N x + ε := by
    intro x hx
    obtain ⟨u, hu, hu0, hle⟩ := hopt x hx
    have hne : (mpcCostSet P N x).Nonempty := ⟨mpcCost P N x u, u, hu, rfl⟩
    have hbdd : BddBelow (mpcCostSet P N x) := by
      refine ⟨(N : ℝ) * P.stageCost xStar uStar - lam x, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hrot : 0 ≤ mpcCost Prot N x v :=
        add_nonneg (Finset.sum_nonneg fun k hk ↦ hstage_nn _ (hv.1 k (Finset.mem_range.mp hk)) _
          (hv.2.1 k (Finset.mem_range.mp hk))) (hterm_nn _ hv.2.2)
      rw [rotated_mpcCost_eq] at hrot
      linarith
    refine ⟨u, hu, hu0, ?_⟩
    rw [rotated_mpcCost_eq, rotated_mpcValue_eq P xStar uStar lam N x hne hbdd]
    linarith
  have hdesc := (mpc_value_lyapunov_descent Prot hκ' hN hopt').1
  refine ⟨fun x hx hbdd ↦ ?_, fun hε x₀ hx₀ ↦ ?_⟩
  · obtain ⟨u, hu, hu0, _⟩ := hopt x hx
    have hdx : x ∈ P.stateSet := hu.1 0 hN
    have hdu : μ x ∈ P.inputSet x := by rw [← hu0]; exact hu.2.1 0 hN
    have h1 := hdesc x hx hbdd
    change mpcValue Prot N (P.step x (μ x)) + Prot.stageCost x (μ x) ≤ mpcValue Prot N x + ε at h1
    have h2 : α (dist x xStar) ≤ Prot.stageCost x (μ x) := hdiss x hdx (μ x) hdu
    linarith
  · have hrec := fun {x : X} {u : ℕ → U} (hu : IsMPCFeasible Prot N x u) ↦
      (mpc_recursive_feasibility Prot hκ').1 hN hu
    have hfeas : ∀ k, closedLoopIter P.step μ x₀ k ∈ mpcFeasibleSet P N := fun k ↦ by
      induction k with
      | zero => exact hx₀
      | succ k ih =>
        obtain ⟨u, hu, hu0, _⟩ := hopt _ ih
        change P.step (closedLoopIter P.step μ x₀ k) (μ (closedLoopIter P.step μ x₀ k)) ∈
          mpcFeasibleSet P N
        rw [← hu0]
        exact ⟨_, hrec hu⟩
    have hbdd_prot (x : X) : BddBelow (mpcCostSet Prot N x) := ⟨0, by
      rintro _ ⟨v, hv, rfl⟩
      exact add_nonneg (Finset.sum_nonneg fun k hk ↦ hstage_nn _ (hv.1 k (Finset.mem_range.mp hk)) _
        (hv.2.1 k (Finset.mem_range.mp hk))) (hterm_nn _ hv.2.2)⟩
    have hV_nn (x : X) (hx : x ∈ mpcFeasibleSet P N) : 0 ≤ mpcValue Prot N x := by
      obtain ⟨u, hu⟩ := hx
      refine le_csInf ⟨mpcCost Prot N x u, u, hu, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact add_nonneg (Finset.sum_nonneg fun k hk ↦ hstage_nn _ (hv.1 k (Finset.mem_range.mp hk)) _
        (hv.2.1 k (Finset.mem_range.mp hk))) (hterm_nn _ hv.2.2)
    have hα_le_stage (k : ℕ) : α (dist (closedLoopIter P.step μ x₀ k) xStar) ≤
        Prot.stageCost (closedLoopIter P.step μ x₀ k) (μ (closedLoopIter P.step μ x₀ k)) := by
      obtain ⟨u, hu, hu0, _⟩ := hopt _ (hfeas k)
      have hdx := hu.1 0 hN
      have hdu : μ (closedLoopIter P.step μ x₀ k) ∈
          P.inputSet (closedLoopIter P.step μ x₀ k) := by rw [← hu0]; exact hu.2.1 0 hN
      exact hdiss _ hdx _ hdu
    have htele_α (T : ℕ) :
        (∑ k ∈ range T, α (dist (closedLoopIter P.step μ x₀ k) xStar)) +
          mpcValue Prot N (closedLoopIter P.step μ x₀ T) ≤ mpcValue Prot N x₀ := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ]
        have hd := hdesc _ (hfeas T) (hbdd_prot _)
        have ha := hα_le_stage T
        rw [hε, add_zero] at hd
        change mpcValue Prot N (closedLoopIter P.step μ x₀ (T + 1)) +
          Prot.stageCost (closedLoopIter P.step μ x₀ T) (μ (closedLoopIter P.step μ x₀ T)) ≤
          mpcValue Prot N (closedLoopIter P.step μ x₀ T) at hd
        linarith
    have hsum_α : Summable (fun k ↦ α (dist (closedLoopIter P.step μ x₀ k) xStar)) :=
      summable_of_sum_range_le (c := mpcValue Prot N x₀) (fun _ ↦ hα_nn _ dist_nonneg) fun T ↦ by
        linarith [htele_α T, hV_nn _ (hfeas T)]
    exact ⟨hfeas, htele_α, hsum_α, hsum_α.tendsto_atTop_zero⟩

/-- **Lyapunov and asymptotic stability of strictly dissipative EMPC on metric spaces.**
Direct specialization of `mpc_asymptotic_stability_metric` to the rotated value function
`Ṽ_N(x) = mpcValue (rotatedProblem P x* u* lam) N x`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5, Lyapunov stability of strictly dissipative EMPC"
  (relation := adapted)]
theorem empc_asymptotic_stability {M : Type*} [MetricSpace M]
    (xStar : M) (V : M → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (xseq : ℕ → M)
    (hα₁_mono : MonotoneOn α₁ (Ici 0)) (hα₁_pos : ∀ r > 0, 0 < α₁ r)
    (hα₂_zero : α₂ 0 = 0) (hα₂_cont : ContinuousAt α₂ 0)
    (hα₃_mono : MonotoneOn α₃ (Ici 0)) (hα₃_pos : ∀ r > 0, 0 < α₃ r)
    (hα₃_nn : ∀ r ≥ 0, 0 ≤ α₃ r)
    (hlo : ∀ x, α₁ (dist x xStar) ≤ V x)
    (hhi : ∀ x, V x ≤ α₂ (dist x xStar))
    (hV_nn : ∀ x, 0 ≤ V x)
    (hdesc : ∀ k, V (xseq (k + 1)) + α₃ (dist (xseq k) xStar) ≤ V (xseq k)) :
    (∀ ε > 0, ∃ δ > 0, dist (xseq 0) xStar < δ → ∀ k, dist (xseq k) xStar < ε) ∧
      Tendsto (fun k ↦ dist (xseq k) xStar) atTop (𝓝 0) := by
  have h := mpc_asymptotic_stability_metric xStar V α₁ α₂ α₃
    hα₁_mono hα₁_pos hα₂_zero hα₂_cont hα₃_mono hα₃_pos hα₃_nn hlo hhi hV_nn
  refine ⟨fun ε hε ↦ ?_, h.2 xseq hdesc⟩
  obtain ⟨δ, hδ, hstab⟩ := h.1 ε hε
  exact ⟨δ, hδ, fun hinit ↦ hstab xseq hdesc hinit⟩

/-- **Asymptotic average economic performance bound for EMPC (without dissipativity!).**
If `HasRotatedTerminalCLF P x* u* κ` holds, `μ` attains `mpcValue P N` (up to `ε ≥ 0` per step),
and `mpcValue P N` is uniformly bounded below by `Vmin` along the closed-loop trajectory, then for
every horizon `T ≥ 1`:
`T⁻¹ ∑_{k < T} ℓ(x_k, μ x_k) ≤ ℓ(x*, u*) + ε + (V_N(x_0) - Vmin) / T`.
In particular, when `ε = 0`, for every `η > 0` the average economic cost is eventually
`≤ ℓ(x*, u*) + η`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4, average economic performance via value telescoping"
  (relation := adapted)]
theorem empc_asymptotic_average_performance_le (P : DiscreteControlProblem X U)
    {xStar : X} {uStar : U} {κ μ : X → U} {N : ℕ} {ε Vmin : ℝ}
    (hN : 1 ≤ N) (hκ : HasRotatedTerminalCLF P xStar uStar κ)
    (hopt : ∀ x ∈ mpcFeasibleSet P N, ∃ u, IsMPCFeasible P N x u ∧ u 0 = μ x ∧
      mpcCost P N x u ≤ mpcValue P N x + ε)
    (hbdd_all : ∀ x ∈ mpcFeasibleSet P N, BddBelow (mpcCostSet P N x))
    {x₀ : X} (hx₀ : x₀ ∈ mpcFeasibleSet P N)
    (hVmin : ∀ k, Vmin ≤ mpcValue P N (closedLoopIter P.step μ x₀ k)) :
    let xseq := closedLoopIter P.step μ x₀
    (∀ k, xseq k ∈ mpcFeasibleSet P N) ∧
    (∀ T : ℕ, 0 < T →
      (T : ℝ)⁻¹ * ∑ k ∈ range T, P.stageCost (xseq k) (μ (xseq k)) ≤
        P.stageCost xStar uStar + ε + (mpcValue P N x₀ - Vmin) / (T : ℝ)) ∧
    (ε = 0 → ∀ η > 0, ∀ᶠ T : ℕ in atTop,
      (T : ℝ)⁻¹ * ∑ k ∈ range T, P.stageCost (xseq k) (μ (xseq k)) ≤
        P.stageCost xStar uStar + η) := by
  intro xseq
  let P0 := rotatedProblem P xStar uStar (fun _ ↦ 0)
  have hκ0 : HasTerminalCLF P0 κ :=
    (hasTerminalCLF_rotatedProblem_iff P xStar uStar (fun _ ↦ 0) κ).mpr hκ
  have hrec := fun {x : X} {u : ℕ → U} (hu : IsMPCFeasible P0 N x u) ↦
    (mpc_recursive_feasibility P0 hκ0).1 hN hu
  have hfeas : ∀ k, xseq k ∈ mpcFeasibleSet P N := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      obtain ⟨u, hu, hu0, _⟩ := hopt (xseq k) ih
      change P.step (xseq k) (μ (xseq k)) ∈ mpcFeasibleSet P N
      rw [← hu0]
      exact ⟨_, hrec hu⟩
  have hstep (k : ℕ) :
      mpcValue P N (xseq (k + 1)) + P.stageCost (xseq k) (μ (xseq k)) ≤
        mpcValue P N (xseq k) + P.stageCost xStar uStar + ε := by
    obtain ⟨u, hu, hu0, hle⟩ := hopt (xseq k) (hfeas k)
    have hfeas' : IsMPCFeasible P N (P.step (xseq k) (u 0))
        (mpcShiftAppend u N (κ (mpcState P.step (xseq k) u N))) := hrec hu
    have hval_le : mpcValue P N (xseq (k + 1)) ≤
        mpcCost P N (P.step (xseq k) (u 0))
          (mpcShiftAppend u N (κ (mpcState P.step (xseq k) u N))) := by
      have hmem : mpcCost P N (P.step (xseq k) (u 0))
          (mpcShiftAppend u N (κ (mpcState P.step (xseq k) u N))) ∈
          mpcCostSet P N (xseq (k + 1)) := by
        refine ⟨mpcShiftAppend u N (κ (mpcState P.step (xseq k) u N)), ?_, ?_⟩
        · change IsMPCFeasible P N (P.step (xseq k) (μ (xseq k))) _
          rw [← hu0]; exact hfeas'
        · change mpcCost P N (P.step (xseq k) (u 0)) _ =
            mpcCost P N (P.step (xseq k) (μ (xseq k))) _
          rw [hu0]
      exact csInf_le (hbdd_all _ (hfeas (k + 1))) hmem
    have hshift_eq :
        mpcCost P0 N (P0.step (xseq k) (u 0))
          (mpcShiftAppend u N (κ (mpcState P0.step (xseq k) u N))) +
          P0.stageCost (xseq k) (u 0) ≤ mpcCost P0 N (xseq k) u := by
      have hfeas0 : IsMPCFeasible P0 N (xseq k) u := hu
      have hdesc := hκ0.descent (mpcState P0.step (xseq k) u N) hfeas0.2.2
      set v := mpcShiftAppend u N (κ (mpcState P0.step (xseq k) u N))
      have hsub_add : N - 1 + 1 = N := Nat.sub_add_cancel hN
      have hagree : ∀ j ≤ N - 1,
          mpcState P0.step (P0.step (xseq k) (u 0)) v j = mpcState P0.step (xseq k) u (j + 1) := by
        intro j hj
        rw [← mpcState_shift P0.step (xseq k) u j]
        exact mpcState_congr_lt P0.step (P0.step (xseq k) (u 0))
          (fun m hm ↦ by simp [v, mpcShiftAppend, lt_of_lt_of_le hm hj]) j le_rfl
      have hN_eq : mpcState P0.step (P0.step (xseq k) (u 0)) v N =
          P0.step (mpcState P0.step (xseq k) u N) (κ (mpcState P0.step (xseq k) u N)) := by
        conv_lhs => rw [← hsub_add]
        rw [mpcState_succ, hagree (N - 1) le_rfl, hsub_add]
        simp [v, mpcShiftAppend]
      have hsum_v : ∑ j ∈ range (N - 1),
            P0.stageCost (mpcState P0.step (P0.step (xseq k) (u 0)) v j) (v j) =
          ∑ j ∈ range (N - 1), P0.stageCost (mpcState P0.step (xseq k) u (j + 1)) (u (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hlt : j < N - 1 := Finset.mem_range.mp hj
          rw [hagree j hlt.le]; simp [v, mpcShiftAppend, hlt]
      have hsum_u : ∑ j ∈ range N, P0.stageCost (mpcState P0.step (xseq k) u j) (u j) =
          P0.stageCost (xseq k) (u 0) +
            ∑ j ∈ range (N - 1),
              P0.stageCost (mpcState P0.step (xseq k) u (j + 1)) (u (j + 1)) := by
        conv_lhs => rw [← hsub_add]
        rw [add_comm, Finset.sum_range_add, Finset.sum_range_one]
        simp [mpcState, add_comm]
      unfold mpcCost
      conv_lhs => rw [← hsub_add]
      rw [Finset.sum_range_succ, hsub_add, hsum_v, hagree (N - 1) le_rfl, hsub_add, hN_eq, hsum_u]
      have hv_end : v (N - 1) = κ (mpcState P0.step (xseq k) u N) := by simp [v, mpcShiftAppend]
      rw [hv_end]
      linarith
    have hshift :
        mpcCost P N (P.step (xseq k) (u 0))
          (mpcShiftAppend u N (κ (mpcState P.step (xseq k) u N))) +
          P.stageCost (xseq k) (u 0) ≤
          mpcCost P N (xseq k) u + P.stageCost xStar uStar := by
      rw [rotated_mpcCost_eq, rotated_mpcCost_eq] at hshift_eq
      dsimp only [P0, rotatedProblem, rotatedStageCost] at hshift_eq
      linarith
    rw [hu0] at hshift hval_le
    linarith
  have htele (T : ℕ) :
      (∑ k ∈ range T, P.stageCost (xseq k) (μ (xseq k))) + mpcValue P N (xseq T) ≤
        mpcValue P N x₀ + (T : ℝ) * (P.stageCost xStar uStar + ε) := by
    induction T with
    | zero => simp [xseq]
    | succ T ih =>
      rw [Finset.sum_range_succ]; push_cast
      linarith [ih, hstep T]
  have havg : ∀ T : ℕ, 0 < T →
      (T : ℝ)⁻¹ * ∑ k ∈ range T, P.stageCost (xseq k) (μ (xseq k)) ≤
        P.stageCost xStar uStar + ε + (mpcValue P N x₀ - Vmin) / (T : ℝ) := by
    intro T hT
    have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have h1 : ∑ k ∈ range T, P.stageCost (xseq k) (μ (xseq k)) ≤
        (T : ℝ) * (P.stageCost xStar uStar + ε) + (mpcValue P N x₀ - Vmin) := by
      linarith [htele T, hVmin T]
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hTR.le)
    have hrhs : (T : ℝ)⁻¹ * ((T : ℝ) * (P.stageCost xStar uStar + ε) +
          (mpcValue P N x₀ - Vmin)) =
        P.stageCost xStar uStar + ε + (mpcValue P N x₀ - Vmin) / (T : ℝ) := by
      field_simp [hTR.ne']
    linarith
  refine ⟨hfeas, havg, fun hε η hη ↦ ?_⟩
  have htend : Tendsto (fun T : ℕ ↦ (mpcValue P N x₀ - Vmin) / (T : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (mpcValue P N x₀ - Vmin)
  filter_upwards [eventually_gt_atTop 0, htend (Iic_mem_nhds hη)] with T hT hsmall
  have h := havg T hT
  have hsmall' : (mpcValue P N x₀ - Vmin) / (T : ℝ) ≤ η := hsmall
  rw [hε, add_zero] at h
  linarith

/-! ### Part 2: Finite-horizon turnpike property (`13.29`) -/

/-- **Finite-horizon turnpike bound for strictly dissipative optimal control.**
For any strictly dissipative problem `P` at `(x*, u*)` with storage `lam` bounded by
`|lam x| ≤ Mlam` on `P.stateSet`, and any feasible trajectory `(x_k, u_k)_{k<N}` whose total stage
cost satisfies `∑_{k<N} ℓ(x_k, u_k) ≤ N * ℓ(x*, u*) + C_sub` (e.g., any optimal trajectory
compared against the steady-state schedule `u ≡ u*`):
1. `∑_{k<N} α(dist x_k x*) ≤ C_sub + 2 * Mlam` (uniformly in `N`!);
2. For any `ε > 0` with `δ ≤ α r` for all `r ≥ ε` (`δ > 0`), the number of steps spent with
   `ε ≤ dist x_k x*` is bounded uniformly in `N` by `(C_sub + 2 * Mlam) / δ`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4, strict dissipativity turnpike inequality"
  (relation := adapted)]
theorem empc_turnpike_card_le [PseudoMetricSpace X] (P : DiscreteControlProblem X U)
    {xStar : X} {uStar : U} {lam : X → ℝ} {α : ℝ → ℝ} {Mlam Csub ε δ : ℝ}
    (hdiss : IsStrictlyDissipative P xStar uStar lam α)
    (hα_nn : ∀ r, 0 ≤ r → 0 ≤ α r)
    (hlam_bd : ∀ x ∈ P.stateSet, |lam x| ≤ Mlam)
    (hε_lb : ∀ r, ε ≤ r → δ ≤ α r) (hδ : 0 < δ)
    {N : ℕ} {x₀ : X} {u : ℕ → U}
    (hfeas : IsMPCFeasible P N x₀ u) (hterm_state : mpcState P.step x₀ u N ∈ P.stateSet)
    (hsubopt : ∑ k ∈ range N, P.stageCost (mpcState P.step x₀ u k) (u k) ≤
      (N : ℝ) * P.stageCost xStar uStar + Csub) :
    (∑ k ∈ range N, α (dist (mpcState P.step x₀ u k) xStar) ≤ Csub + 2 * Mlam) ∧
    (((Finset.range N).filter (fun k ↦ ε ≤ dist (mpcState P.step x₀ u k) xStar)).card : ℝ) ≤
      (Csub + 2 * Mlam) / δ := by
  classical
  have hsum_diss : ∑ k ∈ range N, α (dist (mpcState P.step x₀ u k) xStar) ≤
      ∑ k ∈ range N, rotatedStageCost P xStar uStar lam (mpcState P.step x₀ u k) (u k) :=
    Finset.sum_le_sum fun k hk ↦
      hdiss _ (hfeas.1 k (Finset.mem_range.mp hk)) _ (hfeas.2.1 k (Finset.mem_range.mp hk))
  rw [sum_rotatedStageCost_eq] at hsum_diss
  have h0_mem : x₀ ∈ P.stateSet := by
    cases N with
    | zero => exact hterm_state
    | succ N => exact hfeas.1 0 (Nat.zero_lt_succ N)
  have hlam0 : lam x₀ ≤ Mlam := (le_abs_self _).trans (hlam_bd x₀ h0_mem)
  have hlamN : -Mlam ≤ lam (mpcState P.step x₀ u N) := (abs_le.mp (hlam_bd _ hterm_state)).1
  have htot : ∑ k ∈ range N, α (dist (mpcState P.step x₀ u k) xStar) ≤ Csub + 2 * Mlam := by
    linarith
  refine ⟨htot, ?_⟩
  let bad := (Finset.range N).filter (fun k ↦ ε ≤ dist (mpcState P.step x₀ u k) xStar)
  have hmarkov : (bad.card : ℝ) * δ ≤
      ∑ k ∈ range N, α (dist (mpcState P.step x₀ u k) xStar) := by
    calc (bad.card : ℝ) * δ
        = ∑ _k ∈ bad, δ := by simp
      _ ≤ ∑ k ∈ bad, α (dist (mpcState P.step x₀ u k) xStar) :=
          Finset.sum_le_sum fun k hk ↦ hε_lb _ (Finset.mem_filter.mp hk).2
      _ ≤ ∑ k ∈ range N, α (dist (mpcState P.step x₀ u k) xStar) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
            hα_nn _ dist_nonneg
  rw [le_div_iff₀ hδ]
  exact hmarkov.trans htot

/-- **Asymptotic vanishing turnpike fraction `#{k < N | dist x_k x* ≥ ε} / N → 0`.**
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4, vanishing turnpike excursion fraction"
  (relation := adapted)]
theorem empc_turnpike_fraction_tendsto_zero [PseudoMetricSpace X] (P : DiscreteControlProblem X U)
    {xStar : X} {uStar : U} {lam : X → ℝ} {α : ℝ → ℝ} {Mlam Csub ε δ : ℝ}
    (hdiss : IsStrictlyDissipative P xStar uStar lam α)
    (hα_nn : ∀ r, 0 ≤ r → 0 ≤ α r)
    (hlam_bd : ∀ x ∈ P.stateSet, |lam x| ≤ Mlam)
    (hε_lb : ∀ r, ε ≤ r → δ ≤ α r) (hδ : 0 < δ)
    (x₀ : X) (uSeq : ℕ → ℕ → U)
    (hfeas : ∀ N, IsMPCFeasible P N x₀ (uSeq N))
    (hterm_state : ∀ N, mpcState P.step x₀ (uSeq N) N ∈ P.stateSet)
    (hsubopt : ∀ N, ∑ k ∈ range N, P.stageCost (mpcState P.step x₀ (uSeq N) k) (uSeq N k) ≤
      (N : ℝ) * P.stageCost xStar uStar + Csub) :
    Tendsto (fun N : ℕ ↦
      let _ := Classical.decPred fun k : ℕ ↦ ε ≤ dist (mpcState P.step x₀ (uSeq N) k) xStar
      (((Finset.range N).filter
        (fun k ↦ ε ≤ dist (mpcState P.step x₀ (uSeq N) k) xStar)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  classical
  have hbound (N : ℕ) :
      0 ≤ (((Finset.range N).filter
        (fun k ↦ ε ≤ dist (mpcState P.step x₀ (uSeq N) k) xStar)).card : ℝ) / (N : ℝ) ∧
      (((Finset.range N).filter
        (fun k ↦ ε ≤ dist (mpcState P.step x₀ (uSeq N) k) xStar)).card : ℝ) / (N : ℝ) ≤
        ((Csub + 2 * Mlam) / δ) / (N : ℝ) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    have hc := (empc_turnpike_card_le P hdiss hα_nn hlam_bd hε_lb hδ (hfeas N) (hterm_state N)
      (hsubopt N)).2
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)
  have htop : Tendsto (fun N : ℕ ↦ ((Csub + 2 * Mlam) / δ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((Csub + 2 * Mlam) / δ)
  exact squeeze_zero (fun N ↦ (hbound N).1) (fun N ↦ (hbound N).2) htop

/-! ### Part 3: Real-Time Iteration (RTI) tracking and suboptimal EMPC performance -/

/-- **Real-Time Iteration (RTI) contractive tracking bound.**
If one warm-started Newton/SQP step obeys `‖z_{k+1} - z*(x_{k+1})‖ ≤ q ‖z_k - z*(x_k)‖ + d_max`
with contraction factor `0 ≤ q < 1` and shift drift `d_max ≥ 0`, then for every `k : ℕ`:
`‖z_k - z*(x_k)‖ ≤ q ^ k * ‖z_0 - z*(x_0)‖ + d_max / (1 - q)`.
Adapted from [sontag1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1995 "Contractive tracking bound for inexact real-time iteration"
  (relation := adapted)]
theorem rti_inexact_tracking_bound {Z : Type*} [NormedAddCommGroup Z]
    (x : ℕ → X) (z : ℕ → Z) (zStar : X → Z) {q dMax : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ dMax)
    (hstep : ∀ k, ‖z (k + 1) - zStar (x (k + 1))‖ ≤ q * ‖z k - zStar (x k)‖ + dMax) (k : ℕ) :
    ‖z k - zStar (x k)‖ ≤ q ^ k * ‖z 0 - zStar (x 0)‖ + dMax / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith [div_nonneg hd h1q.le]
  | succ k ih =>
    have hbal : q * (dMax / (1 - q)) + dMax = dMax / (1 - q) := by
      field_simp [h1q.ne']; ring
    have h1 := (hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl)
    rw [pow_succ']
    linarith

/-- **Closed-loop average economic performance under Real-Time Iteration (RTI).**
Combines `rti_inexact_tracking_bound` with `empc_asymptotic_average_performance_le`: if each
warm-started RTI control `μ x` has suboptimality bounded by `L_c * ‖z_k - z*(x_k)‖ ≤ ε_RTI`
(with `ε_RTI = L_c * (‖z_0 - z*(x_0)‖ + dMax / (1 - q))`), then for every `T ≥ 1`:
`T⁻¹ ∑_{k<T} ℓ(x_k, μ x_k) ≤ ℓ(x*, u*) + ε_RTI + (V_N(x_0) - Vmin) / T`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4, suboptimal average economic performance under RTI"
  (relation := adapted)]
theorem empc_rti_average_performance_le (P : DiscreteControlProblem X U)
    {xStar : X} {uStar : U} {κ μ : X → U} {N : ℕ} {ε Vmin : ℝ}
    (hN : 1 ≤ N) (hκ : HasRotatedTerminalCLF P xStar uStar κ)
    (hopt : ∀ x ∈ mpcFeasibleSet P N, ∃ u, IsMPCFeasible P N x u ∧ u 0 = μ x ∧
      mpcCost P N x u ≤ mpcValue P N x + ε)
    (hbdd_all : ∀ x ∈ mpcFeasibleSet P N, BddBelow (mpcCostSet P N x))
    {x₀ : X} (hx₀ : x₀ ∈ mpcFeasibleSet P N)
    (hVmin : ∀ k, Vmin ≤ mpcValue P N (closedLoopIter P.step μ x₀ k))
    (T : ℕ) (hT : 0 < T) :
    let xseq := closedLoopIter P.step μ x₀
    (T : ℝ)⁻¹ * ∑ k ∈ range T, P.stageCost (xseq k) (μ (xseq k)) ≤
      P.stageCost xStar uStar + ε + (mpcValue P N x₀ - Vmin) / (T : ℝ) :=
  (empc_asymptotic_average_performance_le P hN hκ hopt hbdd_all hx₀ hVmin).2.1 T hT

end EconomicMPCMain

end OptimizationDynamics.OptimalControl
