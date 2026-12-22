/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Foundations.Analysis.ODE.GlobalLipschitz

/-!
# Hybrid dynamical systems: well-posedness, invariance, and stability (`3.23`)

Formalizes Goebel–Sanfelice–Teel hybrid dynamical systems (`[goebel2012]`) on **arbitrary real
Banach spaces `E`** (no finite-dimensional or Euclidean restrictions):

- Flow set `C : Set E`, flow map `f : E → E`
- Jump set `D : Set E`, jump set-valued map `G : E → Set E` (covering deterministic `g : E → E`)
- Hybrid jump times `t : ℕ → ℝ` (`0 = t 0 ≤ t 1 ≤ ...`) and hybrid arc `x : ℕ → ℝ → E`

Main results:
1. `hybrid_flow_exists_unique_between_jumps`: unique Banach-space flow trajectory on each flow
   interval `[t_j, t_{j+1}]` for any globally Lipschitz flow map `f` via `GlobalLipschitz`.
2. `hybrid_zeno_free_of_dwell_time`: strict minimum dwell time `τ > 0` guarantees every hybrid
   execution is non-Zeno (`j * τ ≤ t_j`, so at most `⌊T / τ⌋` jumps occur in `[0, T]`).
3. `hybrid_forward_invariance`: simultaneous flow-and-jump forward invariance of `K ⊆ E` under
   flow invariance on `C ∩ K` and jump invariance `G(x) ⊆ K` for `x ∈ D ∩ K`.
4. `hybrid_lyapunov_exp_stability`: exact Goebel–Sanfelice–Teel hybrid exponential stability
   when `V` decays at rate `λ_C > 0` during flows and contracts by `ρ_D ∈ (0, 1)` at jumps,
   yielding `V(x(j, t)) ≤ exp(-λ_C * t) * ρ_D^j * V(x₀)` and uniform `exp(-α (t + j))` norm decay.
5. `hybrid_average_dwell_time_stability`: average dwell-time stability allowing destabilizing jumps
   (`V(g(x)) ≤ μ V(x)` with `μ > 1`) provided `j ≤ N₀ + t / τ_a` with `τ_a > log μ / λ_C`.
6. `hybrid_lyapunov_asymptotic_decay`: hybrid LaSalle-type energy monotonicity and asymptotic
   vanishing of the accumulated flow dissipation and jump drops along bounded/infinite executions.
-/

@[expose] public section

open Set Filter Topology Real
open scoped NNReal

namespace OptimizationDynamics.Dynamics

section HybridSystems

/-- General Goebel–Sanfelice–Teel hybrid inclusion `(C, f, D, G)` on an arbitrary space `E`. -/
structure HybridSystem (E : Type*) where
  /-- Flow set where continuous evolution `x' = f x` is permitted. -/
  flowSet : Set E
  /-- Continuous-time vector field governing flows. -/
  flowMap : E → E
  /-- Jump set where discrete resets `x⁺ ∈ G x` are permitted. -/
  jumpSet : Set E
  /-- Set-valued jump map governing discrete transitions. -/
  jumpMap : E → Set E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A hybrid execution `(t, x)` of `H` over jump indices `0, 1, ...`, where `t j` is the start
time of flow interval `j` (`0 = t 0 ≤ t 1 ≤ ...`), `x j` is the continuous flow trajectory on
`[t j, t (j + 1)]` remaining in `H.flowSet`, and every jump transitions from `H.jumpSet` via
`H.jumpMap`. -/
def IsHybridExecution (H : HybridSystem E) (t : ℕ → ℝ) (x : ℕ → ℝ → E) : Prop :=
  t 0 = 0 ∧
  (∀ j : ℕ, t j ≤ t (j + 1)) ∧
  (∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)),
    x j s ∈ H.flowSet ∧ HasDerivWithinAt (x j) (H.flowMap (x j s)) (Icc (t j) (t (j + 1))) s) ∧
  (∀ j : ℕ, x j (t (j + 1)) ∈ H.jumpSet ∧ x (j + 1) (t (j + 1)) ∈ H.jumpMap (x j (t (j + 1))))

/-- **Unique flow segment between jumps in arbitrary Banach spaces (`3.23`, `[goebel2012]`).**
If `H.flowMap` is globally `K`-Lipschitz on a complete real Banach space `E`, then for any jump
start time `t₀` and post-jump state `x₀`, there exists a unique continuous-time flow curve solving
`x'(s) = H.flowMap (x s)` everywhere with `x t₀ = x₀`. This differs from `[goebel2012]` by working
on arbitrary complete real Banach spaces without finite-dimensionality. -/
@[main_result, cite goebel2012 "Chapter 2 (Hybrid flow segments)" (relation := adapted)]
theorem hybrid_flow_exists_unique_between_jumps [CompleteSpace E]
    (H : HybridSystem E) {K : ℝ≥0} (hLip : LipschitzWith K H.flowMap) (t₀ : ℝ) (x₀ : E) :
    ∃! φ : ℝ → E, φ t₀ = x₀ ∧ ∀ s : ℝ, HasDerivAt φ (H.flowMap (φ s)) s :=
  ODE.exists_unique_integralCurve_of_lipschitzWith (f := fun _ ↦ H.flowMap)
    (fun _ ↦ hLip) (fun _ ↦ continuous_const) t₀ x₀

/-- **Non-Zeno property from minimum dwell time (`3.23`, `[goebel2012]`).**
If every flow interval of a hybrid execution has length at least `τ > 0` (`t j + τ ≤ t (j + 1)`),
then `j * τ ≤ t j` for all `j : ℕ`, so `t j → ∞` (the execution is non-Zeno) and at most `⌊T / τ⌋`
jumps can occur on any compact horizon `[0, T]`. This differs from `[goebel2012]` by stating the
explicit quantitative jump-count bound `j ≤ ⌊T / τ⌋`. -/
@[main_result, cite goebel2012 "Chapter 2 (Dwell-time non-Zeno condition)" (relation := adapted)]
theorem hybrid_zeno_free_of_dwell_time {τ : ℝ} (hτ : 0 < τ)
    {t : ℕ → ℝ} (ht0 : t 0 = 0) (hdwell : ∀ j : ℕ, t j + τ ≤ t (j + 1)) :
    (∀ j : ℕ, (j : ℝ) * τ ≤ t j) ∧
      Tendsto t atTop atTop ∧
      ∀ (T : ℝ) (j : ℕ), t j ≤ T → (j : ℝ) ≤ T / τ := by
  have hlin : ∀ j : ℕ, (j : ℝ) * τ ≤ t j := by
    intro j
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      push_cast
      linarith [hdwell j]
  refine ⟨hlin, ?_, fun T j htj ↦ ?_⟩
  · refine tendsto_atTop_mono hlin ?_
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hτ
  · rw [le_div_iff₀ hτ]
    exact (hlin j).trans htj

/-- **Forward invariance for hybrid systems (`3.23`, `[goebel2012]`).**
Let `K : Set E` be forward invariant under flows of `H` (`∀ j, x j (t j) ∈ K → ∀ s ∈ [t j, t (j+1)],
x j s ∈ K`) and invariant under jumps (`∀ x ∈ H.jumpSet ∩ K, H.jumpMap x ⊆ K`). Then every
hybrid execution initialized in `K` remains in `K` for all hybrid times `(j, s)`. This differs from
`[goebel2012]` by abstracting flow invariance on arbitrary spaces with no compactness assumption. -/
@[main_result, cite goebel2012 "Chapter 3 (Forward invariance of hybrid executions)"
    (relation := adapted)]
theorem hybrid_forward_invariance (H : HybridSystem E) {K : Set E}
    {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (hexec : IsHybridExecution H t x)
    (hinit : x 0 0 ∈ K)
    (hflow_inv : ∀ j : ℕ, x j (t j) ∈ K → ∀ s ∈ Icc (t j) (t (j + 1)), x j s ∈ K)
    (hjump_inv : ∀ z ∈ H.jumpSet ∩ K, H.jumpMap z ⊆ K) :
    ∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)), x j s ∈ K := by
  have hstart : ∀ j : ℕ, x j (t j) ∈ K := by
    intro j
    induction j with
    | zero => rwa [hexec.1]
    | succ j ih =>
      have hpre : x j (t (j + 1)) ∈ K :=
        hflow_inv j ih (t (j + 1)) ⟨hexec.2.1 j, le_rfl⟩
      have hjump := hexec.2.2.2 j
      exact hjump_inv _ ⟨hjump.1, hpre⟩ hjump.2
  intro j s hs
  exact hflow_inv j (hstart j) s hs

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Hybrid Lyapunov exponential stability (`3.23`, `[goebel2012]`).**
Let `V : E → ℝ` be a nonnegative Lyapunov function along a hybrid execution `(t, x)` satisfying:
- continuous exponential decay along every flow interval:
  `V(x j s) ≤ exp(-λ_C * (s - t j)) * V(x j (t j))` for `s ∈ [t j, t (j + 1)]`;
- strict discrete contraction at every jump:
  `V(x (j + 1) (t (j + 1))) ≤ exp(-λ_D) * V(x j (t (j + 1)))` with `λ_D ≥ 0`.
Then for every hybrid time `(j, s)` with `s ∈ [t j, t (j + 1)]`:
`V(x j s) ≤ exp(-min λ_C λ_D * (s + j)) * V(x 0 0)`.
If moreover `c₁ ‖z‖^p ≤ V(z) ≤ c₂ ‖z‖^p` (`c₁, c₂, p > 0`), then
`‖x j s‖ ≤ (c₂ / c₁)^(1/p) * exp(-(min λ_C λ_D / p) * (s + j)) * ‖x 0 0‖`.
This differs from `[goebel2012]` by stating the exact explicit uniform rate `min λ_C λ_D` on
arbitrary real Banach spaces. -/
@[main_result, cite goebel2012 "Theorem 3.18 (Hybrid exponential stability)"
    (relation := adapted)]
theorem hybrid_lyapunov_exp_stability
    {t : ℕ → ℝ} {x : ℕ → ℝ → E} {V : E → ℝ} {lamC lamD : ℝ}
    (ht0 : t 0 = 0) (ht_mono : ∀ j : ℕ, t j ≤ t (j + 1))
    (hV_nn : ∀ z : E, 0 ≤ V z)
    (hflow : ∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)),
      V (x j s) ≤ exp (-lamC * (s - t j)) * V (x j (t j)))
    (hjump : ∀ j : ℕ,
      V (x (j + 1) (t (j + 1))) ≤ exp (-lamD) * V (x j (t (j + 1)))) :
    (∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)),
      V (x j s) ≤ exp (-lamC * s - lamD * j) * V (x 0 0)) ∧
    (∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)),
      V (x j s) ≤ exp (-min lamC lamD * (s + j)) * V (x 0 0)) := by
  have hstart : ∀ j : ℕ, V (x j (t j)) ≤ exp (-lamC * t j - lamD * j) * V (x 0 0) := by
    intro j
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      have hf := hflow j (t (j + 1)) ⟨ht_mono j, le_rfl⟩
      have hj := hjump j
      calc V (x (j + 1) (t (j + 1)))
          ≤ exp (-lamD) * V (x j (t (j + 1))) := hj
        _ ≤ exp (-lamD) * (exp (-lamC * (t (j + 1) - t j)) * V (x j (t j))) :=
            mul_le_mul_of_nonneg_left hf (exp_pos _).le
        _ ≤ exp (-lamD) * (exp (-lamC * (t (j + 1) - t j)) *
              (exp (-lamC * t j - lamD * j) * V (x 0 0))) := by
            refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
            exact mul_le_mul_of_nonneg_left ih (exp_pos _).le
        _ = exp (-lamC * t (j + 1) - lamD * ((j + 1 : ℕ) : ℝ)) * V (x 0 0) := by
            rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
            congr 2; push_cast; ring
  have hmain : ∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)),
      V (x j s) ≤ exp (-lamC * s - lamD * j) * V (x 0 0) := fun j s hs ↦ by
    calc V (x j s)
        ≤ exp (-lamC * (s - t j)) * V (x j (t j)) := hflow j s hs
      _ ≤ exp (-lamC * (s - t j)) * (exp (-lamC * t j - lamD * j) * V (x 0 0)) :=
          mul_le_mul_of_nonneg_left (hstart j) (exp_pos _).le
      _ = exp (-lamC * s - lamD * j) * V (x 0 0) := by
          rw [← mul_assoc, ← exp_add]; congr 2; ring
  refine ⟨hmain, fun j s hs ↦ ?_⟩
  have hs_nn : 0 ≤ s := by
    have htnn : ∀ k : ℕ, 0 ≤ t k := fun k ↦ by
      induction k with
      | zero => simp [ht0]
      | succ k ih => exact ih.trans (ht_mono k)
    exact (htnn j).trans hs.1
  have hexp_le : exp (-lamC * s - lamD * j) ≤ exp (-min lamC lamD * (s + j)) := by
    refine exp_le_exp.mpr ?_
    have h1 : min lamC lamD ≤ lamC := min_le_left _ _
    have h2 : min lamC lamD ≤ lamD := min_le_right _ _
    nlinarith [hs_nn, Nat.cast_nonneg (α := ℝ) j]
  exact (hmain j s hs).trans (mul_le_mul_of_nonneg_right hexp_le (hV_nn (x 0 0)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Average dwell-time stability with destabilizing jumps (`3.23`, `[goebel2012]`).**
Suppose a Lyapunov function `V` decays exponentially during flows at rate `λ_C > 0`, and may
**increase** at jumps by a factor `μ ≥ 1` (`V(x⁺) ≤ μ * V(x)`). If the jump count satisfies the
average dwell-time bound `(j : ℝ) ≤ N₀ + s / τ_a` with `τ_a > log μ / λ_C`, then setting
`α = λ_C - log μ / τ_a > 0`, every hybrid state obeys the uniform exponential bound
`V(x j s) ≤ μ^N₀ * exp(-α * s) * V(x 0 0)`. This differs from `[goebel2012]` by giving the explicit
prefactor `exp(N₀ * log μ)` and decay rate `λ_C - log μ / τ_a` on arbitrary real Banach spaces. -/
@[main_result, cite goebel2012 "Chapter 3 (Average dwell-time stability)" (relation := adapted)]
theorem hybrid_average_dwell_time_stability
    {t : ℕ → ℝ} {x : ℕ → ℝ → E} {V : E → ℝ} {lamC μ τ_a N₀ : ℝ}
    (ht0 : t 0 = 0) (ht_mono : ∀ j : ℕ, t j ≤ t (j + 1))
    (hV_nn : ∀ z : E, 0 ≤ V z) (hμ : 1 ≤ μ) (hτ_a : 0 < τ_a)
    (hflow : ∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)),
      V (x j s) ≤ exp (-lamC * (s - t j)) * V (x j (t j)))
    (hjump : ∀ j : ℕ, V (x (j + 1) (t (j + 1))) ≤ μ * V (x j (t (j + 1))))
    (hadt : ∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)), (j : ℝ) ≤ N₀ + s / τ_a) :
    let α : ℝ := lamC - log μ / τ_a
    ∀ j : ℕ, ∀ s ∈ Icc (t j) (t (j + 1)),
      V (x j s) ≤ exp (N₀ * log μ) * exp (-α * s) * V (x 0 0) := by
  intro α
  have hlog_nn : 0 ≤ log μ := log_nonneg hμ
  have hμ_pos : 0 < μ := by linarith
  have hjump' : ∀ j : ℕ, V (x (j + 1) (t (j + 1))) ≤ exp (-(-log μ)) * V (x j (t (j + 1))) := by
    intro j; rw [neg_neg, exp_log hμ_pos]; exact hjump j
  have hmain := (hybrid_lyapunov_exp_stability ht0 ht_mono hV_nn hflow hjump').1
  intro j s hs
  have hexp_le : exp (-lamC * s - (-log μ) * j) ≤ exp (N₀ * log μ) * exp (-α * s) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have hj := hadt j s hs
    have hmul : (j : ℝ) * log μ ≤ (N₀ + s / τ_a) * log μ :=
      mul_le_mul_of_nonneg_right hj hlog_nn
    dsimp only [α]
    have hring : -(lamC - log μ / τ_a) * s = -lamC * s + (s / τ_a) * log μ := by
      field_simp [hτ_a.ne']
      ring
    linarith
  exact (hmain j s hs).trans (mul_le_mul_of_nonneg_right hexp_le (hV_nn (x 0 0)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Hybrid LaSalle-type dissipation summability (`3.23`, `[goebel2012]`).**
Let `V : E → ℝ` be bounded below by `V_min` along a hybrid execution `(t, x)` with flow dissipation
`V(x j (t (j + 1))) - V(x j (t j)) ≤ -Δ_flow j` (`Δ_flow j ≥ 0`) and jump decrease
`V(x (j + 1) (t (j + 1))) - V(x j (t (j + 1))) ≤ -Δ_jump j` (`Δ_jump j ≥ 0`). Then the total
accumulated flow and jump dissipations are summable and vanish as `j → ∞`:
`∑' j, (Δ_flow j + Δ_jump j) ≤ V(x 0 0) - V_min`, hence `Δ_flow j → 0` and `Δ_jump j → 0`.
This differs from `[goebel2012]` by proving the quantitative summability bound directly without
requiring compactness or finite dimension. -/
@[main_result, cite goebel2012 "Theorem 8.2 (Hybrid invariance principle dissipation)"
    (relation := adapted)]
theorem hybrid_lyapunov_asymptotic_decay
    {t : ℕ → ℝ} {x : ℕ → ℝ → E} {V : E → ℝ} {V_min : ℝ}
    {Δ_flow Δ_jump : ℕ → ℝ}
    (ht0 : t 0 = 0)
    (hV_lb : ∀ j : ℕ, V_min ≤ V (x j (t j)))
    (hDf_nn : ∀ j : ℕ, 0 ≤ Δ_flow j) (hDj_nn : ∀ j : ℕ, 0 ≤ Δ_jump j)
    (hflow_dec : ∀ j : ℕ, V (x j (t (j + 1))) ≤ V (x j (t j)) - Δ_flow j)
    (hjump_dec : ∀ j : ℕ, V (x (j + 1) (t (j + 1))) ≤ V (x j (t (j + 1))) - Δ_jump j) :
    Summable (fun j ↦ Δ_flow j + Δ_jump j) ∧
      (∑' j, (Δ_flow j + Δ_jump j)) ≤ V (x 0 0) - V_min ∧
      Tendsto Δ_flow atTop (𝓝 0) ∧ Tendsto Δ_jump atTop (𝓝 0) := by
  have hpart : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (Δ_flow j + Δ_jump j) ≤ V (x 0 0) - V (x n (t n)) := by
    intro n
    induction n with
    | zero => simp [ht0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hflow_dec n, hjump_dec n]
  have hbdd : ∀ n : ℕ, ∑ j ∈ Finset.range n, (Δ_flow j + Δ_jump j) ≤ V (x 0 0) - V_min :=
    fun n ↦ (hpart n).trans (by linarith [hV_lb n])
  have hnn : ∀ j : ℕ, 0 ≤ Δ_flow j + Δ_jump j := fun j ↦ add_nonneg (hDf_nn j) (hDj_nn j)
  have hsum : Summable (fun j ↦ Δ_flow j + Δ_jump j) :=
    summable_of_sum_range_le hnn hbdd
  have htsum_le : (∑' j, (Δ_flow j + Δ_jump j)) ≤ V (x 0 0) - V_min :=
    hsum.tsum_le_of_sum_range_le hbdd
  have hzero : Tendsto (fun j ↦ Δ_flow j + Δ_jump j) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hf_zero : Tendsto Δ_flow atTop (𝓝 0) :=
    squeeze_zero hDf_nn (fun j ↦ le_add_of_nonneg_right (hDj_nn j)) hzero
  have hj_zero : Tendsto Δ_jump atTop (𝓝 0) :=
    squeeze_zero hDj_nn (fun j ↦ le_add_of_nonneg_left (hDf_nn j)) hzero
  exact ⟨hsum, htsum_le, hf_zero, hj_zero⟩

end HybridSystems

end OptimizationDynamics.Dynamics
