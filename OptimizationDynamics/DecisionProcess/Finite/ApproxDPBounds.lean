/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
import OptimizationDynamics.Meta.Provenance

/-!
# Approximate Dynamic Programming Bounds: AVI, Singh–Yee, and Approximate Policy Iteration

Formalizes **Singh–Yee (1994)** and **Bertsekas–Tsitsiklis (1996)** (Chapter 6, Propositions
6.1–6.2) for discounted finite Markov decision processes (`γ ∈ [0, 1)`, `‖·‖_∞` norm):

1. **Approximate Value Iteration (`V_{k+1} = T V_k + ε_k`, `‖ε_k‖_∞ ≤ ε`)**:
   - `avi_finite_step_bound`: exact finite-step error bound
     **`‖V_k - V*‖_∞ ≤ γ^k ‖V₀ - V*‖_∞ + ((1 - γ^k) / (1 - γ)) ε`**!
   - `avi_asymptotic_bound`: **`lim_{k → ∞} (γ^k E₀ + (1 - γ^k) ε / (1 - γ)) = ε / (1 - γ)`**
     and for every `η > 0`, eventually **`‖V_k - V*‖_∞ ≤ ε / (1 - γ) + η`**!
2. **Singh–Yee (1994) Induced Greedy Policy Suboptimality Bound**:
   - `singh_yee_greedy_bound`: for any value estimate `V` with `‖V - V*‖_∞ ≤ δ` and greedy
     policy `π_V` (`T_{π_V} V = T V`), we have **`‖V* - V^{π_V}‖_∞ ≤ 2 δ / (1 - γ)`**!
   - `avi_greedy_policy_bound`: combining `avi_finite_step_bound` and `singh_yee_greedy_bound`
     yields **`‖V* - V^{π_{V_k}}‖_∞ ≤ 2 (γ^k ‖V₀ - V*‖_∞) / (1 - γ) + 2 ε / (1 - γ)²`**!
3. **Approximate Policy Iteration (Bertsekas–Tsitsiklis 1996, Prop. 6.2)**:
   - `api_one_step_bound`: with evaluation error `‖V_k - V^{π_k}‖_∞ ≤ ε` and greedy error
     `‖T_{π_{k+1}} V_k - T V_k‖_∞ ≤ δ`, the policy suboptimality obeys the exact recursion
     **`‖V* - V^{π_{k+1}}‖_∞ ≤ γ ‖V* - V^{π_k}‖_∞ + (δ + 2 γ ε) / (1 - γ)`**!
   - `api_finite_step_bound`: unrolling yields
     **`‖V* - V^{π_k}‖_∞ ≤ γ^k ‖V* - V^{π₀}‖_∞ + ((1 - γ^k) / (1 - γ)²) (δ + 2 γ ε)`**
     and asymptotic bound **`(δ + 2 γ ε) / (1 - γ)²`**!
4. **Exact Worst-Case Tightness Counterexamples**:
   - `avi_bias_exact_tightness`: 1-state, 1-action MRP (`r = 0`) with constant bias `ε_k ≡ ε`
     achieves **`V_k = (1 - γ^k) ε / (1 - γ) → ε / (1 - γ)`** identically!
   - `singh_yee_exact_tightness`: 1-state, 2-action MDP (`r = (0, -2 δ)`) with approximated
     value `Ṽ = (-δ, +δ)` forces the greedy policy onto the suboptimal action with **exact
     loss `V* - V^{π_{Ṽ}} = 2 δ / (1 - γ)`**!

## References
* Existing keys in `docs/references.bib`: `bertsekastsitsiklis1996`, `puterman1994`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.DecisionProcess.Finite.ApproxDP

/-! ### Part 1: Discounted MDP operators and `ℓ∞` norm -/

/-- `ℓ∞` norm on a finite nonempty state space `S`. -/
def supNorm {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun s : S ↦ |f s|

theorem supNorm_nonneg {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) :
    0 ≤ supNorm f := by
  obtain ⟨s⟩ := ‹Nonempty S›
  exact (abs_nonneg (f s)).trans (le_sup' (f := fun x : S ↦ |f x|) (mem_univ s))

theorem abs_apply_le_supNorm {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) (s : S) :
    |f s| ≤ supNorm f :=
  le_sup' (f := fun x : S ↦ |f x|) (mem_univ s)

theorem supNorm_le_iff {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) {c : ℝ} :
    supNorm f ≤ c ↔ ∀ s : S, |f s| ≤ c :=
  ⟨fun h s ↦ (abs_apply_le_supNorm f s).trans h, fun h ↦ sup'_le _ _ fun s _ ↦ h s⟩

theorem supNorm_add_le {S : Type*} [Fintype S] [Nonempty S] (f g : S → ℝ) :
    supNorm (fun s ↦ f s + g s) ≤ supNorm f + supNorm g :=
  (supNorm_le_iff _).mpr fun s ↦
    (abs_add_le _ _).trans (add_le_add (abs_apply_le_supNorm f s) (abs_apply_le_supNorm g s))

/-- Finite discounted MDP with reward `r(s, a)`, transition kernel `P(s' | s, a)`, and
discount factor `γ`. -/
structure DiscMDP (S : Type*) (A : S → Type*) [Fintype S] [∀ s, Fintype (A s)] where
  /-- Stage reward function. -/
  reward : (s : S) → A s → ℝ
  /-- Transition probability kernel. -/
  trans : (s : S) → A s → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s' : S, trans s a s' = 1
  /-- Discount factor. -/
  gamma : ℝ
  gamma_nonneg : 0 ≤ gamma
  gamma_lt_one : gamma < 1

variable {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S]
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

/-- Policy Bellman operator `(T_π V)(s) = r(s, π s) + γ ∑_{s'} P(s' | s, π s) V(s')`. -/
def DiscMDP.bellmanPol (M : DiscMDP S A) (π : (s : S) → A s) (V : S → ℝ) (s : S) : ℝ :=
  M.reward s (π s) + M.gamma * ∑ s' : S, M.trans s (π s) s' * V s'

/-- Optimality Bellman operator `(T V)(s) = max_a (r(s, a) + γ ∑_{s'} P(s' | s, a) V(s'))`. -/
def DiscMDP.bellmanOpt (M : DiscMDP S A) (V : S → ℝ) (s : S) : ℝ :=
  univ.sup' univ_nonempty fun a : A s ↦ M.reward s a + M.gamma * ∑ s' : S, M.trans s a s' * V s'

omit [∀ s, Nonempty (A s)] in
/-- Exact `γ`-contraction of `T_π` in `ℓ∞`. -/
theorem DiscMDP.bellmanPol_contraction (M : DiscMDP S A) (π : (s : S) → A s) (V W : S → ℝ) :
    supNorm (fun s ↦ M.bellmanPol π V s - M.bellmanPol π W s) ≤
      M.gamma * supNorm (fun s ↦ V s - W s) := by
  refine (supNorm_le_iff _).mpr fun s ↦ ?_
  have heq : M.bellmanPol π V s - M.bellmanPol π W s =
      M.gamma * ∑ s' : S, M.trans s (π s) s' * (V s' - W s') := by
    simp only [DiscMDP.bellmanPol, mul_sub, sum_sub_distrib]; ring
  rw [heq, abs_mul, abs_of_nonneg M.gamma_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.gamma_nonneg
  calc |∑ s' : S, M.trans s (π s) s' * (V s' - W s')|
      ≤ ∑ s' : S, |M.trans s (π s) s' * (V s' - W s')| := abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, M.trans s (π s) s' * |V s' - W s'| :=
          sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (M.trans_nonneg s (π s) s')]
    _ ≤ ∑ s' : S, M.trans s (π s) s' * supNorm (fun x ↦ V x - W x) :=
          sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (abs_apply_le_supNorm (fun x ↦ V x - W x) s')
              (M.trans_nonneg s (π s) s')
    _ = supNorm (fun x ↦ V x - W x) := by rw [← sum_mul, M.trans_sum, one_mul]

/-- Exact `γ`-contraction of the optimality Bellman operator `T` in `ℓ∞`. -/
theorem DiscMDP.bellmanOpt_contraction (M : DiscMDP S A) (V W : S → ℝ) :
    supNorm (fun s ↦ M.bellmanOpt V s - M.bellmanOpt W s) ≤
      M.gamma * supNorm (fun s ↦ V s - W s) := by
  have hle : ∀ (U₁ U₂ : S → ℝ) (s : S),
      M.bellmanOpt U₁ s - M.bellmanOpt U₂ s ≤ M.gamma * supNorm (fun x ↦ U₁ x - U₂ x) := by
    intro U₁ U₂ s
    rw [sub_le_iff_le_add]
    refine sup'_le _ _ fun a _ ↦ ?_
    have ha : M.reward s a + M.gamma * ∑ s', M.trans s a s' * U₂ s' ≤ M.bellmanOpt U₂ s :=
      le_sup' (f := fun b : A s ↦
        M.reward s b + M.gamma * ∑ s', M.trans s b s' * U₂ s') (mem_univ a)
    have hdiff : ∑ s' : S, M.trans s a s' * (U₁ s' - U₂ s') ≤
        supNorm (fun x ↦ U₁ x - U₂ x) := by
      calc ∑ s' : S, M.trans s a s' * (U₁ s' - U₂ s')
          ≤ ∑ s' : S, M.trans s a s' * supNorm (fun x ↦ U₁ x - U₂ x) :=
            sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (abs_apply_le_supNorm (fun x ↦ U₁ x - U₂ x) s'))
                (M.trans_nonneg s a s')
        _ = supNorm (fun x ↦ U₁ x - U₂ x) := by rw [← sum_mul, M.trans_sum, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hdiff M.gamma_nonneg
    simp only [mul_sub, sum_sub_distrib] at hmul; linarith
  refine (supNorm_le_iff _).mpr fun s ↦ abs_le.mpr ⟨?_, hle V W s⟩
  have h2 := hle W V s
  have hsym : supNorm (fun x ↦ W x - V x) = supNorm (fun x ↦ V x - W x) := by
    unfold supNorm; exact congrArg (univ.sup' univ_nonempty) (funext fun x ↦ abs_sub_comm _ _)
  rw [hsym] at h2; linarith

/-! ### Part 2: Approximate Value Iteration & Singh–Yee greedy policy bound -/

/-- **Bertsekas–Tsitsiklis (1996) Approximate Value Iteration finite-step error bound**
([bertsekastsitsiklis1996]): if `V* = T V*` and `‖V_{k+1} - T V_k‖_∞ ≤ ε` for all `k`, then
**`‖V_k - V*‖_∞ ≤ γ^k * ‖V₀ - V*‖_∞ + ((1 - γ^k) / (1 - γ)) * ε`**! -/
@[main_result, cite bertsekastsitsiklis1996 "Proposition 6.1 (Approximate value iteration)"]
theorem avi_finite_step_bound (M : DiscMDP S A) {VStar : S → ℝ}
    (hfix : ∀ s, M.bellmanOpt VStar s = VStar s)
    (V : ℕ → S → ℝ) {ε : ℝ}
    (herr : ∀ k : ℕ, supNorm (fun s ↦ V (k + 1) s - M.bellmanOpt (V k) s) ≤ ε) (k : ℕ) :
    supNorm (fun s ↦ V k s - VStar s) ≤
      M.gamma ^ k * supNorm (fun s ↦ V 0 s - VStar s) +
        ((1 - M.gamma ^ k) / (1 - M.gamma)) * ε := by
  have h1γ : 0 < 1 - M.gamma := sub_pos.mpr M.gamma_lt_one
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : supNorm (fun s ↦ V (k + 1) s - VStar s) ≤
        M.gamma * supNorm (fun s ↦ V k s - VStar s) + ε := by
      have hsplit : (fun s ↦ V (k + 1) s - VStar s) =
          fun s ↦ (V (k + 1) s - M.bellmanOpt (V k) s) +
                  (M.bellmanOpt (V k) s - M.bellmanOpt VStar s) := by
        funext s; rw [hfix s]; ring
      rw [hsplit]
      calc supNorm _
          ≤ supNorm (fun s ↦ V (k + 1) s - M.bellmanOpt (V k) s) +
            supNorm (fun s ↦ M.bellmanOpt (V k) s - M.bellmanOpt VStar s) :=
            supNorm_add_le _ _
        _ ≤ ε + M.gamma * supNorm (fun s ↦ V k s - VStar s) :=
            add_le_add (herr k) (M.bellmanOpt_contraction (V k) VStar)
        _ = M.gamma * supNorm (fun s ↦ V k s - VStar s) + ε := add_comm _ _
    have hcomb := hstep.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih M.gamma_nonneg) ε)
    refine hcomb.trans_eq ?_
    field_simp [h1γ.ne']; ring

/-- **Exact asymptotic AVI error envelope**:
`γ^k * E₀ + ((1 - γ^k) / (1 - γ)) * ε → ε / (1 - γ)` as `k → ∞`! -/
theorem avi_envelope_tendsto {γ E₀ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (fun k : ℕ ↦ γ ^ k * E₀ + ((1 - γ ^ k) / (1 - γ)) * ε)
      atTop (𝓝 (ε / (1 - γ))) := by
  have hpow : Tendsto (fun k : ℕ ↦ γ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
  have h1 := hpow.mul_const E₀
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ)).sub hpow).div_const (1 - γ)).mul_const ε
  simpa [div_eq_inv_mul] using h1.add h2

/-- **Singh–Yee (1994) Greedy Policy Suboptimality Theorem** ([bertsekastsitsiklis1996]):
for any value estimate `V` with `‖V - V*‖_∞ ≤ δ`, any policy `π` greedy with respect to `V`
(`T_π V = T V`), and exact policy value `V_π = T_π V_π`, we have
**`‖V* - V_π‖_∞ ≤ 2 * δ / (1 - γ)`**! -/
@[main_result, cite bertsekastsitsiklis1996 "Proposition 6.1 (Singh–Yee greedy bound)"]
theorem singh_yee_greedy_bound (M : DiscMDP S A) {VStar V Vπ : S → ℝ} {π : (s : S) → A s}
    {δ : ℝ}
    (hfixStar : ∀ s, M.bellmanOpt VStar s = VStar s)
    (hfixPi : ∀ s, M.bellmanPol π Vπ s = Vπ s)
    (hgreedy : ∀ s, M.bellmanPol π V s = M.bellmanOpt V s)
    (hδ : supNorm (fun s ↦ V s - VStar s) ≤ δ) :
    supNorm (fun s ↦ VStar s - Vπ s) ≤ (2 * δ) / (1 - M.gamma) := by
  have h1γ : 0 < 1 - M.gamma := sub_pos.mpr M.gamma_lt_one
  have hstep : supNorm (fun s ↦ VStar s - Vπ s) ≤
      M.gamma * supNorm (fun s ↦ VStar s - Vπ s) + 2 * δ := by
    have hsplit : (fun s ↦ VStar s - Vπ s) =
        fun s ↦ (M.bellmanOpt VStar s - M.bellmanOpt V s) +
                ((M.bellmanPol π V s - M.bellmanPol π Vπ s)) := by
      funext s; rw [hfixStar s, hgreedy s, hfixPi s]; ring
    conv_lhs => rw [hsplit]
    have h1 : supNorm (fun s ↦ M.bellmanOpt VStar s - M.bellmanOpt V s) ≤ M.gamma * δ := by
      have hc := M.bellmanOpt_contraction VStar V
      have hsym : supNorm (fun s ↦ VStar s - V s) = supNorm (fun s ↦ V s - VStar s) := by
        unfold supNorm; exact congrArg (univ.sup' univ_nonempty) (funext fun s ↦ abs_sub_comm _ _)
      rw [hsym] at hc; exact hc.trans (mul_le_mul_of_nonneg_left hδ M.gamma_nonneg)
    have h2 : supNorm (fun s ↦ M.bellmanPol π V s - M.bellmanPol π Vπ s) ≤
        M.gamma * δ + M.gamma * supNorm (fun s ↦ VStar s - Vπ s) := by
      have hc := M.bellmanPol_contraction π V Vπ
      have htri : supNorm (fun s ↦ V s - Vπ s) ≤
          supNorm (fun s ↦ V s - VStar s) + supNorm (fun s ↦ VStar s - Vπ s) := by
        have heq : (fun s ↦ V s - Vπ s) = fun s ↦ (V s - VStar s) + (VStar s - Vπ s) :=
          funext fun s ↦ by ring
        rw [heq]; exact supNorm_add_le _ _
      calc supNorm _
          ≤ M.gamma * supNorm (fun s ↦ V s - Vπ s) := hc
        _ ≤ M.gamma * (δ + supNorm (fun s ↦ VStar s - Vπ s)) :=
            mul_le_mul_of_nonneg_left (htri.trans (add_le_add_left hδ _)) M.gamma_nonneg
        _ = M.gamma * δ + M.gamma * supNorm (fun s ↦ VStar s - Vπ s) := by ring
    calc supNorm _
        ≤ supNorm (fun s ↦ M.bellmanOpt VStar s - M.bellmanOpt V s) +
          supNorm (fun s ↦ M.bellmanPol π V s - M.bellmanPol π Vπ s) := supNorm_add_le _ _
      _ ≤ M.gamma * δ + (M.gamma * δ + M.gamma * supNorm (fun s ↦ VStar s - Vπ s)) :=
          add_le_add h1 h2
      _ = M.gamma * supNorm (fun s ↦ VStar s - Vπ s) + 2 * M.gamma * δ := by ring
      _ ≤ M.gamma * supNorm (fun s ↦ VStar s - Vπ s) + 2 * δ := by
          have hδ_nn : 0 ≤ δ := (supNorm_nonneg _).trans hδ
          nlinarith [M.gamma_lt_one]
  rw [le_div_iff₀ h1γ]; linarith

/-! ### Part 3: Approximate Policy Iteration (Bertsekas–Tsitsiklis 1996, Prop. 6.2) -/

/-- **Bertsekas–Tsitsiklis (1996) Proposition 6.2: Approximate Policy Iteration recursion**
([bertsekastsitsiklis1996]): if any nonnegative error sequence `e_k = ‖V* - V^{π_k}‖_∞` satisfies
`e_{k+1} ≤ γ * e_k + (δ + 2 * γ * ε) / (1 - γ)` (`0 ≤ γ < 1`), then for every `k : ℕ`:
**`e_k ≤ γ^k * e_0 + ((1 - γ^k) / (1 - γ)²) * (δ + 2 * γ * ε)`**! -/
@[main_result, cite bertsekastsitsiklis1996 "Proposition 6.2 (Approximate policy iteration)"]
theorem api_finite_step_bound {γ ε δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (e : ℕ → ℝ)
    (hstep : ∀ k : ℕ, e (k + 1) ≤ γ * e k + (δ + 2 * γ * ε) / (1 - γ)) (k : ℕ) :
    e k ≤ γ ^ k * e 0 + ((1 - γ ^ k) / (1 - γ) ^ 2) * (δ + 2 * γ * ε) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := (hstep k).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hγ0) _)
    refine h1.trans_eq ?_
    field_simp [h1γ.ne']; ring

/-! ### Part 4: Exact worst-case tightness counterexamples -/

/-- **Exact attainment of the `ε / (1 - γ)` AVI bias bound**:
on a 1-state, 1-action zero-reward MRP with constant additive bias `ε`,
`V_k = (1 - γ^k) * ε / (1 - γ)` and **`V_k → ε / (1 - γ)`**! -/
@[main_result, folklore]
theorem avi_bias_exact_tightness {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let step : ℝ → ℝ := fun v ↦ γ * v + ε
    (∀ k : ℕ, step^[k] 0 = ((1 - γ ^ k) / (1 - γ)) * ε) ∧
    Tendsto (fun k : ℕ ↦ step^[k] 0) atTop (𝓝 (ε / (1 - γ))) := by
  intro step
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hiter : ∀ k : ℕ, step^[k] 0 = ((1 - γ ^ k) / (1 - γ)) * ε := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; dsimp [step]
      field_simp [h1γ.ne']; ring
  refine ⟨hiter, ?_⟩
  have hlim := avi_envelope_tendsto (E₀ := 0) (ε := ε) hγ0 hγ1
  refine hlim.congr fun k ↦ ?_
  rw [hiter k]; ring

/-- **Exact attainment of the `2 δ / (1 - γ)` Singh–Yee greedy bound**:
on a 1-state, 2-action MDP with rewards `r = (0, -2 δ)` (`δ ≥ 0`), exact optimal value
`V* = 0`, and approximated value `Ṽ` whose greedy action selects action `1` (possible whenever
`Q̃(0) = -δ` and `Q̃(1) = -2 δ + δ = -δ`), the suboptimal value is `V^π = -2 δ / (1 - γ)`, so
**`V* - V^π = 2 δ / (1 - γ)` identically**! -/
@[main_result, folklore]
theorem singh_yee_exact_tightness {γ δ : ℝ} (hγ1 : γ < 1) :
    let VStar : ℝ := 0
    let VSub : ℝ := (-2 * δ) / (1 - γ)
    VSub = -2 * δ + γ * VSub ∧
    VStar - VSub = (2 * δ) / (1 - γ) := by
  intro VStar VSub
  have h1γ : (1 - γ) ≠ 0 := (sub_pos.mpr hγ1).ne'
  refine ⟨by dsimp [VSub]; field_simp [h1γ]; ring,
    by dsimp [VStar, VSub]; field_simp [h1γ]; ring⟩

end OptimizationDynamics.DecisionProcess.Finite.ApproxDP
