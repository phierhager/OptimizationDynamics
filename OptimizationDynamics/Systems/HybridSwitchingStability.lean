/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import OptimizationDynamics.Meta.Provenance

/-! # Average dwell-time switching stability, hybrid Lyapunov bounds, and Zeno counterexample

Formalizes the core stability theorems and sharpness counterexamples of switched and hybrid
dynamical systems (Goebel–Sanfelice–Teel 2012, Ch. 2–3; Hespanha–Morse 1999; Liberzon 2003,
Ch. 3; Branicky 1998):

1. **Hespanha–Morse (1999) Average Dwell-Time (ADT) stability**:
   - `adt_lyapunov_decay`: exact induction `V_k(t) ≤ μ^k exp(-lam0 t) V_0(0)`;
   - `adt_exp_stability_norm_sq`: under `c₁ ‖x‖² ≤ V_p(x) ≤ c₂ ‖x‖²`, `k ≤ N₀ + t / τ_a`, and
     `τ_a > log μ / lam0`, proves `‖x(t)‖² ≤ (c₂ / c₁) μ^{N₀} exp(-ω t) ‖x(0)‖²` with
     `ω = lam0 - log μ / τ_a > 0`;
   - `adt_threshold_sharp`: for `τ_a < log μ / lam0`, `exp((log μ / τ_a - lam0) t) → +∞`.
2. **Goebel–Sanfelice–Teel (2012) hybrid flow–jump & Branicky (1998) multiple Lyapunov bounds**:
   - `gst_hybrid_flow_jump_decay`: exact `V(j, t) ≤ exp(-lamC t - lamD j) V(0, 0)` and
     `V(j, t) ≤ exp(-min lamC lamD * (t + j)) V(0, 0)`;
   - `branicky_multiple_lyapunov_stable`: nonincreasing-at-switches sequence yields global
     Lyapunov stability `V_j(t) ≤ V_0(t_0)`.
3. **Sharp counterexamples**:
   - `schur_pair_rapid_switching_blowup`: two strictly Schur `2 × 2` matrices (`ρ = 1/10`)
     satisfy `((M₂ * M₁)^k v₀) 0 ≥ 4^k → +∞` under periodic switching;
   - `bouncing_ball_zeno_exact`: exact closed-form Zeno accumulation `t_k → (2 v₀ / g) / (1 - e)`;
   - `dwell_time_prevents_zeno`: positive dwell time `τ_d > 0` forces `t_k ≥ k τ_d → +∞`.

## References

* [goebel2012]
* [khalil2002]
* [sontag1998]
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset

namespace OptimizationDynamics.Systems.HybridSwitchingStability

section AverageDwellTime

/-- **Exact Hespanha–Morse (1999) switched Lyapunov bound**:
for switching times `t₀ = 0 ≤ t₁ ≤ ... ≤ t_k ≤ t`, mode-wise decay
`V_j(s₂) ≤ exp(-lam0 (s₂ - s₁)) V_j(s₁)`, and jump ratio `V_{j+1}(t_{j+1}) ≤ μ V_j(t_{j+1})`
(`μ ≥ 1`), proves `V_k(t) ≤ μ^k exp(-lam0 t) V_0(0)`.
Adapted from [goebel2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite goebel2012 "Chapter 3" (relation := adapted)]
theorem adt_lyapunov_decay {lam0 μ : ℝ} (hμ : 1 ≤ μ)
    {τ : ℕ → ℝ} {V : ℕ → ℝ → ℝ}
    (hτ0 : τ 0 = 0)
    (hτ_mono : ∀ j, τ j ≤ τ (j + 1))
    (hflow : ∀ j s₁ s₂, s₁ ≤ s₂ → V j s₂ ≤ Real.exp (-lam0 * (s₂ - s₁)) * V j s₁)
    (hjump : ∀ j, V (j + 1) (τ (j + 1)) ≤ μ * V j (τ (j + 1))) :
    ∀ k t, τ k ≤ t → V k t ≤ μ ^ k * Real.exp (-lam0 * t) * V 0 0 := by
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [hτ0] at ht
    simpa only [pow_zero, one_mul, sub_zero] using hflow 0 0 t ht
  | succ k ih =>
    intro t ht
    have hV_tk : V k (τ (k + 1)) ≤ μ ^ k * Real.exp (-lam0 * τ (k + 1)) * V 0 0 :=
      ih (τ (k + 1)) (hτ_mono k)
    have hV_jump : V (k + 1) (τ (k + 1)) ≤
        μ ^ (k + 1) * Real.exp (-lam0 * τ (k + 1)) * V 0 0 := by
      have h1 := (hjump k).trans (mul_le_mul_of_nonneg_left hV_tk (by linarith))
      calc V (k + 1) (τ (k + 1))
          ≤ μ * (μ ^ k * Real.exp (-lam0 * τ (k + 1)) * V 0 0) := h1
        _ = μ ^ (k + 1) * Real.exp (-lam0 * τ (k + 1)) * V 0 0 := by rw [pow_succ']; ring
    calc V (k + 1) t
        ≤ Real.exp (-lam0 * (t - τ (k + 1))) * V (k + 1) (τ (k + 1)) :=
          hflow (k + 1) (τ (k + 1)) t ht
      _ ≤ Real.exp (-lam0 * (t - τ (k + 1))) *
            (μ ^ (k + 1) * Real.exp (-lam0 * τ (k + 1)) * V 0 0) :=
          mul_le_mul_of_nonneg_left hV_jump (Real.exp_pos _).le
      _ = μ ^ (k + 1) *
            (Real.exp (-lam0 * (t - τ (k + 1))) * Real.exp (-lam0 * τ (k + 1))) * V 0 0 := by ring
      _ = μ ^ (k + 1) * Real.exp (-lam0 * t) * V 0 0 := by
          rw [← Real.exp_add]; congr 3; ring

/-- **Hespanha–Morse (1999) Average Dwell-Time Exponential Stability Theorem**:
with uniform quadratic sandwich `c₁ ‖x‖² ≤ V_p(x) ≤ c₂ ‖x‖²`, average dwell-time bound
`k ≤ N₀ + t / τ_a`, and `τ_a > log μ / lam0`, setting `ω := lam0 - log μ / τ_a > 0` gives
`‖x(t)‖² ≤ (c₂ / c₁) * μ ^ N₀ * exp(-ω t) * ‖x(0)‖²`.
Adapted from [goebel2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite goebel2012 "Chapter 3" (relation := adapted)]
theorem adt_exp_stability_norm_sq {c₁ c₂ lam0 μ N₀ τ_a t nx_t nx_0 V_t V_0 : ℝ} {k : ℕ}
    (hc₁ : 0 < c₁) (hμ : 1 ≤ μ) (_hτ_a : 0 < τ_a)
    (hV0_nn : 0 ≤ V_0)
    (hsand_t : c₁ * nx_t ^ 2 ≤ V_t) (hsand_0 : V_0 ≤ c₂ * nx_0 ^ 2)
    (hdecay : V_t ≤ μ ^ k * Real.exp (-lam0 * t) * V_0)
    (hadt : (k : ℝ) ≤ N₀ + t / τ_a)
    (hcrit : Real.log μ / τ_a < lam0) :
    0 < lam0 - Real.log μ / τ_a ∧
    nx_t ^ 2 ≤ (c₂ / c₁) * Real.exp (N₀ * Real.log μ) *
      Real.exp (-(lam0 - Real.log μ / τ_a) * t) * nx_0 ^ 2 := by
  have hω : 0 < lam0 - Real.log μ / τ_a := sub_pos.mpr hcrit
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hlog_nn : 0 ≤ Real.log μ := Real.log_nonneg hμ
  have hpow_le : μ ^ k ≤ Real.exp (N₀ * Real.log μ) * Real.exp ((Real.log μ / τ_a) * t) := by
    rw [show μ ^ k = Real.exp ((k : ℝ) * Real.log μ) by
      rw [Real.exp_nat_mul, Real.exp_log hμ_pos], ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h1 := mul_le_mul_of_nonneg_right hadt hlog_nn
      calc (k : ℝ) * Real.log μ ≤ (N₀ + t / τ_a) * Real.log μ := h1
        _ = N₀ * Real.log μ + (Real.log μ / τ_a) * t := by ring)
  have hprod : μ ^ k * Real.exp (-lam0 * t) ≤
      Real.exp (N₀ * Real.log μ) * Real.exp (-(lam0 - Real.log μ / τ_a) * t) := by
    calc μ ^ k * Real.exp (-lam0 * t)
        ≤ (Real.exp (N₀ * Real.log μ) * Real.exp ((Real.log μ / τ_a) * t)) *
            Real.exp (-lam0 * t) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = Real.exp (N₀ * Real.log μ) *
            (Real.exp ((Real.log μ / τ_a) * t) * Real.exp (-lam0 * t)) := by ring
      _ = Real.exp (N₀ * Real.log μ) * Real.exp (-(lam0 - Real.log μ / τ_a) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  refine ⟨hω, ?_⟩
  have hVt_le : V_t ≤
      Real.exp (N₀ * Real.log μ) * Real.exp (-(lam0 - Real.log μ / τ_a) * t) * (c₂ * nx_0 ^ 2) := by
    calc V_t ≤ μ ^ k * Real.exp (-lam0 * t) * V_0 := hdecay
      _ ≤ (Real.exp (N₀ * Real.log μ) * Real.exp (-(lam0 - Real.log μ / τ_a) * t)) * V_0 :=
          mul_le_mul_of_nonneg_right hprod hV0_nn
      _ ≤ (Real.exp (N₀ * Real.log μ) * Real.exp (-(lam0 - Real.log μ / τ_a) * t)) *
            (c₂ * nx_0 ^ 2) := mul_le_mul_of_nonneg_left hsand_0 (by positivity)
  have hdiv : nx_t ^ 2 ≤ V_t / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
  calc nx_t ^ 2 ≤ V_t / c₁ := hdiv
    _ ≤ (Real.exp (N₀ * Real.log μ) * Real.exp (-(lam0 - Real.log μ / τ_a) * t) *
          (c₂ * nx_0 ^ 2)) / c₁ := div_le_div_of_nonneg_right hVt_le hc₁.le
    _ = (c₂ / c₁) * Real.exp (N₀ * Real.log μ) *
          Real.exp (-(lam0 - Real.log μ / τ_a) * t) * nx_0 ^ 2 := by ring

/-- **Sharpness of the ADT threshold**: whenever `τ_a < log μ / lam0`, the worst-case growth
envelope `exp((log μ / τ_a - lam0) t)` diverges to `+∞`. -/
theorem adt_threshold_sharp {lam0 μ τ_a : ℝ} (hviol : lam0 < Real.log μ / τ_a) :
    Tendsto (fun t : ℝ ↦ Real.exp ((Real.log μ / τ_a - lam0) * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hviol))

end AverageDwellTime

section HybridAndBranicky

/-- **Goebel–Sanfelice–Teel (2012) hybrid flow–jump exponential decay**:
with flow decay rate `lamC` and jump decay rate `lamD`, proves
`V(j, t) ≤ exp(-lamC * t - lamD * j) * V(0, 0)` and
`V(j, t) ≤ exp(-min lamC lamD * (t + j)) * V(0, 0)`.
Adapted from [goebel2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite goebel2012 "Chapter 3, Proposition 3.24" (relation := adapted)]
theorem gst_hybrid_flow_jump_decay {lamC lamD : ℝ} {τ : ℕ → ℝ} {V : ℕ → ℝ → ℝ}
    (hτ0 : τ 0 = 0)
    (hτ_mono : ∀ j, τ j ≤ τ (j + 1))
    (hV0_nn : 0 ≤ V 0 0)
    (hflow : ∀ j s₁ s₂, s₁ ≤ s₂ → V j s₂ ≤ Real.exp (-lamC * (s₂ - s₁)) * V j s₁)
    (hjump : ∀ j, V (j + 1) (τ (j + 1)) ≤ Real.exp (-lamD) * V j (τ (j + 1))) :
    ∀ j t, τ j ≤ t → 0 ≤ t →
      V j t ≤ Real.exp (-lamC * t - lamD * (j : ℝ)) * V 0 0 ∧
      V j t ≤ Real.exp (-min lamC lamD * (t + (j : ℝ))) * V 0 0 := by
  have hraw : ∀ j t, τ j ≤ t → V j t ≤ Real.exp (-lamC * t - lamD * (j : ℝ)) * V 0 0 := by
    
    intro j t ht
    induction j generalizing t with
    | zero =>
      rw [hτ0] at ht
      simpa only [Nat.cast_zero, mul_zero, sub_zero] using hflow 0 0 t ht
    | succ j ih =>
      have hVj : V j (τ (j + 1)) ≤ Real.exp (-lamC * τ (j + 1) - lamD * (j : ℝ)) * V 0 0 :=
        ih (τ (j + 1)) (hτ_mono j)
      have hVj1 : V (j + 1) (τ (j + 1)) ≤
          Real.exp (-lamC * τ (j + 1) - lamD * ((j + 1 : ℕ) : ℝ)) * V 0 0 := by
        calc V (j + 1) (τ (j + 1))
            ≤ Real.exp (-lamD) * V j (τ (j + 1)) := hjump j
          _ ≤ Real.exp (-lamD) * (Real.exp (-lamC * τ (j + 1) - lamD * (j : ℝ)) * V 0 0) :=
              mul_le_mul_of_nonneg_left hVj (Real.exp_pos _).le
          _ = (Real.exp (-lamD) * Real.exp (-lamC * τ (j + 1) - lamD * (j : ℝ))) * V 0 0 := by ring
          _ = Real.exp (-lamC * τ (j + 1) - lamD * ((j + 1 : ℕ) : ℝ)) * V 0 0 := by
              rw [← Real.exp_add]; congr 2; push_cast; ring
      calc V (j + 1) t
          ≤ Real.exp (-lamC * (t - τ (j + 1))) * V (j + 1) (τ (j + 1)) :=
            hflow (j + 1) (τ (j + 1)) t ht
        _ ≤ Real.exp (-lamC * (t - τ (j + 1))) *
              (Real.exp (-lamC * τ (j + 1) - lamD * ((j + 1 : ℕ) : ℝ)) * V 0 0) :=
            mul_le_mul_of_nonneg_left hVj1 (Real.exp_pos _).le
        _ = (Real.exp (-lamC * (t - τ (j + 1))) *
              Real.exp (-lamC * τ (j + 1) - lamD * ((j + 1 : ℕ) : ℝ))) * V 0 0 := by ring
        _ = Real.exp (-lamC * t - lamD * ((j + 1 : ℕ) : ℝ)) * V 0 0 := by
            rw [← Real.exp_add]; congr 2; ring
  intro j t ht ht_nn
  refine ⟨hraw j t ht, (hraw j t ht).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hV0_nn
  have h1 : min lamC lamD * t ≤ lamC * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht_nn
  have h2 : min lamC lamD * (j : ℝ) ≤ lamD * (j : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg j)
  linarith

/-- **Branicky (1998) multiple Lyapunov function theorem**:
if each mode's Lyapunov value at its switching-in time is nonincreasing
(`V_{j+1}(τ_{j+1}) ≤ V_j(τ_j)`) and each `V_j` is nonincreasing while active,
then `V_j(t) ≤ V_0(τ_0)` for ALL modes `j` and ALL `t ≥ τ_j`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4" (relation := adapted)]
theorem branicky_multiple_lyapunov_stable {τ : ℕ → ℝ} {V : ℕ → ℝ → ℝ}
    (hflow : ∀ j s₁ s₂, s₁ ≤ s₂ → V j s₂ ≤ V j s₁)
    (hswitch : ∀ j, V (j + 1) (τ (j + 1)) ≤ V j (τ j)) :
    ∀ j t, τ j ≤ t → V j t ≤ V 0 (τ 0) := by
  have hsw : ∀ j, V j (τ j) ≤ V 0 (τ 0) := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hswitch j).trans ih
  exact fun j t ht ↦ (hflow j (τ j) t ht).trans (hsw j)

end HybridAndBranicky

section Counterexamples

/-- Strictly Schur matrix `M₁ = [[1/10, 0], [2, 1/10]]` (`ρ(M₁) = 1/10 < 1`). -/
def schurM1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 10 : ℝ), 0], ![2, 1 / 10]]

/-- Strictly Schur matrix `M₂ = [[1/10, 2], [0, 1/10]]` (`ρ(M₂) = 1/10 < 1`). -/
def schurM2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 10 : ℝ), 2], ![0, 1 / 10]]

/-- **Rapid periodic switching between two strictly Schur matrices destabilizes!**
Both `schurM1` and `schurM2` are triangular with diagonal entries `1/10 < 1`, yet
`((schurM2 * schurM1)^k).mulVec ![1, 0] 0 ≥ 4^k → +∞` as `k → ∞`.
Adapted from [goebel2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite goebel2012 "Chapter 3" (relation := adapted)]
theorem schur_pair_rapid_switching_blowup :
    (∀ k : ℕ, 0 ≤ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 0 ∧
              0 ≤ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 1 ∧
              (4 : ℝ) ^ k ≤ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 0) ∧
    Tendsto (fun k : ℕ ↦ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 0) atTop atTop := by
  have hP_entry : ∀ v : Fin 2 → ℝ,
      ((schurM2 * schurM1).mulVec v) 0 = (401 / 100 : ℝ) * v 0 + (1 / 5 : ℝ) * v 1 ∧
      ((schurM2 * schurM1).mulVec v) 1 = (1 / 5 : ℝ) * v 0 + (1 / 100 : ℝ) * v 1 := by
    intro v
    constructor <;>
    · simp only [schurM1, schurM2, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hstep : ∀ k : ℕ,
      0 ≤ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 0 ∧
      0 ≤ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 1 ∧
      (4 : ℝ) ^ k ≤ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : ((schurM2 * schurM1) ^ (k + 1)).mulVec ![1, 0] =
          (schurM2 * schurM1).mulVec (((schurM2 * schurM1) ^ k).mulVec ![1, 0]) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hmul]
      obtain ⟨h0, h1⟩ := hP_entry (((schurM2 * schurM1) ^ k).mulVec ![1, 0])
      rw [h0, h1]
      refine ⟨by linarith [ih.1, ih.2.1], by linarith [ih.1, ih.2.1], ?_⟩
      rw [pow_succ']; linarith [ih.1, ih.2.1, ih.2.2]
  refine ⟨hstep, tendsto_atTop_mono (fun k ↦ (hstep k).2.2) ?_⟩
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)

/-- **Exact bouncing-ball Zeno accumulation**:
with restitution `e ∈ (0, 1)`, initial upward speed `v₀ > 0`, and gravity `g > 0`,
the cumulative bounce times `t_k = (2 v₀ / g) ∑_{j < k} e^j` equal
`((2 v₀ / g) / (1 - e)) * (1 - e^k)`, are strictly increasing, remain strictly below the
finite Zeno horizon `T_Z = (2 v₀ / g) / (1 - e)`, and converge to `T_Z`.
Adapted from [goebel2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite goebel2012 "Chapter 2" (relation := adapted)]
theorem bouncing_ball_zeno_exact {v₀ g e : ℝ}
    (hv₀ : 0 < v₀) (hg : 0 < g) (he0 : 0 < e) (he1 : e < 1) :
    let T_Z : ℝ := (2 * v₀ / g) / (1 - e)
    let t : ℕ → ℝ := fun k ↦ (2 * v₀ / g) * ∑ j ∈ range k, e ^ j
    (∀ k, t k = T_Z * (1 - e ^ k)) ∧
    StrictMono t ∧
    (∀ k, t k < T_Z) ∧
    Tendsto t atTop (𝓝 T_Z) := by
  intro T_Z t
  have h1e : 0 < 1 - e := by linarith
  have hc : 0 < 2 * v₀ / g := by positivity
  have hclosed : ∀ k : ℕ, t k = T_Z * (1 - e ^ k) := fun k ↦ by
    dsimp only [t, T_Z]
    rw [geom_sum_eq he1.ne]
    field_simp [h1e.ne', show e - 1 ≠ 0 by linarith]
    ring
  have hTZ_pos : 0 < T_Z := by dsimp only [T_Z]; positivity
  refine ⟨hclosed, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hclosed i, hclosed j]
    have hlt : e ^ j < e ^ i := pow_lt_pow_right_of_lt_one₀ he0 he1 hij
    nlinarith
  · intro k
    rw [hclosed k]
    have : 0 < e ^ k := pow_pos he0 k
    nlinarith
  · have ht_eq : t = fun k ↦ T_Z * (1 - e ^ k) := funext hclosed
    rw [ht_eq]
    have he_lim : Tendsto (fun k : ℕ ↦ e ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one he0.le he1
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub he_lim).const_mul T_Z

/-- **Positive dwell time rules out Zeno accumulation**:
if `t 0 = 0` and `∀ k, t k + τ_d ≤ t (k + 1)` with `τ_d > 0`, then `∀ k, k * τ_d ≤ t k`
and `t k → +∞`. -/
theorem dwell_time_prevents_zeno {τ_d : ℝ} (hτ_d : 0 < τ_d) {t : ℕ → ℝ}
    (ht0 : t 0 = 0) (hdwell : ∀ k, t k + τ_d ≤ t (k + 1)) :
    (∀ k : ℕ, (k : ℝ) * τ_d ≤ t k) ∧ Tendsto t atTop atTop := by
  have hge : ∀ k : ℕ, (k : ℝ) * τ_d ≤ t k := by
    intro k; induction k with
    | zero => simp [ht0]
    | succ k ih => push_cast; linarith [hdwell k]
  exact ⟨hge, tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_mul_const hτ_d)⟩

end Counterexamples

end OptimizationDynamics.Systems.HybridSwitchingStability
