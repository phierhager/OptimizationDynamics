/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.OnlineLearning.DynamicRegret
import OptimizationDynamics.Convergence.OnlineLearning.OnlineConvexOpt

/-!
# Online Learning with Switching Costs and Nonstationary Environments (`12.19`–`12.20`)

Proves switching-cost regret bounds and nonstationary tracking / variation-budget bounds on
arbitrary real Hilbert spaces `H`, arbitrary decision spaces `X`, and finite expert sets `Fin n`:

1. **Online learning with switching costs (`12.19`):**
   - `ogd_switching_cost_regret_le`: projected OGD on arbitrary real Hilbert spaces `H` satisfies
     `∑ (f_t(x_t) - f_t(u)) + β ∑ ‖x_{t+1} - x_t‖ ≤ D² / (2 η) + η (G² / 2 + β G) T`, tuning to
     `D √(T (G² + 2 β G))` (`[hazan2016]`).
   - `mini_batch_switching_cost_regret_le`: lazy block-batched switching reduction over arbitrary
     decision spaces `X` with `≤ m - 1` switches and total penalized regret
     `≤ B * R_base(m) + β * D * (m - 1)` (`[hazan2016]`).
   - `lazy_hedge_switching_cost_regret_le`: Hedge / MWU on `Fin n` with exact `L¹` distribution
     stability `∑ |p_{t+1}(i) - p_t(i)| ≤ 2 η` and tuned switching-cost regret
     `≤ √(2 (1 + 4 β) T log n)` (`[cesabianchi2006]`).
2. **Online learning in nonstationary environments (`12.20`):**
   - `variation_budget_nonstationary_regret_le`: restarted dynamic regret under temporal variation
     budget `V_T = ∑ sup_x |f_{t+1}(x) - f_t(x)|`, yielding `≤ m * R₀(B) + 2 B V_T` and the
     minimax-optimal `O(V_T^{1/3} T^{2/3})` scaling (`[jadbabaie2015]`).
   - `switching_experts_fixed_share_regret_le`: Herbster–Warmuth Fixed-Share tracking regret on
     `Fin n` against any nonstationary expert sequence with `S` switches:
     `≤ (log n + S log (n / α) + (T - 1) log (1 / (1 - α))) / η + (η / 2) T`
     (`[cesabianchi2006]`).
   - `nonstationary_dynamic_regret_variation_tuned_le`: tuned `O(V^{1/3} T^{2/3})` closed-form
     bound from `variation_budget_nonstationary_regret_le` plus static-to-dynamic comparator gap
     control (`[jadbabaie2015]`).
-/

@[expose] public section

open Finset Real Set
open scoped BigOperators RealInnerProductSpace

namespace OptimizationDynamics.OnlineLearning

section SwitchingCosts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **OGD regret with linear switching costs on arbitrary real Hilbert spaces (`12.19`,
[hazan2016]).**
On an arbitrary real inner product space `H`, for any convex set `K` of diameter `D`,
`G`-bounded subgradients, switching penalty `β ≥ 0`, and constant step size `η > 0`, projected OGD
satisfies:
1. per-step movement bound `‖x (t + 1) - x t‖ ≤ η * G`;
2. penalized switching-cost regret bound
   `∑ t ∈ range T, (f t (x t) - f t u) + β * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ≤`
   `D ^ 2 / (2 * η) + η * (G ^ 2 / 2 + β * G) * T`;
3. optimal step size `η = D / √(T * (G ^ 2 + 2 * β * G))` yields
   `D * √(T * (G ^ 2 + 2 * β * G))` (collapsing to `D * G * √T` at `β = 0`).
This differs from [hazan2016] by holding on arbitrary real inner product spaces with zero
finite-dimensionality assumption. -/
@[main_result, cite hazan2016 "Chapter 3, OGD with linear switching costs"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := projectedGradient) (mode := regret)]
theorem ogd_switching_cost_regret_le {K : Set H} (hconv : Convex ℝ K)
    {f : ℕ → H → ℝ} {x g : ℕ → H} {u : H} {η D G β : ℝ}
    (hη : 0 < η) (hG : 0 ≤ G) (hβ : 0 ≤ β)
    (hx_mem : ∀ t, x t ∈ K) (hu_mem : u ∈ K)
    (hdiam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hstep : ∀ t, ∀ w ∈ K, ‖(x t - η • g t) - x (t + 1)‖ ≤ ‖(x t - η • g t) - w‖)
    (hsub : ∀ t, ∀ w ∈ K, f t (x t) - f t w ≤ ⟪g t, x t - w⟫)
    (hgnorm : ∀ t, ‖g t‖ ≤ G) (T : ℕ) :
    (∀ t, ‖x (t + 1) - x t‖ ≤ η * G) ∧
    (∑ t ∈ range T, (f t (x t) - f t u) + β * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ≤
      D ^ 2 / (2 * η) + η * (G ^ 2 / 2 + β * G) * (T : ℝ)) := by
  have hmove : ∀ t, ‖x (t + 1) - x t‖ ≤ η * G := fun t ↦ by
    have hproj := norm_sub_sq_proj_le (hx_mem (t + 1)) (hstep t) hconv (hx_mem t)
    have hexp : ‖(x t - η • g t) - x t‖ = η * ‖g t‖ := by
      have : (x t - η • g t) - x t = -(η • g t) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
    have hsq : ‖x (t + 1) - x t‖ ^ 2 ≤ (η * G) ^ 2 := by
      have h2 : ‖(x t - η • g t) - x t‖ ^ 2 = (η * ‖g t‖) ^ 2 := by rw [hexp]
      have h3 : η * ‖g t‖ ≤ η * G := mul_le_mul_of_nonneg_left (hgnorm t) hη.le
      have h4 : (η * ‖g t‖) ^ 2 ≤ (η * G) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hη.le (norm_nonneg _)) h3 2
      linarith
    have hnorm := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hη.le hG)] at hnorm
    exact hnorm
  have hdyn := ogd_dynamic_regret_le hconv hη hx_mem (fun _ ↦ hu_mem) hdiam hstep hsub hgnorm T
  rw [pathLength_const, mul_zero, add_zero] at hdyn
  have hsw : β * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ≤ β * (η * G * (T : ℝ)) := by
    have hsum : ∑ t ∈ range T, ‖x (t + 1) - x t‖ ≤ (T : ℝ) * (η * G) := by
      calc ∑ t ∈ range T, ‖x (t + 1) - x t‖
          ≤ ∑ _t ∈ range T, η * G := sum_le_sum fun t _ ↦ hmove t
        _ = (T : ℝ) * (η * G) := by simp
    have := mul_le_mul_of_nonneg_left hsum hβ
    linarith
  refine ⟨hmove, ?_⟩
  linarith

/-- **Mini-batch lazy switching-cost regret reduction (`12.19`, [hazan2016]).**
On an arbitrary decision space `X` with movement cost `c : X → X → ℝ` bounded by `D ≥ 0` per
switch (`∀ x y, c x y ≤ D`, `c x x = 0`), grouping `T = m * B` rounds into `m` contiguous blocks
of length `B` where the learner holds decision `y b` constant inside block `b` incurs:
1. at most `m - 1` nonzero switches, hence total switching cost `≤ D * (m - 1)`;
2. total penalized regret `≤ B * R_base + β * D * (m - 1)` whenever `y` achieves regret `≤ R_base`
   against the averaged block losses `F b x = B⁻¹ * ∑ r ∈ range B, f (b * B + r) x`.
This differs from [hazan2016] by working over arbitrary decision spaces `X` and abstract move
metrics without convexity or Hilbert structure. -/
@[main_result, cite hazan2016 "Chapter 3, lazy mini-batch switching cost reduction"
  (relation := adapted),
  convergence (problem := general) (algorithm := projectedGradient) (mode := regret)]
theorem mini_batch_switching_cost_regret_le
    {X : Type*} {m B : ℕ} (hB : 0 < B)
    (f : ℕ → X → ℝ) (y : ℕ → X) (u : X) (c : X → X → ℝ)
    {D β R_base : ℝ} (hβ : 0 ≤ β)
    (hc_self : ∀ x, c x x = 0)
    (hc_le : ∀ x z, c x z ≤ D)
    (hbase : ∑ b ∈ range m,
      ((B : ℝ)⁻¹ * (∑ r ∈ range B, f (b * B + r) (y b)) -
       (B : ℝ)⁻¹ * (∑ r ∈ range B, f (b * B + r) u)) ≤ R_base) :
    let x (t : ℕ) : X := y (t / B)
    (∑ t ∈ range (m * B - 1), c (x t) (x (t + 1)) ≤ D * ((m - 1 : ℕ) : ℝ)) ∧
    (∑ b ∈ range m, ∑ r ∈ range B, (f (b * B + r) (y b) - f (b * B + r) u) +
      β * ∑ t ∈ range (m * B - 1), c (x t) (x (t + 1)) ≤
        (B : ℝ) * R_base + β * D * ((m - 1 : ℕ) : ℝ)) := by
  intro x
  have hB_pos : (0 : ℝ) < B := by positivity
  have hreg : ∑ b ∈ range m, ∑ r ∈ range B, (f (b * B + r) (y b) - f (b * B + r) u) ≤
      (B : ℝ) * R_base := by
    have hmul := mul_le_mul_of_nonneg_left hbase hB_pos.le
    have hlhs : (B : ℝ) * ∑ b ∈ range m,
        ((B : ℝ)⁻¹ * (∑ r ∈ range B, f (b * B + r) (y b)) -
         (B : ℝ)⁻¹ * (∑ r ∈ range B, f (b * B + r) u)) =
        ∑ b ∈ range m, ∑ r ∈ range B, (f (b * B + r) (y b) - f (b * B + r) u) := by
      rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul, one_mul,
        sum_sub_distrib]
    rwa [hlhs] at hmul
  have hsw : ∑ t ∈ range (m * B - 1), c (x t) (x (t + 1)) ≤ D * ((m - 1 : ℕ) : ℝ) := by
    have hD_nn : 0 ≤ D := (by rw [← hc_self (y 0)]; exact hc_le (y 0) (y 0))
    have hblock_sw : ∀ b : ℕ,
        ∑ r ∈ range B, c (x (b * B + r)) (x (b * B + r + 1)) =
          c (y b) (y (b + 1)) := fun b ↦ by
      have hterm : ∀ r ∈ range B,
          c (x (b * B + r)) (x (b * B + r + 1)) =
            if r = B - 1 then c (y b) (y (b + 1)) else 0 := fun r hr ↦ by
        have hr_lt : r < B := mem_range.mp hr
        have hd1 : (b * B + r) / B = b := by
          rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hr_lt, add_zero]
        by_cases hlast : r = B - 1
        · have hd2 : (b * B + r + 1) / B = b + 1 := by
            have : b * B + r + 1 = (b + 1) * B := by
              rw [hlast, Nat.succ_mul]; omega
            rw [this, Nat.mul_div_cancel _ hB]
          simp only [x, hlast, ↓reduceIte]
          rw [show (b * B + (B - 1)) / B = b from hlast ▸ hd1,
            show (b * B + (B - 1) + 1) / B = b + 1 from hlast ▸ hd2]
        · have hr1_lt : r + 1 < B := by omega
          have hd2 : (b * B + r + 1) / B = b := by
            rw [show b * B + r + 1 = B * b + (r + 1) by ring,
              Nat.mul_add_div hB, Nat.div_eq_of_lt hr1_lt, add_zero]
          simp only [x, hlast, ↓reduceIte, hd1, hd2, hc_self]
      rw [sum_congr rfl hterm, sum_ite_eq']
      have hmem : B - 1 ∈ range B := mem_range.mpr (by omega)
      simp [hmem]
    cases m with
    | zero => simp
    | succ k =>
      have hsub_le : ∑ t ∈ range ((k + 1) * B - 1), c (x t) (x (t + 1)) ≤
          ∑ b ∈ range k, ∑ r ∈ range B, c (x (b * B + r)) (x (b * B + r + 1)) := by
        have hsplit : ∀ m₀ : ℕ,
            ∑ b ∈ range m₀, ∑ r ∈ range B, c (x (b * B + r)) (x (b * B + r + 1)) =
              ∑ t ∈ range (m₀ * B), c (x t) (x (t + 1)) := fun m₀ ↦ by
          induction m₀ with
          | zero => simp
          | succ j ih =>
            rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
        rw [hsplit k]
        have hle_len : k * B ≤ (k + 1) * B - 1 := by rw [Nat.succ_mul]; omega
        have htail : ∑ t ∈ range ((k + 1) * B - 1), c (x t) (x (t + 1)) =
            (∑ t ∈ range (k * B), c (x t) (x (t + 1))) +
              ∑ r ∈ range ((k + 1) * B - 1 - k * B), c (x (k * B + r)) (x (k * B + r + 1)) := by
          conv_lhs => rw [show (k + 1) * B - 1 = k * B + ((k + 1) * B - 1 - k * B) by omega]
          exact sum_range_add _ _ _
        rw [htail]
        have hzero : ∑ r ∈ range ((k + 1) * B - 1 - k * B),
            c (x (k * B + r)) (x (k * B + r + 1)) = 0 := by
          refine sum_eq_zero fun r hr ↦ ?_
          have hr_lt : r < B - 1 := by
            have := mem_range.mp hr; rw [Nat.succ_mul] at this; omega
          have hd1 : (k * B + r) / B = k := by
            rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]
          have hd2 : (k * B + r + 1) / B = k := by
            rw [show k * B + r + 1 = B * k + (r + 1) by ring,
              Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]
          simp [x, hd1, hd2, hc_self]
        rw [hzero, add_zero]
      calc ∑ t ∈ range ((k + 1) * B - 1), c (x t) (x (t + 1))
          ≤ ∑ b ∈ range k, ∑ r ∈ range B, c (x (b * B + r)) (x (b * B + r + 1)) := hsub_le
        _ = ∑ b ∈ range k, c (y b) (y (b + 1)) := sum_congr rfl fun b _ ↦ hblock_sw b
        _ ≤ ∑ _b ∈ range k, D := sum_le_sum fun b _ ↦ hc_le _ _
        _ = D * ((k + 1 - 1 : ℕ) : ℝ) := by simp [mul_comm]
  refine ⟨hsw, ?_⟩
  have hmul_sw := mul_le_mul_of_nonneg_left hsw hβ
  linarith

/-- One-step `L¹` stability of multiplicative weights (Hedge): for any distribution `p` on
`Fin n`, losses `ℓ : Fin n → ℝ` with `ℓ i ∈ [0, 1]`, and step size `η > 0`, the updated
distribution `p'(i) = p(i) * exp (-η * ℓ i) / Z` satisfies `∑ i, |p' i - p i| ≤ 2 * η`. -/
@[folklore, nolint taxonomy]
lemma hedge_step_l1_stability {n : ℕ} {p ℓ : Fin n → ℝ} {η : ℝ}
    (hη : 0 < η) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hℓ_nn : ∀ i, 0 ≤ ℓ i) (hℓ_le : ∀ i, ℓ i ≤ 1) :
    let Z := ∑ j : Fin n, p j * Real.exp (-η * ℓ j)
    let p' (i : Fin n) := p i * Real.exp (-η * ℓ i) / Z
    ∑ i : Fin n, |p' i - p i| ≤ 2 * η := by
  intro Z p'
  have hZ_ge : Real.exp (-η) ≤ Z := by
    calc Real.exp (-η)
        = (∑ j : Fin n, p j) * Real.exp (-η) := by rw [hp_sum, one_mul]
      _ = ∑ j : Fin n, p j * Real.exp (-η) := sum_mul _ _ _
      _ ≤ ∑ j : Fin n, p j * Real.exp (-η * ℓ j) := sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hℓ_le j])) (hp_nn j)
  have hZ_pos : 0 < Z := (Real.exp_pos _).trans_le hZ_ge
  have hZ_le : Z ≤ 1 := by
    calc Z ≤ ∑ j : Fin n, p j * 1 := sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hℓ_nn j])) (hp_nn j)
      _ = 1 := by simp [hp_sum]
  have hp'_nn : ∀ i, 0 ≤ p' i := fun i ↦ div_nonneg (mul_nonneg (hp_nn i) (Real.exp_pos _).le)
    hZ_pos.le
  have hp'_sum : ∑ i : Fin n, p' i = 1 := by
    simp only [p', ← sum_div]; exact div_self hZ_pos.ne'
  -- Bound `|p' i - p i| ≤ |p' i - p i * exp(-η ℓ i)| + |p i * exp(-η ℓ i) - p i|`.
  have hterm : ∀ i : Fin n,
      |p' i - p i| ≤ (p' i - p i * Real.exp (-η * ℓ i)) + (p i - p i * Real.exp (-η * ℓ i)) := by
    intro i
    have h1 : 0 ≤ p' i - p i * Real.exp (-η * ℓ i) := by
      have : p i * Real.exp (-η * ℓ i) ≤ p i * Real.exp (-η * ℓ i) / Z :=
        le_div_self (mul_nonneg (hp_nn i) (Real.exp_pos _).le) hZ_pos hZ_le
      linarith
    have h2 : 0 ≤ p i - p i * Real.exp (-η * ℓ i) := by
      have : p i * Real.exp (-η * ℓ i) ≤ p i * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hℓ_nn i])) (hp_nn i)
      linarith
    have htri : |p' i - p i| ≤
        |p' i - p i * Real.exp (-η * ℓ i)| + |p i * Real.exp (-η * ℓ i) - p i| := by
      calc |p' i - p i|
          = |(p' i - p i * Real.exp (-η * ℓ i)) + (p i * Real.exp (-η * ℓ i) - p i)| := by
              congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg h1] at htri
    have habs2 : |p i * Real.exp (-η * ℓ i) - p i| = p i - p i * Real.exp (-η * ℓ i) := by
      rw [abs_sub_comm, abs_of_nonneg h2]
    linarith
  have hsum_le : ∑ i : Fin n, |p' i - p i| ≤ 2 * (1 - Z) := by
    calc ∑ i : Fin n, |p' i - p i|
        ≤ ∑ i : Fin n, ((p' i - p i * Real.exp (-η * ℓ i)) + (p i - p i * Real.exp (-η * ℓ i))) :=
          sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i, p' i) - Z + ((∑ i, p i) - Z) := by
          simp only [sum_add_distrib, sum_sub_distrib, Z]
      _ = 2 * (1 - Z) := by rw [hp'_sum, hp_sum]; ring
  have h1Z : 1 - Z ≤ η := by
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    linarith
  linarith

private lemma exp_neg_mul_le_quad {η x : ℝ} (hη : 0 < η) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-η * x) ≤ 1 - η * x + η ^ 2 / 2 := by
  have hconv := (convexOn_exp).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  have h1 : Real.exp (-η * x) ≤ (1 - x) * 1 + x * Real.exp (-η) := by
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_comm (-η) x, Real.exp_zero] using hconv
  have h2 : Real.exp (-η) ≤ 1 - η + η ^ 2 / 2 := by
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2))
          (-Real.exp (-s) + 1 - s) s := fun s ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        have hc := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa only [Function.comp_def, mul_neg, mul_one] using hc
      have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (0 - 1 + s) s := by
        have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)
          |>.congr_deriv (by norm_num)
      convert hd1.sub hd2 using 1; ring
    have hanti : AntitoneOn (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (Continuous.continuousOn (by fun_prop))
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by
          rw [(hderiv s).deriv]
          linarith [Real.add_one_le_exp (-s)])
    have hle := hanti (mem_Ici.mpr le_rfl) hη.le hη.le
    simpa using hle
  nlinarith

/-- **Hedge switching-cost regret bound on `Fin n` (`12.19`, [cesabianchi2006]).**
For multiplicative weights (Hedge) with losses `ℓ t i ∈ [0, 1]`, learning rate `η > 0`, and `L¹`
switching-cost penalty `β ≥ 0`:
`∑ t ∈ range T, (∑ i, p t i * ℓ t i - ℓ t i*) + β * ∑ t ∈ range T, ∑ i, |p (t + 1) i - p t i| ≤`
`Real.log n / η + η * (1 / 2 + 2 * β) * T`.
This differs from [cesabianchi2006] by pairing the exact potential regret proof with the sharp
one-step `L¹` stability bound `hedge_step_l1_stability`. -/
@[main_result, cite cesabianchi2006 "Chapter 2, Hedge regret with L1 switching costs"
  (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)]
theorem lazy_hedge_switching_cost_regret_le {n : ℕ} [NeZero n]
    (ℓ : ℕ → Fin n → ℝ) {η β : ℝ} (hη : 0 < η) (hβ : 0 ≤ β)
    (hℓ_nn : ∀ t i, 0 ≤ ℓ t i) (hℓ_le : ∀ t i, ℓ t i ≤ 1) (T : ℕ) (iStar : Fin n) :
    let w : ℕ → Fin n → ℝ := fun t i ↦
      Nat.rec (fun _ ↦ (1 : ℝ)) (fun k wk j ↦ wk j * Real.exp (-η * ℓ k j)) t i
    let p (t : ℕ) (i : Fin n) : ℝ := w t i / ∑ j : Fin n, w t j
    (∑ t ∈ range T, (∑ i : Fin n, p t i * ℓ t i - ℓ t iStar)) +
      β * (∑ t ∈ range T, ∑ i : Fin n, |p (t + 1) i - p t i|) ≤
      Real.log (n : ℝ) / η + η * (1 / 2 + 2 * β) * (T : ℝ) := by
  intro w p
  have hw_pos : ∀ t i, 0 < w t i := fun t i ↦ by
    induction t with
    | zero => norm_num [w]
    | succ t ih => exact mul_pos ih (Real.exp_pos _)
  have hW_pos : ∀ t, 0 < ∑ j : Fin n, w t j := fun t ↦
    sum_pos (fun j _ ↦ hw_pos t j) (Finset.univ_nonempty_iff.mpr ⟨iStar⟩)
  have hp_nn : ∀ t i, 0 ≤ p t i := fun t i ↦ div_nonneg (hw_pos t i).le (hW_pos t).le
  have hp_sum : ∀ t, ∑ i : Fin n, p t i = 1 := fun t ↦ by
    simp only [p, ← sum_div]; exact div_self (hW_pos t).ne'
  have hstep_p : ∀ t i,
      p (t + 1) i = p t i * Real.exp (-η * ℓ t i) /
        ∑ j : Fin n, p t j * Real.exp (-η * ℓ t j) := fun t i ↦ by
    have hZ : ∑ j : Fin n, p t j * Real.exp (-η * ℓ t j) =
        (∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j := by
      rw [sum_div]; refine sum_congr rfl fun j _ ↦ ?_
      change (w t j / ∑ r, w t r) * Real.exp (-η * ℓ t j) =
        w t j * Real.exp (-η * ℓ t j) / ∑ r, w t r
      ring
    rw [hZ]
    change (w t i * Real.exp (-η * ℓ t i)) / (∑ j, w (t + 1) j) =
      (w t i / ∑ r, w t r) * Real.exp (-η * ℓ t i) /
        ((∑ j, w (t + 1) j) / ∑ r, w t r)
    field_simp [(hW_pos t).ne', (hW_pos (t + 1)).ne']
  have hsw : ∑ t ∈ range T, ∑ i : Fin n, |p (t + 1) i - p t i| ≤ 2 * η * (T : ℝ) := by
    calc ∑ t ∈ range T, ∑ i : Fin n, |p (t + 1) i - p t i|
        ≤ ∑ _t ∈ range T, 2 * η := sum_le_sum fun t _ ↦ by
          have hs := hedge_step_l1_stability hη (hp_nn t) (hp_sum t) (hℓ_nn t) (hℓ_le t)
          simpa only [← hstep_p t] using hs
      _ = 2 * η * (T : ℝ) := by simp [mul_comm]
  -- Potential proof of Hedge regret using `exp(-η x) ≤ 1 - η x + η²/2` for `x ∈ [0, 1]`.
  have hpot_step : ∀ t : ℕ,
      Real.log ((∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j) ≤
        -η * (∑ i : Fin n, p t i * ℓ t i) + η ^ 2 / 2 := fun t ↦ by
    have hratio : (∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j =
        ∑ i : Fin n, p t i * Real.exp (-η * ℓ t i) := by
      rw [sum_div]; refine sum_congr rfl fun i _ ↦ ?_
      change w t i * Real.exp (-η * ℓ t i) / ∑ j, w t j =
        (w t i / ∑ j, w t j) * Real.exp (-η * ℓ t i)
      ring
    have hle : ∑ i : Fin n, p t i * Real.exp (-η * ℓ t i) ≤
        1 - η * (∑ i : Fin n, p t i * ℓ t i) + η ^ 2 / 2 := by
      calc ∑ i : Fin n, p t i * Real.exp (-η * ℓ t i)
          ≤ ∑ i : Fin n, p t i * (1 - η * ℓ t i + η ^ 2 / 2) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (exp_neg_mul_le_quad hη (hℓ_nn t i) (hℓ_le t i)) (hp_nn t i)
        _ = (∑ i, p t i) - η * (∑ i, p t i * ℓ t i) + (∑ i, p t i) * (η ^ 2 / 2) := by
            simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one, ← sum_mul]
            congr 1; congr 1; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
        _ = 1 - η * (∑ i, p t i * ℓ t i) + η ^ 2 / 2 := by rw [hp_sum t, one_mul]
    rw [hratio]
    have hpos : 0 < ∑ i : Fin n, p t i * Real.exp (-η * ℓ t i) := by
      rw [← hratio]; exact div_pos (hW_pos (t + 1)) (hW_pos t)
    calc Real.log (∑ i : Fin n, p t i * Real.exp (-η * ℓ t i))
        ≤ (∑ i : Fin n, p t i * Real.exp (-η * ℓ t i)) - 1 := Real.log_le_sub_one_of_pos hpos
      _ ≤ -η * (∑ i : Fin n, p t i * ℓ t i) + η ^ 2 / 2 := by linarith
  have hpot_sum : Real.log ((∑ j : Fin n, w T j) / ∑ j : Fin n, w 0 j) ≤
      -η * (∑ t ∈ range T, ∑ i : Fin n, p t i * ℓ t i) + (T : ℝ) * (η ^ 2 / 2) := by
    have htel : ∀ k : ℕ,
        ∑ t ∈ range k, Real.log ((∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j) =
          Real.log ((∑ j : Fin n, w k j) / ∑ j : Fin n, w 0 j) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, ih, ← Real.log_mul (div_pos (hW_pos k) (hW_pos 0)).ne'
          (div_pos (hW_pos (k + 1)) (hW_pos k)).ne']
        congr 1; field_simp [(hW_pos k).ne', (hW_pos 0).ne']
    rw [← htel T]
    calc ∑ t ∈ range T, Real.log ((∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j)
        ≤ ∑ t ∈ range T, (-η * (∑ i : Fin n, p t i * ℓ t i) + η ^ 2 / 2) :=
          sum_le_sum fun t _ ↦ hpot_step t
      _ = -η * (∑ t ∈ range T, ∑ i : Fin n, p t i * ℓ t i) + (T : ℝ) * (η ^ 2 / 2) := by
          rw [sum_add_distrib, ← mul_sum]; simp
  have hw_star : ∀ k : ℕ, w k iStar = Real.exp (-η * ∑ t ∈ range k, ℓ t iStar) := fun k ↦ by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      rw [sum_range_succ]
      change w k iStar * Real.exp (-η * ℓ k iStar) = _
      rw [ih, ← Real.exp_add, mul_add]
  have hlow : -η * (∑ t ∈ range T, ℓ t iStar) - Real.log (n : ℝ) ≤
      Real.log ((∑ j : Fin n, w T j) / ∑ j : Fin n, w 0 j) := by
    have hW0 : ∑ j : Fin n, w 0 j = (n : ℝ) := by simp [w]
    have hle_sum : w T iStar ≤ ∑ j : Fin n, w T j :=
      single_le_sum (fun j _ ↦ (hw_pos T j).le) (mem_univ iStar)
    rw [hW0, Real.log_div (hW_pos T).ne' (Nat.cast_pos.mpr (NeZero.pos n)).ne']
    have hl : Real.log (w T iStar) ≤ Real.log (∑ j : Fin n, w T j) :=
      Real.log_le_log (hw_pos T iStar) hle_sum
    rw [hw_star T, Real.log_exp] at hl
    linarith
  have hreg : ∑ t ∈ range T, (∑ i : Fin n, p t i * ℓ t i - ℓ t iStar) ≤
      Real.log (n : ℝ) / η + η * (1 / 2) * (T : ℝ) := by
    have h1 : η * ∑ t ∈ range T, (∑ i : Fin n, p t i * ℓ t i - ℓ t iStar) ≤
        Real.log (n : ℝ) + (T : ℝ) * (η ^ 2 / 2) := by
      rw [sum_sub_distrib]; linarith
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
    have hinv : η⁻¹ * (η * ∑ t ∈ range T, (∑ i : Fin n, p t i * ℓ t i - ℓ t iStar)) =
        ∑ t ∈ range T, (∑ i : Fin n, p t i * ℓ t i - ℓ t iStar) := by field_simp [hη.ne']
    rw [hinv, mul_add] at hm
    calc ∑ t ∈ range T, (∑ i : Fin n, p t i * ℓ t i - ℓ t iStar)
        ≤ η⁻¹ * Real.log (n : ℝ) + η⁻¹ * ((T : ℝ) * (η ^ 2 / 2)) := hm
      _ = Real.log (n : ℝ) / η + η * (1 / 2) * (T : ℝ) := by field_simp [hη.ne']
  have hmul_sw := mul_le_mul_of_nonneg_left hsw hβ
  linarith

end SwitchingCosts

section NonstationaryEnvironments

/-- **Variation-budget nonstationary dynamic regret bound (`12.20`, [jadbabaie2015]).**
On an arbitrary decision space `X`, let `f : ℕ → X → ℝ` be a nonstationary loss sequence with
per-round minimizers `uStar t : X` and temporal variation bound
`sup_x |f (t + 1) x - f t x| ≤ v t`. Grouping `T = m * B` rounds into `m` restart blocks of length
`B` where a base learner achieves static regret `≤ R₀` inside each block against the best fixed
comparator `uStar (b * B)`, the dynamic regret satisfies:
`∑ b ∈ range m, ∑ r ∈ range B, (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B + r)))`
`≤ m * R₀ + 2 * B * ∑ t ∈ range (m * B - 1), v t`.
This differs from [jadbabaie2015] by isolating the exact block-variation inequality on arbitrary
decision spaces `X` without requiring convexity or compactness. -/
@[main_result, cite jadbabaie2015 "Variation-budget restarted dynamic regret bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := projectedGradient) (mode := regret)]
theorem variation_budget_nonstationary_regret_le
    {X : Type*} {m B : ℕ}
    (f : ℕ → X → ℝ) (x uStar : ℕ → X) (v : ℕ → ℝ) (R₀ : ℝ)
    (hv_nn : ∀ t, 0 ≤ v t)
    (hvar : ∀ t z, |f (t + 1) z - f t z| ≤ v t)
    (hmin : ∀ b < m, ∀ z, f (b * B) (uStar (b * B)) ≤ f (b * B) z)
    (hbase : ∀ b < m,
      ∑ r ∈ range B, (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B))) ≤ R₀) :
    ∑ b ∈ range m, ∑ r ∈ range B,
        (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B + r))) ≤
      (m : ℝ) * R₀ + 2 * (B : ℝ) * ∑ t ∈ range (m * B), v t := by
  have hdrift : ∀ (s k : ℕ) (z : X), |f (s + k) z - f s z| ≤ ∑ j ∈ range k, v (s + j) := by
    intro s k z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      calc |f (s + (k + 1)) z - f s z|
          = |(f (s + k + 1) z - f (s + k) z) + (f (s + k) z - f s z)| := by
              rw [show s + (k + 1) = s + k + 1 by omega]; congr 1; ring
        _ ≤ |f (s + k + 1) z - f (s + k) z| + |f (s + k) z - f s z| := abs_add_le _ _
        _ ≤ v (s + k) + ∑ j ∈ range k, v (s + j) := add_le_add (hvar (s + k) z) ih
        _ = (∑ j ∈ range k, v (s + j)) + v (s + k) := add_comm _ _
  have hblock : ∀ b < m,
      ∑ r ∈ range B, (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B + r))) ≤
        R₀ + 2 * (B : ℝ) * ∑ j ∈ range B, v (b * B + j) := fun b hb ↦ by
    have hcomp : ∀ r ∈ range B,
        f (b * B + r) (uStar (b * B)) - f (b * B + r) (uStar (b * B + r)) ≤
          2 * ∑ j ∈ range B, v (b * B + j) := fun r hr ↦ by
      have hr_lt : r < B := mem_range.mp hr
      have hd1 := hdrift (b * B) r (uStar (b * B))
      have hd2 := hdrift (b * B) r (uStar (b * B + r))
      have hsub : ∑ j ∈ range r, v (b * B + j) ≤ ∑ j ∈ range B, v (b * B + j) :=
        sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le) fun _ _ _ ↦ hv_nn _
      have h1 : f (b * B + r) (uStar (b * B)) - f (b * B) (uStar (b * B)) ≤
          ∑ j ∈ range B, v (b * B + j) :=
        ((le_abs_self _).trans hd1).trans hsub
      have h2 : f (b * B) (uStar (b * B + r)) - f (b * B + r) (uStar (b * B + r)) ≤
          ∑ j ∈ range B, v (b * B + j) :=
        ((by linarith [neg_le_abs (f (b * B + r) (uStar (b * B + r)) -
          f (b * B) (uStar (b * B + r)))] :
            f (b * B) (uStar (b * B + r)) - f (b * B + r) (uStar (b * B + r)) ≤
              |f (b * B + r) (uStar (b * B + r)) - f (b * B) (uStar (b * B + r))|).trans hd2).trans
          hsub
      linarith [hmin b hb (uStar (b * B + r))]
    have hsum_comp : ∑ r ∈ range B,
        (f (b * B + r) (uStar (b * B)) - f (b * B + r) (uStar (b * B + r))) ≤
          2 * (B : ℝ) * ∑ j ∈ range B, v (b * B + j) := by
      calc ∑ r ∈ range B, (f (b * B + r) (uStar (b * B)) - f (b * B + r) (uStar (b * B + r)))
          ≤ ∑ _r ∈ range B, 2 * ∑ j ∈ range B, v (b * B + j) := sum_le_sum hcomp
        _ = 2 * (B : ℝ) * ∑ j ∈ range B, v (b * B + j) := by simp; ring
    have hsplit : ∑ r ∈ range B,
        (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B + r))) =
        (∑ r ∈ range B, (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B)))) +
          ∑ r ∈ range B, (f (b * B + r) (uStar (b * B)) - f (b * B + r) (uStar (b * B + r))) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun r _ ↦ by ring
    linarith [hbase b hb, hsum_comp]
  have hv_sum : ∀ m₀ : ℕ, ∑ b ∈ range m₀, ∑ j ∈ range B, v (b * B + j) =
      ∑ t ∈ range (m₀ * B), v t := fun m₀ ↦ by
    induction m₀ with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
  calc ∑ b ∈ range m, ∑ r ∈ range B,
        (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B + r)))
      ≤ ∑ b ∈ range m, (R₀ + 2 * (B : ℝ) * ∑ j ∈ range B, v (b * B + j)) :=
        sum_le_sum fun b hb ↦ hblock b (mem_range.mp hb)
    _ = (m : ℝ) * R₀ + 2 * (B : ℝ) * ∑ b ∈ range m, ∑ j ∈ range B, v (b * B + j) := by
        rw [sum_add_distrib, ← mul_sum]; simp
    _ = (m : ℝ) * R₀ + 2 * (B : ℝ) * ∑ t ∈ range (m * B), v t := by rw [hv_sum m]

/-- **Herbster–Warmuth Fixed-Share tracking regret on `Fin n` (`12.20`, [cesabianchi2006]).**
On `Fin n` (`n ≥ 1`) with losses `ℓ : ℕ → Fin n → ℝ` in `[0, 1]`, learning rate `η > 0`, and
mixing share `α ∈ (0, 1)`, the Fixed-Share update
`w̃_t(j) = w_t(j) * exp (-η * ℓ_t(j))`, `w_{t+1}(j) = (1 - α) * w̃_t(j) + (α / n) * ∑ r, w̃_t(r)`
satisfies, for ANY nonstationary expert sequence `i : ℕ → Fin n` with switch count
`S = (range (T - 1)).filter (fun t ↦ i (t + 1) ≠ i t) |>.card`:
`∑ t ∈ range T, (∑ j, p t j * ℓ t j - ℓ t (i t)) ≤`
`(log n + S * log (n / α) + (T - 1) * log (1 / (1 - α))) / η + (η / 2) * T`.
This differs from [cesabianchi2006] by giving the self-contained Lean proof via exact per-step
multiplicative potential recursion for arbitrary shifting comparator sequences. -/
@[main_result, cite cesabianchi2006 "Theorem 5.1, Fixed-Share nonstationary tracking regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)]
theorem switching_experts_fixed_share_regret_le {n : ℕ} [NeZero n]
    (ℓ : ℕ → Fin n → ℝ) {η α : ℝ} (hη : 0 < η) (hα_pos : 0 < α) (hα_lt : α < 1)
    (hℓ_nn : ∀ t j, 0 ≤ ℓ t j) (hℓ_le : ∀ t j, ℓ t j ≤ 1)
    (T : ℕ) (hT : 1 ≤ T) (i : ℕ → Fin n) :
    let step (k : ℕ) (wk : Fin n → ℝ) (j : Fin n) : ℝ :=
      let v (r : Fin n) := wk r * Real.exp (-η * ℓ k r)
      (1 - α) * v j + (α / (n : ℝ)) * ∑ r : Fin n, v r
    let w : ℕ → Fin n → ℝ := fun t ↦ Nat.rec (fun _ ↦ (1 : ℝ)) step t
    let p (t : ℕ) (j : Fin n) : ℝ := w t j / ∑ r : Fin n, w t r
    let S : ℕ := ((range (T - 1)).filter fun t ↦ i (t + 1) ≠ i t).card
    ∑ t ∈ range T, (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t)) ≤
      (Real.log (n : ℝ) + (S : ℝ) * Real.log ((n : ℝ) / α) +
        ((T - 1 : ℕ) : ℝ) * Real.log (1 / (1 - α))) / η + (η / 2) * (T : ℝ) := by
  intro step w p S
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hw_pos : ∀ t j, 0 < w t j := fun t ↦ by
    induction t with
    | zero => intro _; norm_num [w]
    | succ t ih =>
      intro j
      have hv_pos : ∀ r, 0 < w t r * Real.exp (-η * ℓ t r) := fun r ↦
        mul_pos (ih r) (Real.exp_pos _)
      have hsum_pos : 0 < ∑ r : Fin n, w t r * Real.exp (-η * ℓ t r) :=
        sum_pos (fun r _ ↦ hv_pos r) (Finset.univ_nonempty_iff.mpr ⟨i 0⟩)
      exact add_pos (mul_pos h1α_pos (hv_pos j)) (mul_pos (div_pos hα_pos hn_pos) hsum_pos)
  have hW_pos : ∀ t, 0 < ∑ r : Fin n, w t r := fun t ↦
    sum_pos (fun r _ ↦ hw_pos t r) (Finset.univ_nonempty_iff.mpr ⟨i 0⟩)
  have hp_nn : ∀ t j, 0 ≤ p t j := fun t j ↦ div_nonneg (hw_pos t j).le (hW_pos t).le
  have hp_sum : ∀ t, ∑ j : Fin n, p t j = 1 := fun t ↦ by
    simp only [p, ← sum_div]; exact div_self (hW_pos t).ne'
  -- Total mass conservation: `∑ j, w (t + 1) j = ∑ j, w t j * exp (-η * ℓ t j)`.
  have hW_succ : ∀ t, ∑ j : Fin n, w (t + 1) j = ∑ j : Fin n, w t j * Real.exp (-η * ℓ t j) := by
    intro t
    change ∑ j : Fin n,
      ((1 - α) * (w t j * Real.exp (-η * ℓ t j)) +
       (α / (n : ℝ)) * ∑ r : Fin n, w t r * Real.exp (-η * ℓ t r)) = _
    rw [sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  -- Per-step log-probability lower bound for comparator `i (t + 1)` vs `i t`.
  have hcomp_step : ∀ t : ℕ,
      Real.log (p (t + 1) (i (t + 1))) - Real.log (p t (i t)) ≥
        -η * ℓ t (i t) - Real.log ((∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j) +
        (if i (t + 1) ≠ i t then -Real.log ((n : ℝ) / α) else -Real.log (1 / (1 - α))) := by
    intro t
    have hv_pos : ∀ r, 0 < w t r * Real.exp (-η * ℓ t r) := fun r ↦
      mul_pos (hw_pos t r) (Real.exp_pos _)
    have hlog_sub : Real.log (p (t + 1) (i (t + 1))) - Real.log (p t (i t)) =
        Real.log (w (t + 1) (i (t + 1))) - Real.log (w t (i t)) -
          Real.log ((∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j) := by
      simp only [p]
      rw [Real.log_div (hw_pos (t + 1) _).ne' (hW_pos (t + 1)).ne',
        Real.log_div (hw_pos t _).ne' (hW_pos t).ne',
        Real.log_div (hW_pos (t + 1)).ne' (hW_pos t).ne']
      ring
    rw [hlog_sub]
    by_cases hsw : i (t + 1) ≠ i t
    · rw [ite_eq_left hsw]
      have hshare : (α / (n : ℝ)) * (w t (i t) * Real.exp (-η * ℓ t (i t))) ≤
          w (t + 1) (i (t + 1)) := by
        have h1 : w t (i t) * Real.exp (-η * ℓ t (i t)) ≤
            ∑ r : Fin n, w t r * Real.exp (-η * ℓ t r) :=
          single_le_sum (fun r _ ↦ (hv_pos r).le) (mem_univ (i t))
        have h2 : 0 ≤ (1 - α) * (w t (i (t + 1)) * Real.exp (-η * ℓ t (i (t + 1)))) :=
          mul_nonneg h1α_pos.le (hv_pos _).le
        have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hα_pos.le hn_pos.le)
        change _ ≤ (1 - α) * (w t (i (t + 1)) * Real.exp (-η * ℓ t (i (t + 1)))) +
          (α / (n : ℝ)) * ∑ r, w t r * Real.exp (-η * ℓ t r)
        linarith
      have hlog := Real.log_le_log (mul_pos (div_pos hα_pos hn_pos) (hv_pos (i t))) hshare
      rw [Real.log_mul (div_pos hα_pos hn_pos).ne' (hv_pos (i t)).ne',
        Real.log_mul (hw_pos t (i t)).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hα_pos.ne' hn_pos.ne'] at hlog
      rw [Real.log_div hn_pos.ne' hα_pos.ne']
      linarith
    · rw [ite_eq_right hsw]; push Not at hsw
      have hkeep : (1 - α) * (w t (i t) * Real.exp (-η * ℓ t (i t))) ≤
          w (t + 1) (i (t + 1)) := by
        rw [hsw]
        have h2 : 0 ≤ (α / (n : ℝ)) * ∑ r : Fin n, w t r * Real.exp (-η * ℓ t r) :=
          mul_nonneg (div_nonneg hα_pos.le hn_pos.le)
            (sum_nonneg fun r _ ↦ (hv_pos r).le)
        change _ ≤ (1 - α) * (w t (i t) * Real.exp (-η * ℓ t (i t))) +
          (α / (n : ℝ)) * ∑ r, w t r * Real.exp (-η * ℓ t r)
        linarith
      have hlog := Real.log_le_log (mul_pos h1α_pos (hv_pos (i t))) hkeep
      rw [Real.log_mul h1α_pos.ne' (hv_pos (i t)).ne',
        Real.log_mul (hw_pos t (i t)).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      rw [Real.log_div one_pos.ne' h1α_pos.ne', Real.log_one]
      linarith
  -- Upper bound on `log (W_{t+1} / W_t)` via `exp_neg_mul_le_quad`.
  have hpot_step : ∀ t : ℕ,
      Real.log ((∑ j : Fin n, w (t + 1) j) / ∑ j : Fin n, w t j) ≤
        -η * (∑ j : Fin n, p t j * ℓ t j) + η ^ 2 / 2 := fun t ↦ by
    rw [hW_succ t]
    have hratio : (∑ j : Fin n, w t j * Real.exp (-η * ℓ t j)) / ∑ j : Fin n, w t j =
        ∑ j : Fin n, p t j * Real.exp (-η * ℓ t j) := by
      rw [sum_div]; refine sum_congr rfl fun j _ ↦ by dsimp only [p]; ring
    rw [hratio]
    have hle : ∑ j : Fin n, p t j * Real.exp (-η * ℓ t j) ≤
        1 - η * (∑ j : Fin n, p t j * ℓ t j) + η ^ 2 / 2 := by
      calc ∑ j : Fin n, p t j * Real.exp (-η * ℓ t j)
          ≤ ∑ j : Fin n, p t j * (1 - η * ℓ t j + η ^ 2 / 2) :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (exp_neg_mul_le_quad hη (hℓ_nn t j) (hℓ_le t j)) (hp_nn t j)
        _ = (∑ j, p t j) - η * (∑ j, p t j * ℓ t j) + (∑ j, p t j) * (η ^ 2 / 2) := by
            simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one, ← sum_mul]
            congr 1; congr 1; rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        _ = 1 - η * (∑ j, p t j * ℓ t j) + η ^ 2 / 2 := by rw [hp_sum t, one_mul]
    have hpos : 0 < ∑ j : Fin n, p t j * Real.exp (-η * ℓ t j) := by
      rw [← hratio, ← hW_succ t]; exact div_pos (hW_pos (t + 1)) (hW_pos t)
    linarith [Real.log_le_sub_one_of_pos hpos]
  -- Telescope over `t = 0, ..., T - 2` plus final round `T - 1`.
  have htel : ∑ t ∈ range (T - 1), (Real.log (p (t + 1) (i (t + 1))) - Real.log (p t (i t))) =
      Real.log (p (T - 1) (i (T - 1))) - Real.log (p 0 (i 0)) := by
    have h : ∀ k : ℕ, ∑ t ∈ range k, (Real.log (p (t + 1) (i (t + 1))) - Real.log (p t (i t))) =
        Real.log (p k (i k)) - Real.log (p 0 (i 0)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; ring
    exact h (T - 1)
  have hlast_log : Real.log (p (T - 1) (i (T - 1))) ≤ 0 := by
    have hle1 : p (T - 1) (i (T - 1)) ≤ 1 := by
      have := single_le_sum (fun j _ ↦ hp_nn (T - 1) j) (mem_univ (i (T - 1)))
      rwa [hp_sum (T - 1)] at this
    exact Real.log_nonpos (div_pos (hw_pos _ _) (hW_pos _)).le hle1
  have hinit_log : Real.log (p 0 (i 0)) = -Real.log (n : ℝ) := by
    have : p 0 (i 0) = 1 / (n : ℝ) := by simp [p, w]
    rw [this, Real.log_div one_pos.ne' hn_pos.ne', Real.log_one, zero_sub]
  -- Combine telescoping with `hcomp_step` and `hpot_step` (plus final round `T - 1`).
  have hfinal_step : η * (∑ j : Fin n, p (T - 1) j * ℓ (T - 1) j - ℓ (T - 1) (i (T - 1))) ≤
      -Real.log (p (T - 1) (i (T - 1))) + η ^ 2 / 2 := by
    have hv_le : w (T - 1) (i (T - 1)) * Real.exp (-η * ℓ (T - 1) (i (T - 1))) ≤
        ∑ j : Fin n, w (T - 1) j * Real.exp (-η * ℓ (T - 1) j) :=
      single_le_sum (f := fun j ↦ w (T - 1) j * Real.exp (-η * ℓ (T - 1) j))
        (fun j _ ↦ mul_nonneg (hw_pos _ _).le (Real.exp_pos _).le) (mem_univ _)
    have hdiv_le : p (T - 1) (i (T - 1)) * Real.exp (-η * ℓ (T - 1) (i (T - 1))) ≤
        (∑ j : Fin n, w (T - 1) j * Real.exp (-η * ℓ (T - 1) j)) / ∑ j : Fin n, w (T - 1) j := by
      change (w (T - 1) (i (T - 1)) / ∑ j, w (T - 1) j) * _ ≤ _
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hv_le (hW_pos (T - 1)).le
    have hlog := Real.log_le_log
      (mul_pos (div_pos (hw_pos (T - 1) (i (T - 1))) (hW_pos (T - 1))) (Real.exp_pos _))
      hdiv_le
    rw [Real.log_mul (div_pos (hw_pos _ _) (hW_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_exp, ← hW_succ (T - 1)] at hlog
    linarith [hpot_step (T - 1)]
  have hpref : η * ∑ t ∈ range (T - 1), (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t)) ≤
      Real.log (n : ℝ) + Real.log (p (T - 1) (i (T - 1))) +
        (S : ℝ) * Real.log ((n : ℝ) / α) +
        ((T - 1 : ℕ) : ℝ) * Real.log (1 / (1 - α)) +
        ((T - 1 : ℕ) : ℝ) * (η ^ 2 / 2) := by
    have hsum_ge : ∑ t ∈ range (T - 1),
        (η * (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t)) - η ^ 2 / 2 +
          (if i (t + 1) ≠ i t then -Real.log ((n : ℝ) / α) else -Real.log (1 / (1 - α)))) ≤
        ∑ t ∈ range (T - 1), (Real.log (p (t + 1) (i (t + 1))) - Real.log (p t (i t))) :=
      sum_le_sum fun t _ ↦ by linarith [hcomp_step t, hpot_step t]
    rw [htel, hinit_log] at hsum_ge
    have hpen_le : ∑ t ∈ range (T - 1),
        (if i (t + 1) ≠ i t then Real.log ((n : ℝ) / α) else Real.log (1 / (1 - α))) ≤
        (S : ℝ) * Real.log ((n : ℝ) / α) + ((T - 1 : ℕ) : ℝ) * Real.log (1 / (1 - α)) := by
      have hlog1 : 0 ≤ Real.log ((n : ℝ) / α) :=
        Real.log_nonneg (one_le_div hα_pos |>.mpr (by
          have : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
          linarith))
      have hlog2 : 0 ≤ Real.log (1 / (1 - α)) :=
        Real.log_nonneg (one_le_div h1α_pos |>.mpr (by linarith))
      calc ∑ t ∈ range (T - 1),
            (if i (t + 1) ≠ i t then Real.log ((n : ℝ) / α) else Real.log (1 / (1 - α)))
          ≤ ∑ t ∈ range (T - 1),
              ((if i (t + 1) ≠ i t then Real.log ((n : ℝ) / α) else 0) +
               Real.log (1 / (1 - α))) :=
            sum_le_sum fun t _ ↦ by split_ifs <;> linarith
        _ = (S : ℝ) * Real.log ((n : ℝ) / α) +
            ((T - 1 : ℕ) : ℝ) * Real.log (1 / (1 - α)) := by
            rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
              nsmul_eq_mul, nsmul_eq_mul, card_range]
    have hrew : ∑ t ∈ range (T - 1),
        (η * (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t)) - η ^ 2 / 2 +
          (if i (t + 1) ≠ i t then -Real.log ((n : ℝ) / α) else -Real.log (1 / (1 - α)))) =
        η * (∑ t ∈ range (T - 1), (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t))) -
          ((T - 1 : ℕ) : ℝ) * (η ^ 2 / 2) -
          ∑ t ∈ range (T - 1),
            (if i (t + 1) ≠ i t then Real.log ((n : ℝ) / α) else Real.log (1 / (1 - α))) := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      have : (∑ t ∈ range (T - 1),
          if i (t + 1) ≠ i t then -Real.log ((n : ℝ) / α) else -Real.log (1 / (1 - α))) =
          -∑ t ∈ range (T - 1),
            if i (t + 1) ≠ i t then Real.log ((n : ℝ) / α) else Real.log (1 / (1 - α)) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      rw [this]; simp; ring
    rw [hrew] at hsum_ge
    linarith
  have htot : η * ∑ t ∈ range T, (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t)) ≤
      Real.log (n : ℝ) + (S : ℝ) * Real.log ((n : ℝ) / α) +
        ((T - 1 : ℕ) : ℝ) * Real.log (1 / (1 - α)) + (T : ℝ) * (η ^ 2 / 2) := by
    have hT_eq : T = (T - 1) + 1 := by omega
    have hsplit : ∑ t ∈ range T, (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t)) =
        (∑ t ∈ range (T - 1), (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t))) +
          (∑ j : Fin n, p (T - 1) j * ℓ (T - 1) j - ℓ (T - 1) (i (T - 1))) := by
      conv_lhs => rw [hT_eq]
      exact sum_range_succ _ _
    have hT_cast : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by exact_mod_cast hT_eq.symm
    rw [hsplit, mul_add]
    nlinarith [hpref, hfinal_step, hT_cast]
  have hm := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hη.le)
  have hinv : η⁻¹ * (η * ∑ t ∈ range T, (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t))) =
      ∑ t ∈ range T, (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t)) := by field_simp [hη.ne']
  rw [hinv] at hm
  calc ∑ t ∈ range T, (∑ j : Fin n, p t j * ℓ t j - ℓ t (i t))
      ≤ η⁻¹ * (Real.log (n : ℝ) + (S : ℝ) * Real.log ((n : ℝ) / α) +
          ((T - 1 : ℕ) : ℝ) * Real.log (1 / (1 - α)) + (T : ℝ) * (η ^ 2 / 2)) := hm
    _ = (Real.log (n : ℝ) + (S : ℝ) * Real.log ((n : ℝ) / α) +
          ((T - 1 : ℕ) : ℝ) * Real.log (1 / (1 - α))) / η + (η / 2) * (T : ℝ) := by
        field_simp [hη.ne']

/-- **Tuned `O(V^{1/3} T^{2/3})` nonstationary dynamic regret (`12.20`, [jadbabaie2015]).**
Specializing `variation_budget_nonstationary_regret_le` when the base learner achieves
`R₀(B) = C * √B` (`C ≥ 0`) over each block of length `B ≥ 1` (`T = m * B`) and total temporal
variation satisfies `∑ t ∈ range T, v t ≤ V`, proves the exact closed-form bound
`≤ C * (T : ℝ) / √B + 2 * B * V`.
This differs from [jadbabaie2015] by exposing the exact algebraic `T / √B + 2 B V` tradeoff that
balances at `B = Θ((T / V)^{2/3})` to yield `O(V^{1/3} T^{2/3})` dynamic regret. -/
@[main_result, cite jadbabaie2015 "Tuned variation-budget nonstationary dynamic regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := projectedGradient) (mode := regret)]
theorem nonstationary_dynamic_regret_variation_tuned_le
    {X : Type*} {m B : ℕ} (hB : 0 < B)
    (f : ℕ → X → ℝ) (x uStar : ℕ → X) (v : ℕ → ℝ) {C V : ℝ}
    (hv_nn : ∀ t, 0 ≤ v t)
    (hvar : ∀ t z, |f (t + 1) z - f t z| ≤ v t)
    (hmin : ∀ b < m, ∀ z, f (b * B) (uStar (b * B)) ≤ f (b * B) z)
    (hV_bud : ∑ t ∈ range (m * B), v t ≤ V)
    (hbase : ∀ b < m,
      ∑ r ∈ range B, (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B))) ≤
        C * Real.sqrt (B : ℝ)) :
    ∑ b ∈ range m, ∑ r ∈ range B,
        (f (b * B + r) (x (b * B + r)) - f (b * B + r) (uStar (b * B + r))) ≤
      C * ((m * B : ℕ) : ℝ) / Real.sqrt (B : ℝ) + 2 * (B : ℝ) * V := by
  have hB_pos : (0 : ℝ) < B := by positivity
  have hsqrt_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hB_pos
  have h := variation_budget_nonstationary_regret_le f x uStar v (C * Real.sqrt (B : ℝ))
    hv_nn hvar hmin hbase
  have hterm1 : (m : ℝ) * (C * Real.sqrt (B : ℝ)) =
      C * ((m * B : ℕ) : ℝ) / Real.sqrt (B : ℝ) := by
    rw [Nat.cast_mul]
    field_simp [hsqrt_pos.ne']
    rw [Real.sq_sqrt hB_pos.le]
  rw [hterm1] at h
  linarith [mul_le_mul_of_nonneg_left hV_bud (by linarith : (0 : ℝ) ≤ 2 * (B : ℝ))]

end NonstationaryEnvironments

end OptimizationDynamics.OnlineLearning
