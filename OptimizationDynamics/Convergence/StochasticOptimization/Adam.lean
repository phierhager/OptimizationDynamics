/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Process.Filtration
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Adam and AMSGrad convergence and nonconvergence (`8.15`)

Finite-time regret, smooth nonconvex stationarity, and counterexamples for Adam and AMSGrad:

1. **Adam online convex nonconvergence (`adam_online_convex_nonconvergence_counterexample`)**:
   For every `0 ≤ β₁ < 1`, `0 < β₂ < 1` with `β₁² < β₂`, and `ε > 0`, an explicit periodic
   1D convex sequence on `[-1, 1]` keeps all Adam iterates bounded away from `x* = -1`
   (`x t ≥ 1 / 2`) and incurs linear `Ω(T)` regret (`[reddi2018]`).
2. **Adam stochastic nonconvergence (`adam_stochastic_nonconvergence_counterexample`)**:
   For every `0 ≤ β₁ < 1`, `0 < β₂ < 1` with `β₁² < β₂`, there exists a finite uniform i.i.d.
   linear stochastic problem whose population slope is strictly positive (minimized at `-1`) yet
   Adam's expected update step has a strictly positive wrong-way drift (`[reddi2018]`).
3. **AMSGrad convex regret (`amsgrad_convex_regret_le`)**:
   Maintaining the monotonic second-moment envelope `v̂_{t+1} = max v̂_t v_{t+1}` restores
   `O(d √T)` online convex regret on `[-D, D]^d` (`[reddi2018]`).
4. **Adam smooth nonconvex stationarity (`adam_smooth_nonconvex_stationarity_le`)**:
   On `L`-smooth nonconvex objectives with bounded stochastic gradients and martingale-difference
   noise, a momentum-shifted Lyapunov analysis yields a finite-time bound
   `O(1 / (η T) + η + (1 - β₂) + (1 - β₂)²)` (`[defossez2022]`).
-/

noncomputable section

set_option linter.style.longFile 3200

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section Helpers

private lemma adam_clamp_box_nonexpansive {D u y : ℝ} (hD : 0 ≤ D) (hu : |u| ≤ D) :
    let p := max (-D) (min D y)
    |p| ≤ D ∧ (p - u) ^ 2 ≤ (y - u) ^ 2 := by
  intro p
  have hu_le : -D ≤ u ∧ u ≤ D := abs_le.mp hu
  have hp_bd : |p| ≤ D := by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨hp_bd, ?_⟩
  by_cases hy1 : D ≤ y
  · have hp : p = D := by
      dsimp [p]; rw [min_eq_left hy1, max_eq_right (by linarith)]
    rw [hp]
    have h1 : 0 ≤ D - u := by linarith
    have h2 : D - u ≤ y - u := by linarith
    nlinarith
  · by_cases hy2 : y ≤ -D
    · have hp : p = -D := by
        dsimp [p]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hp]
      have h1 : 0 ≤ u + D := by linarith
      have h2 : u + D ≤ u - y := by linarith
      nlinarith
    · have hp : p = y := by
        dsimp [p]; rw [min_eq_right (le_of_not_ge hy1), max_eq_right (le_of_not_ge hy2)]
      rw [hp]

private lemma adam_stronglyMeasurable_fin_pi {Ω : Type*} {d : ℕ} (m : MeasurableSpace Ω)
    {f : Ω → Fin d → ℝ} (hf : ∀ i, StronglyMeasurable[m] (fun ω ↦ f ω i)) :
    StronglyMeasurable[m] f := by
  let : MeasurableSpace Ω := m
  exact stronglyMeasurable_iff_measurable.mpr (measurable_pi_iff.mpr fun i ↦ (hf i).measurable)

private lemma adam_poly2_tendsto_zero {β₂ : ℝ} (hβ0 : 0 < β₂) (hβ1 : β₂ < 1) (N : ℕ) :
    Tendsto (fun k : ℕ ↦ β₂ ^ k * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2)
      atTop (𝓝 0) := by
  let p : ℝ := (1 + β₂) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  let f : ℕ → ℝ := fun k ↦ β₂ ^ k * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hratio : Tendsto (fun k : ℕ ↦
      ((((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1)) ^ 2)
      atTop (𝓝 1) := by
    have h1 : ∀ᶠ k : ℕ in atTop,
        (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) =
          1 + ((N : ℝ) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) := by
      refine eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩
      have hd : (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ≠ 0 := by positivity
      field_simp [hd]; ring
    have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (by positivity : 0 < (N : ℝ) + 1)).atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun k : ℕ ↦ ((N : ℝ) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlin
    have hbase : Tendsto (fun k : ℕ ↦
        (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1))
        atTop (𝓝 1) := by
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
      rw [add_zero] at h0
      exact h0.congr' (EventuallyEq.symm h1)
    simpa only [one_pow] using hbase.pow 2
  have hthr : (1 : ℝ) < p / β₂ := (one_lt_div hβ0).mpr (by dsimp [p]; linarith)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hratio.eventually_le_const hthr)
  have hstep : ∀ k ≥ k₁, f (k + 1) ≤ p * f k := fun k hk ↦ by
    have h1 := hk₁ k hk
    have hd : 0 < (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2 := by positivity
    have hnum : (((k + 1 : ℕ) : ℝ) + 1) * ((N : ℝ) + 1) + 1 =
        ((k : ℝ) + 2) * ((N : ℝ) + 1) + 1 := by push_cast; ring
    have hmul : (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) ^ 2 ≤
        (p / β₂) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2 := by
      rwa [div_pow, div_le_iff₀ hd] at h1
    calc f (k + 1) = β₂ ^ (k + 1) * (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) ^ 2 := by
          dsimp [f]; rw [hnum]
      _ ≤ β₂ ^ (k + 1) * ((p / β₂) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (pow_nonneg hβ0.le _)
      _ = p * f k := by
          dsimp [f]; rw [pow_succ]; field_simp [hβ0.ne']
  have hgeom : ∀ m : ℕ, f (k₁ + m) ≤ p ^ m * f k₁ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc]
      calc f (k₁ + m + 1) ≤ p * f (k₁ + m) := hstep _ (by omega)
        _ ≤ p * (p ^ m * f k₁) := mul_le_mul_of_nonneg_left ih hp0
        _ = p ^ (m + 1) * f k₁ := by rw [pow_succ]; ring
  have htop : Tendsto (fun m : ℕ ↦ p ^ m * f k₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const (f k₁)
  have ht_shift : Tendsto (fun m : ℕ ↦ f (k₁ + m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun m ↦ hf_nn _) hgeom
  dsimp [f] at ht_shift
  simp_rw [Nat.add_comm k₁] at ht_shift
  exact (tendsto_add_atTop_iff_nat k₁).mp ht_shift

private lemma adam_poly1_tendsto_zero {β₁ : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) (N : ℕ) :
    Tendsto (fun k : ℕ ↦ β₁ ^ (k + 1) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2))
      atTop (𝓝 0) := by
  by_cases h0 : β₁ = 0
  · subst h0
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  · have hβpos : 0 < β₁ := lt_of_le_of_ne hβ0 (Ne.symm h0)
    let p : ℝ := (1 + β₁) / 2
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hp1 : p < 1 := by dsimp [p]; linarith
    let f : ℕ → ℝ := fun k ↦ β₁ ^ (k + 1) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2)
    have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by positivity
    have hratio : Tendsto (fun k : ℕ ↦
        (((k : ℝ) + 2) * ((N : ℝ) + 1) + 2) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2))
        atTop (𝓝 1) := by
      have h1 : ∀ᶠ k : ℕ in atTop,
          (((k : ℝ) + 2) * ((N : ℝ) + 1) + 2) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2) =
            1 + ((N : ℝ) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2) := by
        refine eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩
        have hd : (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2) ≠ 0 := by positivity
        field_simp [hd]; ring
      have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ((N : ℝ) + 1) + 2) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (by positivity : 0 < (N : ℝ) + 1)).atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun k : ℕ ↦ ((N : ℝ) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlin
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
      rw [add_zero] at h0
      exact h0.congr' (EventuallyEq.symm h1)
    have hthr : (1 : ℝ) < p / β₁ := (one_lt_div hβpos).mpr (by dsimp [p]; linarith)
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hratio.eventually_le_const hthr)
    have hstep : ∀ k ≥ k₁, f (k + 1) ≤ p * f k := fun k hk ↦ by
      have h1 := hk₁ k hk
      have hd : 0 < (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2) := by positivity
      have hnum : (((k + 1 : ℕ) : ℝ) + 1) * ((N : ℝ) + 1) + 2 =
          ((k : ℝ) + 2) * ((N : ℝ) + 1) + 2 := by push_cast; ring
      have hmul : (((k : ℝ) + 2) * ((N : ℝ) + 1) + 2) ≤
          (p / β₁) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2) := (div_le_iff₀ hd).mp h1
      calc f (k + 1) = β₁ ^ (k + 2) * (((k : ℝ) + 2) * ((N : ℝ) + 1) + 2) := by
            dsimp [f]; rw [hnum]
        _ ≤ β₁ ^ (k + 2) * ((p / β₁) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 2)) :=
            mul_le_mul_of_nonneg_left hmul (pow_nonneg hβpos.le _)
        _ = p * f k := by
            dsimp [f]; rw [pow_succ]; field_simp [hβpos.ne']
    have hgeom : ∀ m : ℕ, f (k₁ + m) ≤ p ^ m * f k₁ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc]
        calc f (k₁ + m + 1) ≤ p * f (k₁ + m) := hstep _ (by omega)
          _ ≤ p * (p ^ m * f k₁) := mul_le_mul_of_nonneg_left ih hp0
          _ = p ^ (m + 1) * f k₁ := by rw [pow_succ]; ring
    have htop : Tendsto (fun m : ℕ ↦ p ^ m * f k₁) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const (f k₁)
    have ht_shift : Tendsto (fun m : ℕ ↦ f (k₁ + m)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
        (fun m ↦ hf_nn _) hgeom
    dsimp [f] at ht_shift
    simp_rw [Nat.add_comm k₁] at ht_shift
    exact (tendsto_add_atTop_iff_nat k₁).mp ht_shift

private lemma adam_clamp_accum (s : ℝ) (u d : ℕ → ℝ) (n : ℕ)
    (hs2 : s ≤ 2) (hu0_lo : 1 - s ≤ u 0) (hu0_hi : u 0 ≤ 1)
    (hd_nn : ∀ j < n, 0 ≤ d j)
    (hu_step : ∀ j < n, u (j + 1) = max (-1) (min 1 (u j + d j)))
    (hsum : s ≤ ∑ j ∈ range n, d j) :
    (∀ j ≤ n, 1 - s ≤ u j ∧ u j ≤ 1) ∧ u n = 1 := by
  have hbd : ∀ j ≤ n, 1 - s ≤ u j ∧ u j ≤ 1 := fun j hj ↦ by
    induction j with
    | zero => exact ⟨hu0_lo, hu0_hi⟩
    | succ k ih =>
      have hk : k < n := hj
      have hih := ih hk.le
      rw [hu_step k hk]
      refine ⟨le_max_of_le_right
        (le_min (by linarith [hih.1, hd_nn k hk]) (by linarith [hih.1, hd_nn k hk])),
        max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨hbd, ?_⟩
  by_contra hne
  have hlt : u n < 1 := lt_of_le_of_ne (hbd n le_rfl).2 hne
  have h_all_lt : ∀ j ≤ n, u j < 1 := fun j hj ↦ by
    have hmono : ∀ a b, b ≤ n → a ≤ b → u a ≤ u b := fun a b hb hab ↦ by
      induction hab with
      | refl => exact le_rfl
      | @step m hm ih =>
        have hmn : m < n := hb
        refine (ih hmn.le).trans ?_
        rw [hu_step m hmn]
        exact le_max_of_le_right (le_min (hbd m hmn.le).2 (by linarith [hd_nn m hmn]))
    exact lt_of_le_of_lt (hmono j n le_rfl hj) hlt
  have h_eq : ∀ j ≤ n, u j = u 0 + ∑ k ∈ range j, d k := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      have hm : m < n := hj
      have hstep := hu_step m hm
      have hmin : min 1 (u m + d m) = u m + d m := by
        by_cases h : u m + d m ≤ 1
        · exact min_eq_right h
        · exfalso
          have hm1 : 1 ≤ min 1 (u m + d m) := le_min le_rfl (le_of_not_ge h)
          have hu1 : 1 ≤ u (m + 1) := by rw [hstep]; exact le_max_of_le_right hm1
          linarith [h_all_lt (m + 1) hj]
      rw [hmin, max_eq_right (by linarith [(hbd m hm.le).1, hd_nn m hm])] at hstep
      rw [hstep, ih hm.le, sum_range_succ]; ring
  linarith [h_eq n le_rfl, h_all_lt n le_rfl]

end Helpers

section AdamCounterexample

/-- Projected 1D Adam recursion on `[-1, 1]`:
`m (t + 1) = β₁ * m t + (1 - β₁) * g t`,
`v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2`,
`x (t + 1) = max (-1) (min 1 (x t - η t * m (t + 1) / √(v (t + 1) + ε)))`. -/
def adam1DProjIter (β₁ β₂ ε m₀ v₀ : ℝ) (η g : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ × ℝ × ℝ :=
  Nat.rec (x₀, m₀, v₀) fun t prev ↦
    let mnext := β₁ * prev.2.1 + (1 - β₁) * g t
    let vnext := β₂ * prev.2.2 + (1 - β₂) * g t ^ 2
    let xnext := max (-1) (min 1 (prev.1 - η t * mnext / Real.sqrt (vnext + ε)))
    (xnext, mnext, vnext)

private lemma adam1D_period_step {β₁ β₂ ε α C_grad : ℝ} {N k₀ K : ℕ}
    {x m_it v g : ℕ → ℝ}
    (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1) (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1)
    (hβ_ratio : β₁ ^ 2 < β₂) (hε : 0 < ε) (hN4 : 4 ≤ N) (hK_eq : K = (k₀ + 1) * (N + 1))
    (hC_ge4 : 4 ≤ C_grad)
    (hk₀_v : β₂ ^ k₀ * C_grad ^ 2 ≤ 1)
    (hk₀_m : β₁ ^ (k₀ + 1) * (C_grad + 1) ≤ 1 / 2)
    (hα_pos : 0 < α)
    (hα_eq : α = 1 / (2 * (1 / (Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)))))
    (hN_gt : 16 * (2 + ε) * (1 / (Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂))) ^ 2 < (N : ℝ))
    (hN_ge_4AB : 4 * Real.sqrt (2 + ε) *
      (1 / (Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂))) ≤ (N : ℝ))
    (hv_nn : ∀ t, 0 ≤ v t) (hm_bd : ∀ t, |m_it t| ≤ C_grad)
    (hx_step : ∀ t, x (t + 1) = max (-1) (min 1
      (x t - (α / Real.sqrt ((t : ℝ) + 1)) * m_it (t + 1) / Real.sqrt (v (t + 1) + ε))))
    (hm_step : ∀ t, m_it (t + 1) = β₁ * m_it t + (1 - β₁) * g t)
    (hv_step : ∀ t, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hg0_fn : ∀ m, g (m * K) = C_grad)
    (hg_neg_fn : ∀ m j, j + 1 < K → g (m * K + (j + 1)) = -1)
    (p : ℕ) (hxp : x (p * K) = 1) (hvp : v (p * K) ≤ C_grad ^ 2) :
    (∀ j, j < K → 1 / 2 ≤ x (p * K + j) ∧ x (p * K + j) ≤ 1) ∧
    x ((p + 1) * K) = 1 ∧ v ((p + 1) * K) ≤ C_grad ^ 2 := by
  let r : ℝ := β₁ / Real.sqrt β₂
  let A : ℝ := Real.sqrt (2 + ε)
  let B : ℝ := 1 / (Real.sqrt (1 - β₂) * (1 - r))
  let η : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
  have hr_nn : 0 ≤ r := div_nonneg hβ1_nn (Real.sqrt_nonneg _)
  have hr_lt : r < 1 := by
    have hsq : r ^ 2 < 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt hβ2_pos.le, one_pow]
      exact (div_lt_one hβ2_pos).mpr hβ_ratio
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hB_pos : 0 < B := div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith))
  have hC_pos : 0 < C_grad := by linarith
  have hαB : α * B = 1 / 2 := by
    change α * (1 / (Real.sqrt (1 - β₂) * (1 - r))) = 1 / 2
    have hsb1 : Real.sqrt β₂ - β₁ ≠ 0 := by
      intro h
      have h1 : r = 1 := by
        dsimp [r]; rw [div_eq_one_iff_eq (Real.sqrt_pos.mpr hβ2_pos).ne']; linarith
      linarith [hr_lt]
    rw [hα_eq]; dsimp [r]
    field_simp [(Real.sqrt_pos.mpr hβ2_pos).ne',
      (Real.sqrt_pos.mpr (by linarith : 0 < 1 - β₂)).ne',
      (show 1 - β₁ / Real.sqrt β₂ ≠ 0 by exact sub_ne_zero.mpr hr_lt.ne')]
  have hK3 : 3 ≤ K := by rw [hK_eq]; nlinarith [Nat.zero_le k₀, hN4]
  have hη_pos : ∀ t, 0 < η t := fun t ↦ div_pos hα_pos (Real.sqrt_pos.mpr (by positivity))
  have hη_mono : ∀ a b, a ≤ b → η b ≤ η a := fun a b hab ↦ by
    dsimp [η]
    refine div_le_div_of_nonneg_left hα_pos.le (Real.sqrt_pos.mpr (by positivity)) ?_
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hη_le_α : ∀ t, η t ≤ α := fun t ↦ by
    have h := hη_mono 0 t (Nat.zero_le t)
    simpa [η] using h
  have hg0 : g (p * K) = C_grad := hg0_fn p
  have hbv : 0 ≤ β₂ * v (p * K) := mul_nonneg hβ2_pos.le (hv_nn (p * K))
  have hv1_lb : (1 - β₂) * C_grad ^ 2 ≤ v (p * K + 1) := by
    rw [hv_step, hg0]; linarith
  have hv1_ub : v (p * K + 1) ≤ C_grad ^ 2 := by
    rw [hv_step, hg0]
    calc β₂ * v (p * K) + (1 - β₂) * C_grad ^ 2
        ≤ β₂ * C_grad ^ 2 + (1 - β₂) * C_grad ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hvp hβ2_pos.le) le_rfl
      _ = C_grad ^ 2 := by ring
  have hm1_ub : m_it (p * K + 1) ≤ C_grad := (abs_le.mp (hm_bd (p * K + 1))).2
  have hv_tail : ∀ j, j < K → v (p * K + j + 1) ≤ β₂ ^ j * C_grad ^ 2 + 1 ∧
      v (p * K + j + 1) ≤ C_grad ^ 2 ∧
      β₂ ^ j * (1 - β₂) * C_grad ^ 2 ≤ v (p * K + j + 1) := fun j hj ↦ by
    induction j with
    | zero => exact ⟨by linarith, hv1_ub, by simpa using hv1_lb⟩
    | succ j ihj =>
      have hj' : j < K := by omega
      have hih := ihj hj'
      have hgj : g (p * K + (j + 1)) = -1 := hg_neg_fn p j hj
      have hv_eq : v (p * K + (j + 1) + 1) = β₂ * v (p * K + j + 1) + (1 - β₂) := by
        rw [show p * K + (j + 1) + 1 = (p * K + j + 1) + 1 by ring, hv_step,
          show p * K + j + 1 = p * K + (j + 1) by ring, hgj]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hv_eq]
        calc β₂ * v (p * K + j + 1) + (1 - β₂)
            ≤ β₂ * (β₂ ^ j * C_grad ^ 2 + 1) + (1 - β₂) :=
              add_le_add (mul_le_mul_of_nonneg_left hih.1 hβ2_pos.le) le_rfl
          _ = β₂ ^ (j + 1) * C_grad ^ 2 + 1 := by rw [pow_succ]; ring
      · rw [hv_eq]
        have hC2 : 1 ≤ C_grad ^ 2 := by nlinarith [hC_ge4]
        calc β₂ * v (p * K + j + 1) + (1 - β₂)
            ≤ β₂ * C_grad ^ 2 + (1 - β₂) * C_grad ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hih.2.1 hβ2_pos.le)
                (by simpa only [mul_one] using
                  mul_le_mul_of_nonneg_left hC2 (by linarith : 0 ≤ 1 - β₂))
          _ = C_grad ^ 2 := by ring
      · rw [hv_eq]
        calc β₂ ^ (j + 1) * (1 - β₂) * C_grad ^ 2
            = β₂ * (β₂ ^ j * (1 - β₂) * C_grad ^ 2) := by rw [pow_succ]; ring
          _ ≤ β₂ * v (p * K + j + 1) + (1 - β₂) := by
              linarith [mul_le_mul_of_nonneg_left hih.2.2 hβ2_pos.le,
                show 0 ≤ 1 - β₂ by linarith]
  have hm_tail : ∀ j, j < K →
      m_it (p * K + j + 1) ≤ β₁ ^ j * (C_grad + 1) - 1 ∧
      m_it (p * K + j + 1) ≤ β₁ ^ j * C_grad := fun j hj ↦ by
    induction j with
    | zero => exact ⟨by simpa using hm1_ub, by simpa using hm1_ub⟩
    | succ j ihj =>
      have hj' : j < K := by omega
      have hih := ihj hj'
      have hgj : g (p * K + (j + 1)) = -1 := hg_neg_fn p j hj
      have hm_eq : m_it (p * K + (j + 1) + 1) = β₁ * m_it (p * K + j + 1) - (1 - β₁) := by
        rw [show p * K + (j + 1) + 1 = (p * K + j + 1) + 1 by ring, hm_step,
          show p * K + j + 1 = p * K + (j + 1) by ring, hgj]; ring
      have h1 : m_it (p * K + (j + 1) + 1) ≤ β₁ ^ (j + 1) * (C_grad + 1) - 1 := by
        rw [hm_eq]
        calc β₁ * m_it (p * K + j + 1) - (1 - β₁)
            ≤ β₁ * (β₁ ^ j * (C_grad + 1) - 1) - (1 - β₁) :=
              sub_le_sub_right (mul_le_mul_of_nonneg_left hih.1 hβ1_nn) _
          _ = β₁ ^ (j + 1) * (C_grad + 1) - 1 := by rw [pow_succ]; ring
      have h2 : m_it (p * K + (j + 1) + 1) ≤ β₁ ^ (j + 1) * C_grad := by
        have hle : β₁ ^ (j + 1) - 1 ≤ 0 := by
          have := pow_le_one₀ hβ1_nn hβ1_lt.le (n := j + 1)
          linarith
        linarith [h1, show β₁ ^ (j + 1) * (C_grad + 1) - 1 =
          β₁ ^ (j + 1) * C_grad + (β₁ ^ (j + 1) - 1) by ring]
      exact ⟨h1, h2⟩
  have hS_le : ∀ n : ℕ, ∑ u ∈ range n, r ^ u ≤ 1 / (1 - r) := fun n ↦ by
    have hgeom : (1 - r) * ∑ u ∈ range n, r ^ u = 1 - r ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [le_div_iff₀ (by linarith)]
    linarith [pow_nonneg hr_nn n, hgeom]
  have hx_drop_bd : ∀ j, j < K →
      1 - η (p * K) * (1 / Real.sqrt (1 - β₂)) * (∑ u ∈ range (j + 1), r ^ u) ≤
        x (p * K + j + 1) ∧ x (p * K + j + 1) ≤ 1 := fun j hj ↦ by
    induction j with
    | zero =>
      have hx1_eq : x (p * K + 1) =
          max (-1) (min 1 (1 - η (p * K) * m_it (p * K + 1) / Real.sqrt (v (p * K + 1) + ε))) := by
        rw [hx_step, hxp]
      have hstep_bd : -η (p * K) * (1 / Real.sqrt (1 - β₂)) ≤
          -(η (p * K) * m_it (p * K + 1) / Real.sqrt (v (p * K + 1) + ε)) := by
        by_cases hmpos : 0 ≤ m_it (p * K + 1)
        · have hden : Real.sqrt (1 - β₂) * C_grad ≤ Real.sqrt (v (p * K + 1) + ε) := by
            have h1 : (Real.sqrt (1 - β₂) * C_grad) ^ 2 ≤ v (p * K + 1) + ε := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
            exact Real.le_sqrt_of_sq_le h1
          have hsqrt_pos : 0 < Real.sqrt (1 - β₂) * C_grad :=
            mul_pos (Real.sqrt_pos.mpr (by linarith)) hC_pos
          have h1 : η (p * K) * m_it (p * K + 1) / Real.sqrt (v (p * K + 1) + ε) ≤
              η (p * K) * (1 / Real.sqrt (1 - β₂)) := by
            calc η (p * K) * m_it (p * K + 1) / Real.sqrt (v (p * K + 1) + ε)
                ≤ η (p * K) * C_grad / Real.sqrt (v (p * K + 1) + ε) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hm1_ub (hη_pos _).le) (Real.sqrt_nonneg _)
              _ ≤ η (p * K) * C_grad / (Real.sqrt (1 - β₂) * C_grad) :=
                  div_le_div_of_nonneg_left (mul_nonneg (hη_pos _).le hC_pos.le) hsqrt_pos hden
              _ = η (p * K) * (1 / Real.sqrt (1 - β₂)) := by field_simp [hC_pos.ne']
          linarith
        · have hnonneg : 0 ≤ -(η (p * K) * m_it (p * K + 1) / Real.sqrt (v (p * K + 1) + ε)) := by
            rw [← neg_div, ← mul_neg]
            exact div_nonneg (mul_nonneg (hη_pos _).le (by linarith)) (Real.sqrt_nonneg _)
          have hneg : -η (p * K) * (1 / Real.sqrt (1 - β₂)) ≤ 0 := by
            have := mul_nonneg (hη_pos (p * K)).le
              (div_nonneg one_pos.le (Real.sqrt_nonneg (1 - β₂)))
            linarith
          linarith
      have h1sum : 1 / Real.sqrt (1 - β₂) * (∑ u ∈ range 1, r ^ u) = 1 / Real.sqrt (1 - β₂) := by
        simp
      have h_ge_half : 1 / 2 ≤ 1 - η (p * K) * (1 / Real.sqrt (1 - β₂)) := by
        have h1 : 1 / Real.sqrt (1 - β₂) ≤ B := by
          dsimp [B]
          exact div_le_div_of_nonneg_left one_pos.le
            (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith))
            (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith))
        have h2 : η (p * K) * (1 / Real.sqrt (1 - β₂)) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left h1 (hη_pos _).le).trans
            ((mul_le_mul_of_nonneg_right (hη_le_α _) hB_pos.le).trans_eq hαB)
        linarith
      have h_nn : 0 ≤ η (p * K) * (1 / Real.sqrt (1 - β₂)) := by positivity
      rw [hx1_eq]
      simp only [zero_add, sum_range_one, pow_zero, mul_one]
      refine ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
        max_le (by norm_num) (min_le_left _ _)⟩
    | succ j ihj =>
      have hj' : j < K := by omega
      have hih := ihj hj'
      have hstep_eq : x (p * K + j + 1 + 1) =
          max (-1) (min 1 (x (p * K + j + 1) -
            η (p * K + (j + 1)) * m_it (p * K + j + 1 + 1) /
              Real.sqrt (v (p * K + j + 1 + 1) + ε))) := by
        rw [hx_step]
        dsimp [η]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        ring_nf
      have hstep_bd : -η (p * K) * (1 / Real.sqrt (1 - β₂)) * r ^ (j + 1) ≤
          -(η (p * K + (j + 1)) * m_it (p * K + (j + 1) + 1) /
            Real.sqrt (v (p * K + (j + 1) + 1) + ε)) := by
        by_cases hmpos : 0 ≤ m_it (p * K + (j + 1) + 1)
        · have hv_lb := (hv_tail (j + 1) hj).2.2
          have hm_ub := (hm_tail (j + 1) hj).2
          have hden : Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (j + 1) * C_grad ≤
              Real.sqrt (v (p * K + (j + 1) + 1) + ε) := by
            have h1 : (Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (j + 1) * C_grad) ^ 2 ≤
                v (p * K + (j + 1) + 1) + ε := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), pow_right_comm,
                Real.sq_sqrt hβ2_pos.le]
              linarith
            exact Real.le_sqrt_of_sq_le h1
          have hden_pos : 0 < Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (j + 1) * C_grad :=
            mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith))
              (pow_pos (Real.sqrt_pos.mpr hβ2_pos) _)) hC_pos
          have hη_le : η (p * K + (j + 1)) ≤ η (p * K) := hη_mono _ _ (by omega)
          have h1 : η (p * K + (j + 1)) * m_it (p * K + (j + 1) + 1) /
                Real.sqrt (v (p * K + (j + 1) + 1) + ε) ≤
              η (p * K) * (1 / Real.sqrt (1 - β₂)) * r ^ (j + 1) := by
            calc η (p * K + (j + 1)) * m_it (p * K + (j + 1) + 1) /
                  Real.sqrt (v (p * K + (j + 1) + 1) + ε)
                ≤ (η (p * K) * (β₁ ^ (j + 1) * C_grad)) /
                    (Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (j + 1) * C_grad) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul hη_le hm_ub hmpos (hη_pos _).le) hden_pos hden
              _ = η (p * K) * (1 / Real.sqrt (1 - β₂)) * r ^ (j + 1) := by
                  dsimp [r]; rw [div_pow]; field_simp [hC_pos.ne',
                    (Real.sqrt_pos.mpr hβ2_pos).ne',
                    (Real.sqrt_pos.mpr (by linarith : 0 < 1 - β₂)).ne']
          linarith
        · have hnonneg : 0 ≤ -(η (p * K + (j + 1)) * m_it (p * K + (j + 1) + 1) /
              Real.sqrt (v (p * K + (j + 1) + 1) + ε)) := by
            rw [← neg_div, ← mul_neg]
            exact div_nonneg (mul_nonneg (hη_pos _).le (by linarith)) (Real.sqrt_nonneg _)
          have hneg : -η (p * K) * (1 / Real.sqrt (1 - β₂)) * r ^ (j + 1) ≤ 0 := by
            have := mul_nonneg (mul_nonneg (hη_pos (p * K)).le
              (div_nonneg one_pos.le (Real.sqrt_nonneg (1 - β₂)))) (pow_nonneg hr_nn (j + 1))
            linarith
          linarith
      have h_ge_half : 1 / 2 ≤ 1 - η (p * K) * (1 / Real.sqrt (1 - β₂)) *
          (∑ u ∈ range (j + 2), r ^ u) := by
        have hS : (1 / Real.sqrt (1 - β₂)) * (∑ u ∈ range (j + 2), r ^ u) ≤ B := by
          have h1 := mul_le_mul_of_nonneg_left (hS_le (j + 2))
            (div_nonneg one_pos.le (Real.sqrt_nonneg (1 - β₂)))
          exact h1.trans_eq (by dsimp [B]; rw [one_div, one_div, one_div, ← mul_inv, mul_comm])
        have h2 : η (p * K) * ((1 / Real.sqrt (1 - β₂)) * (∑ u ∈ range (j + 2), r ^ u)) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hS (hη_pos _).le).trans
            ((mul_le_mul_of_nonneg_right (hη_le_α _) hB_pos.le).trans_eq hαB)
        linarith
      have hsum_succ : ∑ u ∈ range (j + 2), r ^ u = ∑ u ∈ range (j + 1), r ^ u + r ^ (j + 1) :=
        sum_range_succ _ _
      have hmul : η (p * K) * (1 / Real.sqrt (1 - β₂)) * ∑ u ∈ range (j + 2), r ^ u =
          η (p * K) * (1 / Real.sqrt (1 - β₂)) * ∑ u ∈ range (j + 1), r ^ u +
            η (p * K) * (1 / Real.sqrt (1 - β₂)) * r ^ (j + 1) := by
        rw [hsum_succ]; ring
      rw [show p * K + (j + 1) + 1 = p * K + j + 1 + 1 by ring] at hstep_bd
      rw [show p * K + (j + 1) + 1 = p * K + j + 1 + 1 by ring, hstep_eq]
      have hlow_step :
          1 - η (p * K) * (1 / Real.sqrt (1 - β₂)) * ∑ u ∈ range (j + 2), r ^ u ≤
            x (p * K + j + 1) -
              η (p * K + (j + 1)) * m_it (p * K + j + 1 + 1) /
                Real.sqrt (v (p * K + j + 1 + 1) + ε) := by
        calc 1 - η (p * K) * (1 / Real.sqrt (1 - β₂)) * ∑ u ∈ range (j + 2), r ^ u
            = (1 - η (p * K) * (1 / Real.sqrt (1 - β₂)) * ∑ u ∈ range (j + 1), r ^ u) +
                (-η (p * K) * (1 / Real.sqrt (1 - β₂)) * r ^ (j + 1)) := by
              rw [hmul]; ring
          _ ≤ x (p * K + j + 1) +
                -(η (p * K + (j + 1)) * m_it (p * K + j + 1 + 1) /
                  Real.sqrt (v (p * K + j + 1 + 1) + ε)) := add_le_add hih.1 hstep_bd
          _ = _ := by ring
      have hnonneg_sum : 0 ≤ η (p * K) * (1 / Real.sqrt (1 - β₂)) * ∑ u ∈ range (j + 2), r ^ u :=
        mul_nonneg (mul_nonneg (hη_pos _).le (by positivity))
          (sum_nonneg fun _ _ ↦ pow_nonneg hr_nn _)
      exact ⟨le_max_of_le_right (le_min (sub_le_self _ hnonneg_sum) hlow_step),
        max_le (by norm_num) (min_le_left _ _)⟩
  have hk0_lt : k₀ < K - 1 := by
    have : K = k₀ * N + k₀ + N + 1 := by rw [hK_eq]; ring
    omega
  have hx_k0_bd : 1 - η (p * K) * B ≤ x (p * K + 1 + k₀) ∧ x (p * K + 1 + k₀) ≤ 1 := by
    have h1 := hx_drop_bd k₀ (by omega)
    have hS : (1 / Real.sqrt (1 - β₂)) * (∑ u ∈ range (k₀ + 1), r ^ u) ≤ B := by
      have h2 := mul_le_mul_of_nonneg_left (hS_le (k₀ + 1))
        (div_nonneg one_pos.le (Real.sqrt_nonneg (1 - β₂)))
      exact h2.trans_eq (by dsimp [B]; rw [one_div, one_div, one_div, ← mul_inv, mul_comm])
    have h3 : η (p * K) * (1 / Real.sqrt (1 - β₂)) * (∑ u ∈ range (k₀ + 1), r ^ u) ≤
        η (p * K) * B := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hS (hη_pos _).le
    rw [show p * K + 1 + k₀ = p * K + k₀ + 1 by ring]
    exact ⟨by linarith [h1.1, h3], h1.2⟩
  let n_rem : ℕ := K - 1 - k₀
  let u : ℕ → ℝ := fun j ↦ x (p * K + 1 + k₀ + j)
  let d : ℕ → ℝ := fun j ↦
    if j < n_rem then -η (p * K + 1 + k₀ + j) * m_it (p * K + 1 + k₀ + j + 1) /
      Real.sqrt (v (p * K + 1 + k₀ + j + 1) + ε) else 0
  have hd_ge : ∀ j < n_rem, η ((p + 1) * K) / (2 * A) ≤ d j := fun j hj ↦ by
    have hjK : k₀ + 1 + j < K := by dsimp [n_rem] at hj; omega
    dsimp [d]; simp only [hj, ↓reduceIte]
    have hm_le_half : m_it (p * K + (k₀ + 1 + j) + 1) ≤ -1 / 2 := by
      have h1 := (hm_tail (k₀ + 1 + j) hjK).1
      have hpow : β₁ ^ (k₀ + 1 + j) ≤ β₁ ^ (k₀ + 1) :=
        pow_le_pow_of_le_one hβ1_nn hβ1_lt.le (by omega)
      have h2 : β₁ ^ (k₀ + 1 + j) * (C_grad + 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hpow (by linarith)).trans hk₀_m
      linarith
    have hv_le2 : v (p * K + (k₀ + 1 + j) + 1) ≤ 2 := by
      have h1 := (hv_tail (k₀ + 1 + j) hjK).1
      have hpow : β₂ ^ (k₀ + 1 + j) ≤ β₂ ^ k₀ :=
        pow_le_pow_of_le_one hβ2_pos.le hβ2_lt.le (by omega)
      have h2 : β₂ ^ (k₀ + 1 + j) * C_grad ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans hk₀_v
      linarith
    have hidx : p * K + 1 + k₀ + j + 1 = p * K + (k₀ + 1 + j) + 1 := by ring
    rw [hidx]
    have hden_le : Real.sqrt (v (p * K + (k₀ + 1 + j) + 1) + ε) ≤ A :=
      Real.sqrt_le_sqrt (by linarith)
    have hden_pos : 0 < Real.sqrt (v (p * K + (k₀ + 1 + j) + 1) + ε) :=
      Real.sqrt_pos.mpr (by linarith [hv_nn (p * K + (k₀ + 1 + j) + 1)])
    have hη_ge : η ((p + 1) * K) ≤ η (p * K + 1 + k₀ + j) := by
      refine hη_mono _ _ ?_
      have : p * K + K = (p + 1) * K := by ring
      dsimp [n_rem] at hj; omega
    have hnum_ge : η ((p + 1) * K) / 2 ≤
        -η (p * K + 1 + k₀ + j) * m_it (p * K + (k₀ + 1 + j) + 1) := by
      have h1 : η (p * K + 1 + k₀ + j) / 2 ≤
          η (p * K + 1 + k₀ + j) * (-m_it (p * K + (k₀ + 1 + j) + 1)) := by
        linarith [mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ -m_it (p * K + (k₀ + 1 + j) + 1))
          (hη_pos (p * K + 1 + k₀ + j)).le]
      linarith
    calc η ((p + 1) * K) / (2 * A) = (η ((p + 1) * K) / 2) / A := by ring
      _ ≤ (-η (p * K + 1 + k₀ + j) * m_it (p * K + (k₀ + 1 + j) + 1)) / A :=
          div_le_div_of_nonneg_right hnum_ge hA_pos.le
      _ ≤ (-η (p * K + 1 + k₀ + j) * m_it (p * K + (k₀ + 1 + j) + 1)) /
            Real.sqrt (v (p * K + (k₀ + 1 + j) + 1) + ε) :=
          div_le_div_of_nonneg_left
            ((div_nonneg (hη_pos ((p + 1) * K)).le two_pos.le).trans hnum_ge)
            hden_pos hden_le
  have hd_nn : ∀ j < n_rem, 0 ≤ d j := fun j hj ↦
    le_trans (by positivity) (hd_ge j hj)
  have hu_step : ∀ j < n_rem, u (j + 1) = max (-1) (min 1 (u j + d j)) := fun j hj ↦ by
    dsimp [u, d]; simp only [hj, ↓reduceIte]
    rw [show p * K + 1 + k₀ + (j + 1) = (p * K + 1 + k₀ + j) + 1 by ring, hx_step]
    congr 2; ring
  have hsum_budget : η (p * K) * B ≤ ∑ j ∈ range n_rem, d j := by
    have hsum_ico : (n_rem : ℝ) * (η ((p + 1) * K) / (2 * A)) ≤ ∑ j ∈ range n_rem, d j := by
      calc (n_rem : ℝ) * (η ((p + 1) * K) / (2 * A))
          = ∑ _j ∈ range n_rem, (η ((p + 1) * K) / (2 * A)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ range n_rem, d j := sum_le_sum fun j hj ↦ hd_ge j (Finset.mem_range.mp hj)
    have hcompare : η (p * K) * B ≤ (n_rem : ℝ) * (η ((p + 1) * K) / (2 * A)) := by
      by_cases hp0 : p = 0
      · subst hp0
        simp only [zero_mul, zero_add, one_mul]
        have hlen : ((k₀ : ℝ) + 1) * (N : ℝ) ≤ (n_rem : ℝ) := by
          have hnat : (k₀ + 1) * N ≤ n_rem := by
            dsimp [n_rem]; rw [hK_eq]
            have : (k₀ + 1) * (N + 1) = (k₀ + 1) * N + k₀ + 1 := by ring
            omega
          exact_mod_cast hnat
        have hη0_eq : η 0 = α := by simp [η]
        have hsqrtK : Real.sqrt ((K : ℝ) + 1) ≤
            Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_le_sqrt
          have hK_nat : K + 1 ≤ (k₀ + 1) * (N + 2) := by
            rw [hK_eq]
            have : (k₀ + 1) * (N + 2) = (k₀ + 1) * (N + 1) + k₀ + 1 := by ring
            omega
          exact_mod_cast hK_nat
        have hN_ratio : B ≤ (N : ℝ) / (2 * A * Real.sqrt ((N : ℝ) + 2)) := by
          rw [le_div_iff₀ (mul_pos (mul_pos two_pos hA_pos) (Real.sqrt_pos.mpr (by positivity)))]
          have hB2_bd : 16 * ((2 + ε) * B ^ 2) < (N : ℝ) := by
            dsimp [B, r]; linarith only [hN_gt]
          have h4B : 4 * ((2 + ε) * B ^ 2) ≤ (N : ℝ) / 4 := by linarith only [hB2_bd]
          have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
          have hsq : (B * (2 * A * Real.sqrt ((N : ℝ) + 2))) ^ 2 ≤ (N : ℝ) ^ 2 := by
            have hA2 : A ^ 2 = 2 + ε := Real.sq_sqrt (by linarith only [hε])
            calc (B * (2 * A * Real.sqrt ((N : ℝ) + 2))) ^ 2
                = 4 * (A ^ 2 * B ^ 2) * (Real.sqrt ((N : ℝ) + 2)) ^ 2 := by ring
              _ = 4 * ((2 + ε) * B ^ 2) * ((N : ℝ) + 2) := by
                  rw [hA2, Real.sq_sqrt (by positivity)]
              _ ≤ ((N : ℝ) / 4) * ((N : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_right h4B (by positivity)
              _ ≤ ((N : ℝ) / 4) * (2 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left (by linarith only [h4N]) (by positivity)
              _ = (1 / 2) * (N : ℝ) ^ 2 := by ring
              _ ≤ (N : ℝ) ^ 2 := by
                  have := sq_nonneg (N : ℝ); linarith only [this]
          exact le_of_sq_le_sq hsq (by positivity)
        have hk0_ge1 : (1 : ℝ) ≤ Real.sqrt ((k₀ : ℝ) + 1) := by
          have h1k : (1 : ℝ) ≤ (k₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((k₀ : ℝ) + 1) := Real.sqrt_le_sqrt h1k
        calc η 0 * B = α * B := by rw [hη0_eq]
          _ ≤ α * ((N : ℝ) / (2 * A * Real.sqrt ((N : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left hN_ratio hα_pos.le
          _ ≤ α * (Real.sqrt ((k₀ : ℝ) + 1) * ((N : ℝ) / (2 * A * Real.sqrt ((N : ℝ) + 2)))) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk0_ge1) hα_pos.le
          _ = (((k₀ : ℝ) + 1) * (N : ℝ)) *
                (α / (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2)) / (2 * A)) := by
              have hsk : Real.sqrt ((k₀ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              have hsqk : Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((k₀ : ℝ) + 1) = (k₀ : ℝ) + 1 :=
                Real.mul_self_sqrt (by positivity)
              calc α * (Real.sqrt ((k₀ : ℝ) + 1) *
                    ((N : ℝ) / (2 * A * Real.sqrt ((N : ℝ) + 2))))
                  = (α * ((N : ℝ) / (2 * A * Real.sqrt ((N : ℝ) + 2)))) *
                      (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((k₀ : ℝ) + 1) /
                        Real.sqrt ((k₀ : ℝ) + 1)) := by
                    rw [mul_div_cancel_right₀ _ hsk]; ring
                _ = ((Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((k₀ : ℝ) + 1)) * (N : ℝ)) *
                      (α / (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2)) / (2 * A)) := by
                    ring
                _ = (((k₀ : ℝ) + 1) * (N : ℝ)) *
                      (α / (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2)) / (2 * A)) := by
                    rw [hsqk]
          _ ≤ (n_rem : ℝ) * (η K / (2 * A)) := by
              refine mul_le_mul hlen ?_ (by positivity) (by positivity)
              dsimp [η]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact div_le_div_of_nonneg_left hα_pos.le (Real.sqrt_pos.mpr (by positivity)) hsqrtK
      · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
        have hlen : (N : ℝ) ≤ (n_rem : ℝ) := by
          have hnat : N ≤ n_rem := by
            dsimp [n_rem]; rw [hK_eq]
            have : (k₀ + 1) * (N + 1) = k₀ * N + k₀ + N + 1 := by ring
            omega
          exact_mod_cast hnat
        have hratio_m : Real.sqrt (((p + 1) * K : ℕ) + 1) ≤
            2 * Real.sqrt ((p * K : ℕ) + 1) := by
          have h2 : (2 : ℝ) * Real.sqrt ((p * K : ℕ) + 1) =
              Real.sqrt (4 * ((p * K : ℕ) + 1)) := by
            have h4 : (2 : ℝ) = Real.sqrt 4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4, ← Real.sqrt_mul (by norm_num)]
          rw [h2]
          apply Real.sqrt_le_sqrt
          have hle : (p + 1) * K + 1 ≤ 4 * (p * K + 1) := by nlinarith only [hp1, hK3]
          exact_mod_cast hle
        calc η (p * K) * B
            = (4 * A * B) * (η (p * K) / (4 * A)) := by field_simp [hA_pos.ne']
          _ ≤ (N : ℝ) * (η (p * K) / (4 * A)) :=
              mul_le_mul_of_nonneg_right hN_ge_4AB (by positivity)
          _ ≤ (n_rem : ℝ) * (η ((p + 1) * K) / (2 * A)) := by
              refine mul_le_mul hlen ?_ (by positivity) (by positivity)
              dsimp [η]
              rw [div_div, div_div]
              refine div_le_div_of_nonneg_left hα_pos.le (by positivity) ?_
              calc Real.sqrt (((p + 1) * K : ℕ) + 1) * (2 * A)
                  ≤ (2 * Real.sqrt ((p * K : ℕ) + 1)) * (2 * A) :=
                    mul_le_mul_of_nonneg_right hratio_m (by positivity)
                _ = Real.sqrt ((p * K : ℕ) + 1) * (4 * A) := by ring
    exact hcompare.trans hsum_ico
  have hdrop_le : η (p * K) * B ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (hη_le_α _) hB_pos.le).trans_eq hαB
  have hacc := adam_clamp_accum (η (p * K) * B) u d n_rem (by linarith) hx_k0_bd.1 hx_k0_bd.2
    hd_nn hu_step hsum_budget
  have hmulK : (p + 1) * K = p * K + K := by ring
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · cases j with
    | zero => simp only [add_zero, hxp]; norm_num
    | succ j' =>
      by_cases hj0 : j' ≤ k₀
      · have h1 := hx_drop_bd j' (by omega)
        have hS : (1 / Real.sqrt (1 - β₂)) * (∑ u ∈ range (j' + 1), r ^ u) ≤ B := by
          have h2 := mul_le_mul_of_nonneg_left (hS_le (j' + 1))
            (div_nonneg one_pos.le (Real.sqrt_nonneg (1 - β₂)))
          exact h2.trans_eq (by dsimp [B]; rw [one_div, one_div, one_div, ← mul_inv, mul_comm])
        have h3 : η (p * K) * (1 / Real.sqrt (1 - β₂)) * (∑ u ∈ range (j' + 1), r ^ u) ≤
            η (p * K) * B := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS (hη_pos _).le
        rw [show p * K + (j' + 1) = p * K + j' + 1 by ring]
        exact ⟨by linarith [h1.1, h3, hdrop_le], h1.2⟩
      · have hj' : k₀ ≤ j' := by omega
        have h1 := hacc.1 (j' - k₀) (by dsimp [n_rem]; omega)
        have hidx : p * K + (j' + 1) = p * K + 1 + k₀ + (j' - k₀) := by omega
        rw [hidx]
        exact ⟨by linarith [h1.1, hdrop_le], h1.2⟩
  · have hidx : (p + 1) * K = p * K + 1 + k₀ + n_rem := by rw [hmulK]; dsimp [n_rem]; omega
    rw [hidx]; exact hacc.2
  · have hidx : (p + 1) * K = p * K + (K - 1) + 1 := by rw [hmulK]; omega
    rw [hidx]; exact (hv_tail (K - 1) (by omega)).2.1

/-- **Adam online convex nonconvergence counterexample (`8.15`).**
For any `0 ≤ β₁ < 1`, `0 < β₂ < 1` satisfying `β₁² < β₂`, and `ε > 0`, there exist an integer
period `K ≥ 3`, spike gradient `C_grad > K`, diminishing step size `η t = α / √(t + 1)`
(`α > 0`), and periodic convex linear losses `f t x = g t * x` on `[-1, 1]` whose time-average
has positive slope `(C_grad - (K - 1)) / K > 0` (uniquely minimized at `x* = -1`), such that:
1. Every Adam iterate satisfies `1 / 2 ≤ x t`, and
2. Cumulative regret grows linearly:
   `∑ t ∈ range (m * K), (g t * x t - g t * (-1)) ≥ (m : ℝ) * (3 / 2)` (`[reddi2018]`).

This differs from [reddi2018] Theorem 1 by including an explicit stabilizer `ε > 0` and
maintaining the exact periodic reset invariant `x (m * K) = 1`. -/
@[main_result,
  cite reddi2018 "Theorem 1, nonconvergence of Adam in online convex optimization"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent)
    (mode := nonConvergence)
    (rate := "Linear Ω(T) regret and x_t ≥ 1/2 away from x* = -1")]
theorem adam_online_convex_nonconvergence_counterexample {β₁ β₂ ε : ℝ}
    (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1) (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1)
    (hβ_ratio : β₁ ^ 2 < β₂) (hε : 0 < ε) :
    ∃ (K : ℕ) (C_grad α : ℝ) (g : ℕ → ℝ),
      3 ≤ K ∧ (K : ℝ) < C_grad ∧ 0 < α ∧
      let η : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
      let x : ℕ → ℝ := fun t ↦ (adam1DProjIter β₁ β₂ ε 0 1 η g 1 t).1
      (∀ t, 1 / 2 ≤ x t) ∧
      (∀ m : ℕ, ∑ t ∈ range (m * K), (g t * x t - g t * (-1 : ℝ)) ≥ (m : ℝ) * (3 / 2)) := by
  let r : ℝ := β₁ / Real.sqrt β₂
  let A : ℝ := Real.sqrt (2 + ε)
  let B : ℝ := 1 / (Real.sqrt (1 - β₂) * (1 - r))
  have hr_nn : 0 ≤ r := div_nonneg hβ1_nn (Real.sqrt_nonneg _)
  have hr_lt : r < 1 := by
    have hsq : r ^ 2 < 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt hβ2_pos.le, one_pow]
      exact (div_lt_one hβ2_pos).mpr hβ_ratio
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hB_pos : 0 < B := div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith))
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ 2 + ε := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 + ε) := Real.sqrt_le_sqrt this
  have hB1 : 1 ≤ B := by
    have h1 : Real.sqrt (1 - β₂) ≤ 1 := by
      calc Real.sqrt (1 - β₂) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    have h2 : Real.sqrt (1 - β₂) * (1 - r) ≤ 1 := by
      calc Real.sqrt (1 - β₂) * (1 - r) ≤ 1 * 1 :=
            mul_le_mul h1 (by linarith) (by linarith) zero_le_one
        _ = 1 := one_mul 1
    exact (one_le_div (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith))).mpr h2
  let N : ℕ := max 4 (Nat.ceil (16 * A ^ 2 * B ^ 2) + 1)
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN_gt : 16 * A ^ 2 * B ^ 2 < (N : ℝ) := by
    have h1 : 16 * A ^ 2 * B ^ 2 ≤ Nat.ceil (16 * A ^ 2 * B ^ 2) := Nat.le_ceil _
    have h2 : (Nat.ceil (16 * A ^ 2 * B ^ 2) : ℝ) + 1 ≤ N := by exact_mod_cast le_max_right 4 _
    linarith
  have hN_ge_4AB : 4 * A * B ≤ (N : ℝ) := by
    have hAB1 : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA1 hB1
    have h1 : 4 * A * B ≤ 16 * A ^ 2 * B ^ 2 := by nlinarith
    linarith
  have htend_v := adam_poly2_tendsto_zero hβ2_pos hβ2_lt N
  have htend_m := adam_poly1_tendsto_zero hβ1_nn hβ1_lt N
  obtain ⟨k_v, hk_v⟩ := eventually_atTop.mp (htend_v.eventually_le_const zero_lt_one)
  obtain ⟨k_m, hk_m⟩ := eventually_atTop.mp
    (htend_m.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  let k₀ : ℕ := max k_v k_m
  let K : ℕ := (k₀ + 1) * (N + 1)
  have hK3 : 3 ≤ K := by dsimp [K]; nlinarith [Nat.zero_le k₀, hN4]
  let C_grad : ℝ := (K : ℝ) + 1
  have hCK : (K : ℝ) < C_grad := by dsimp [C_grad]; linarith
  have hC_ge4 : 4 ≤ C_grad := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    dsimp [C_grad]; linarith
  have hk₀_v : β₂ ^ k₀ * C_grad ^ 2 ≤ 1 := by
    have h := hk_v k₀ (le_max_left _ _)
    have hCeq : C_grad = ((k₀ : ℝ) + 1) * ((N : ℝ) + 1) + 1 := by
      dsimp [C_grad, K]; push_cast; ring
    rwa [← hCeq] at h
  have hk₀_m : β₁ ^ (k₀ + 1) * (C_grad + 1) ≤ 1 / 2 := by
    have h := hk_m k₀ (le_max_right _ _)
    have hCeq : C_grad + 1 = ((k₀ : ℝ) + 1) * ((N : ℝ) + 1) + 2 := by
      dsimp [C_grad, K]; push_cast; ring
    rwa [← hCeq] at h
  let α : ℝ := 1 / (2 * B)
  have hα_pos : 0 < α := div_pos one_pos (by positivity)
  let g : ℕ → ℝ := fun t ↦ if t % K = 0 then C_grad else -1
  refine ⟨K, C_grad, α, g, hK3, hCK, hα_pos, ?_⟩
  dsimp only
  let η : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
  let x : ℕ → ℝ := fun t ↦ (adam1DProjIter β₁ β₂ ε 0 1 η g 1 t).1
  let m_it : ℕ → ℝ := fun t ↦ (adam1DProjIter β₁ β₂ ε 0 1 η g 1 t).2.1
  let v : ℕ → ℝ := fun t ↦ (adam1DProjIter β₁ β₂ ε 0 1 η g 1 t).2.2
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ by
    induction t with
    | zero => norm_num [v, adam1DProjIter]
    | succ k ih =>
      change 0 ≤ β₂ * v k + (1 - β₂) * g k ^ 2
      exact add_nonneg (mul_nonneg hβ2_pos.le ih) (mul_nonneg (by linarith) (sq_nonneg _))
  have hm_bd : ∀ t, |m_it t| ≤ C_grad := fun t ↦ by
    induction t with
    | zero => change |(0 : ℝ)| ≤ C_grad; rw [abs_zero]; linarith [hC_ge4]
    | succ k ih =>
      have hg_bd : |g k| ≤ C_grad := by
        dsimp [g]; split_ifs
        · exact abs_of_nonneg (by linarith [hC_ge4]) |>.le
        · rw [abs_neg, abs_one]; linarith [hC_ge4]
      change |β₁ * m_it k + (1 - β₁) * g k| ≤ C_grad
      calc |β₁ * m_it k + (1 - β₁) * g k|
          ≤ |β₁ * m_it k| + |(1 - β₁) * g k| := abs_add_le _ _
        _ = β₁ * |m_it k| + (1 - β₁) * |g k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hβ1_nn, abs_of_nonneg (show 0 ≤ 1 - β₁ by linarith)]
        _ ≤ β₁ * C_grad + (1 - β₁) * C_grad :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβ1_nn)
              (mul_le_mul_of_nonneg_left hg_bd (by linarith))
        _ = C_grad := by ring
  have hx_step : ∀ t, x (t + 1) = max (-1) (min 1
      (x t - (α / Real.sqrt ((t : ℝ) + 1)) * m_it (t + 1) / Real.sqrt (v (t + 1) + ε))) :=
    fun _ ↦ rfl
  have hm_step : ∀ t, m_it (t + 1) = β₁ * m_it t + (1 - β₁) * g t := fun _ ↦ rfl
  have hv_step : ∀ t, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2 := fun _ ↦ rfl
  have hg0_fn : ∀ p, g (p * K) = C_grad := fun p ↦ by simp [g]
  have hg_neg_fn : ∀ p j, j + 1 < K → g (p * K + (j + 1)) = -1 := fun p j hj ↦ by
    have hmod : (p * K + (j + 1)) % K = j + 1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp [g, hmod]
  have hN_gt' : 16 * (2 + ε) * B ^ 2 < (N : ℝ) := by
    calc 16 * (2 + ε) * B ^ 2 = 16 * A ^ 2 * B ^ 2 := by
          dsimp [A]; rw [Real.sq_sqrt (by linarith)]
      _ < (N : ℝ) := hN_gt
  have h_period_step : ∀ p : ℕ, x (p * K) = 1 → v (p * K) ≤ C_grad ^ 2 →
      (∀ j, j < K → 1 / 2 ≤ x (p * K + j) ∧ x (p * K + j) ≤ 1) ∧
      x ((p + 1) * K) = 1 ∧ v ((p + 1) * K) ≤ C_grad ^ 2 :=
    adam1D_period_step hβ1_nn hβ1_lt hβ2_pos hβ2_lt hβ_ratio hε hN4 rfl hC_ge4 hk₀_v hk₀_m
      hα_pos rfl hN_gt' hN_ge_4AB hv_nn hm_bd hx_step hm_step hv_step hg0_fn hg_neg_fn
  have hperiod : ∀ p : ℕ, x (p * K) = 1 ∧ v (p * K) ≤ C_grad ^ 2 := fun p ↦ by
    induction p with
    | zero =>
      refine ⟨by simp only [zero_mul]; rfl, ?_⟩
      simp only [zero_mul]
      change (1 : ℝ) ≤ C_grad ^ 2
      nlinarith [hC_ge4]
    | succ p ih => exact (h_period_step p ih.1 ih.2).2
  refine ⟨fun t ↦ ?_, fun m ↦ ?_⟩
  · have ht : t = (t / K) * K + t % K := by rw [mul_comm, Nat.div_add_mod]
    rw [ht]
    exact ((h_period_step (t / K) (hperiod (t / K)).1 (hperiod (t / K)).2).1
      (t % K) (Nat.mod_lt t (by omega))).1
  · induction m with
    | zero => simp
    | succ p ih =>
      rw [show (p + 1) * K = p * K + K by ring, sum_range_add]
      have hper := h_period_step p (hperiod p).1 (hperiod p).2
      have hblock : (4 : ℝ) ≤
          ∑ j ∈ range K, (g (p * K + j) * x (p * K + j) - g (p * K + j) * (-1 : ℝ)) := by
        nth_rw 1 [show K = (K - 1) + 1 by omega]
        rw [sum_range_succ']
        have hg0 : g (p * K + 0) = C_grad := by simp [g]
        have hx0 : x (p * K + 0) = 1 := by simp [(hperiod p).1]
        have hhead : g (p * K + 0) * x (p * K + 0) - g (p * K + 0) * (-1 : ℝ) = 2 * C_grad := by
          rw [hg0, hx0]; ring
        have htail : -2 * ((K - 1 : ℕ) : ℝ) ≤ ∑ j ∈ range (K - 1),
            (g (p * K + (j + 1)) * x (p * K + (j + 1)) - g (p * K + (j + 1)) * (-1 : ℝ)) := by
          calc -2 * ((K - 1 : ℕ) : ℝ)
              = ∑ _j ∈ range (K - 1), (-2 : ℝ) := by
                rw [sum_const, card_range, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ range (K - 1),
                  (g (p * K + (j + 1)) * x (p * K + (j + 1)) -
                    g (p * K + (j + 1)) * (-1 : ℝ)) := by
                refine sum_le_sum fun j hj ↦ ?_
                have hjK : j + 1 < K := by rw [Finset.mem_range] at hj; omega
                have hgj : g (p * K + (j + 1)) = -1 := hg_neg_fn p j hjK
                have hxj := (hper.1 (j + 1) hjK).2
                rw [hgj]; linarith
        have hK_eq : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          simpa only [Nat.cast_one] using Nat.cast_sub (by omega : 1 ≤ K)
        rw [hhead]
        dsimp [C_grad]
        linarith
      push_cast
      linarith

end AdamCounterexample

section AdamStochasticCounterexample

/-- Unprojected 1D Adam recursion used in the stochastic drift counterexample (`8.15`):
`m (t + 1) = β₁ * m t + (1 - β₁) * g t`,
`v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2`,
`x (t + 1) = x t - η * m (t + 1) / √(v (t + 1) + ε)`. -/
def adam1DUnprojIter (β₁ β₂ ε m₀ v₀ η : ℝ) (g : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ × ℝ × ℝ :=
  Nat.rec (x₀, m₀, v₀) fun t prev ↦
    let mnext := β₁ * prev.2.1 + (1 - β₁) * g t
    let vnext := β₂ * prev.2.2 + (1 - β₂) * g t ^ 2
    let xnext := prev.1 - η * mnext / Real.sqrt (vnext + ε)
    (xnext, mnext, vnext)

private lemma adam1D_unproj_worst_step {β₁ β₂ ε M_val : ℝ} (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1)
    (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1) (hβ_ratio : β₁ ^ 2 < β₂) (hε : 0 < ε)
    (hM1 : 1 ≤ M_val)
    {m_it v g : ℕ → ℝ}
    (hm0 : m_it 0 = 0) (hv0 : v 0 = 1)
    (hm_step : ∀ t, m_it (t + 1) = β₁ * m_it t + (1 - β₁) * g t)
    (hv_step : ∀ t, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hg_dich : ∀ t, g t = M_val ∨ g t = -1) :
    ∀ t, -1 / Real.sqrt (1 - β₂) ≤ -m_it (t + 1) / Real.sqrt (v (t + 1) + ε) := by
  let r : ℝ := β₁ / Real.sqrt β₂
  have hr_nn : 0 ≤ r := div_nonneg hβ1_nn (Real.sqrt_nonneg _)
  have hr_le : r ≤ 1 := by
    have hsq : r ^ 2 ≤ 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt hβ2_pos.le, one_pow]
      exact (div_le_one hβ2_pos).mpr hβ_ratio.le
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hsq
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ by
    induction t with
    | zero => linarith [hv0]
    | succ k ih =>
      rw [hv_step]
      exact add_nonneg (mul_nonneg hβ2_pos.le ih) (mul_nonneg (by linarith) (sq_nonneg _))
  have hm_ub : ∀ t, m_it t ≤ M_val := fun t ↦ by
    induction t with
    | zero => linarith
    | succ k ih =>
      have hg_le : g k ≤ M_val := by
        rcases hg_dich k with h | h <;> linarith
      rw [hm_step]
      calc β₁ * m_it k + (1 - β₁) * g k ≤ β₁ * M_val + (1 - β₁) * M_val :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβ1_nn)
              (mul_le_mul_of_nonneg_left hg_le (by linarith))
        _ = M_val := by ring
  have hclaim : ∀ t,
      (m_it (t + 1) ≤ 0) ∨
        (∃ s ≤ t, m_it (t + 1) ≤ β₁ ^ (t - s) * M_val ∧
          β₂ ^ (t - s) * (1 - β₂) * M_val ^ 2 ≤ v (t + 1)) := fun t ↦ by
    induction t with
    | zero =>
      rcases hg_dich 0 with h0 | h0
      · right
        refine ⟨0, le_rfl, ?_, ?_⟩
        · simp only [Nat.sub_self, pow_zero, one_mul, hm_step, hm0, h0, mul_zero, zero_add]
          exact mul_le_of_le_one_left (by linarith) (by linarith)
        · simp only [Nat.sub_self, pow_zero, one_mul, hv_step, hv0, h0]
          linarith [hβ2_pos]
      · left
        rw [hm_step, hm0, h0]; nlinarith
    | succ k ih =>
      rcases hg_dich (k + 1) with hk1 | hk1
      · right
        refine ⟨k + 1, le_rfl, ?_, ?_⟩
        · simp only [Nat.sub_self, pow_zero, one_mul]
          nth_rw 1 [hm_step]; rw [hk1]
          calc β₁ * m_it (k + 1) + (1 - β₁) * M_val
              ≤ β₁ * M_val + (1 - β₁) * M_val :=
                add_le_add (mul_le_mul_of_nonneg_left (hm_ub _) hβ1_nn) le_rfl
            _ = M_val := by ring
        · simp only [Nat.sub_self, pow_zero, one_mul]
          nth_rw 1 [hv_step]; rw [hk1]
          linarith [mul_nonneg hβ2_pos.le (hv_nn (k + 1))]
      · rcases ih with hm_le | ⟨s, hs, hms, hvs⟩
        · left
          rw [hm_step, hk1]
          linarith [mul_nonneg hβ1_nn (by linarith : 0 ≤ -m_it (k + 1)),
            show 0 ≤ 1 - β₁ by linarith]
        · right
          refine ⟨s, Nat.le_succ_of_le hs, ?_, ?_⟩
          · rw [show k + 1 - s = (k - s) + 1 by omega, pow_succ, hm_step, hk1]
            have h1 : 0 ≤ 1 - β₁ := by linarith
            calc β₁ * m_it (k + 1) + (1 - β₁) * (-1)
                ≤ β₁ * (β₁ ^ (k - s) * M_val) := by
                  linarith [mul_le_mul_of_nonneg_left hms hβ1_nn]
              _ = β₁ ^ (k - s) * β₁ * M_val := by ring
          · rw [show k + 1 - s = (k - s) + 1 by omega, pow_succ, hv_step, hk1]
            have h1 : 0 ≤ (1 - β₂) * (-1 : ℝ) ^ 2 := by linarith
            calc β₂ ^ (k - s) * β₂ * (1 - β₂) * M_val ^ 2
                = β₂ * (β₂ ^ (k - s) * (1 - β₂) * M_val ^ 2) := by ring
              _ ≤ β₂ * v (k + 1) + (1 - β₂) * (-1) ^ 2 :=
                  by linarith [mul_le_mul_of_nonneg_left hvs hβ2_pos.le]
  intro t
  rcases hclaim t with hm_le | ⟨s, _, hms, hvs⟩
  · have hpos : 0 ≤ -m_it (t + 1) / Real.sqrt (v (t + 1) + ε) :=
      div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hneg : -1 / Real.sqrt (1 - β₂) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    linarith
  · by_cases hmpos : 0 ≤ m_it (t + 1)
    · let d := t - s
      have hden : Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ d * M_val ≤ Real.sqrt (v (t + 1) + ε) := by
        have h1 : (Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ d * M_val) ^ 2 ≤ v (t + 1) + ε := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), pow_right_comm,
            Real.sq_sqrt hβ2_pos.le]
          linarith
        exact Real.le_sqrt_of_sq_le h1
      have hden_pos : 0 < Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ d * M_val :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith))
          (pow_pos (Real.sqrt_pos.mpr hβ2_pos) _)) (by linarith)
      have hratio_le : r ^ d ≤ 1 := pow_le_one₀ hr_nn hr_le
      have h1 : m_it (t + 1) / Real.sqrt (v (t + 1) + ε) ≤ 1 / Real.sqrt (1 - β₂) := by
        calc m_it (t + 1) / Real.sqrt (v (t + 1) + ε)
            ≤ (β₁ ^ d * M_val) / (Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ d * M_val) :=
              div_le_div₀ (by positivity) hms hden_pos hden
          _ = r ^ d / Real.sqrt (1 - β₂) := by
              dsimp [r]; rw [div_pow]; field_simp [show M_val ≠ 0 by linarith,
                (Real.sqrt_pos.mpr hβ2_pos).ne',
                (Real.sqrt_pos.mpr (by linarith : 0 < 1 - β₂)).ne']
          _ ≤ 1 / Real.sqrt (1 - β₂) :=
              div_le_div_of_nonneg_right hratio_le (Real.sqrt_nonneg _)
      rw [neg_div, neg_div]
      exact neg_le_neg h1
    · have hpos : 0 ≤ -m_it (t + 1) / Real.sqrt (v (t + 1) + ε) :=
        div_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hneg : -1 / Real.sqrt (1 - β₂) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      linarith

/-- **Adam stochastic nonconvergence counterexample (`8.15`).**
For any `0 ≤ β₁ < 1`, `0 < β₂ < 1` satisfying `β₁² < β₂`, and `ε > 0`, there exist an alphabet
size `M ≥ 2`, a spike gradient `C_grad = M > M - 1`, a warmup time `k₀`, and a wrong-way drift
constant `c₀ > 0` such that on the uniform product space `Ω = Fin T → Fin M` (for any horizon
`T > k₀`) with i.i.d. stochastic gradients `g t ω = if ω t = 0 then C_grad else -1`:
1. The population gradient is strictly positive: `∫ ω, g t ω ∂μ = 1 / M > 0` (`∀ t < T`, so
   `E[f_ω(x)]` on `[-1, 1]` is uniquely minimized at `x* = -1`),
2. For all `k₀ ≤ t < T`, Adam's expected normalized update drifts strictly in the wrong direction
   (`c₀ ≤ ∫ ω, (-m (t + 1) ω / √(v (t + 1) ω + ε)) ∂μ`), and
3. For constant step size `η > 0`, `E[x_T] - E[x_{k₀}] ≥ (T - k₀) * η * c₀` (`[reddi2018]`).

This differs from [reddi2018] Theorem 2 by explicitly bounding the finite-alphabet probability on
`Fin T → Fin M` and handling any stabilizer `ε > 0`. -/
@[main_result,
  cite reddi2018 "Theorem 2, stochastic nonconvergence of Adam" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent)
    (mode := nonConvergence)
    (rate := "Positive wrong-way expected drift c₀ > 0 away from x* = -1")]
theorem adam_stochastic_nonconvergence_counterexample {β₁ β₂ ε : ℝ}
    (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1) (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1)
    (hβ_ratio : β₁ ^ 2 < β₂) (hε : 0 < ε) :
    ∃ (m k₀ : ℕ) (C_grad c₀ : ℝ),
      let M := m + 2
      (M : ℝ) - 1 < C_grad ∧ 0 < c₀ ∧
      ∀ (T : ℕ), k₀ < T →
        let Ω := Fin T → Fin M
        let μ : Measure Ω := (PMF.uniformOfFintype Ω).toMeasure
        let g : ℕ → Ω → ℝ := fun t ω ↦
          if h : t < T then (if ω ⟨t, h⟩ = 0 then C_grad else -1) else -1
        (∀ t, t < T → 0 < ∫ ω, g t ω ∂μ) ∧
        (∀ η > 0,
          let x : ℕ → Ω → ℝ := fun t ω ↦
            (adam1DUnprojIter β₁ β₂ ε 0 1 η (fun k ↦ g k ω) 0 t).1
          let m_it : ℕ → Ω → ℝ := fun t ω ↦
            (adam1DUnprojIter β₁ β₂ ε 0 1 η (fun k ↦ g k ω) 0 t).2.1
          let v : ℕ → Ω → ℝ := fun t ω ↦
            (adam1DUnprojIter β₁ β₂ ε 0 1 η (fun k ↦ g k ω) 0 t).2.2
          (∀ t, k₀ ≤ t → t < T →
            c₀ ≤ ∫ ω, (-m_it (t + 1) ω / Real.sqrt (v (t + 1) ω + ε)) ∂μ) ∧
          ((T - k₀ : ℕ) : ℝ) * (η * c₀) ≤ ∫ ω, x T ω ∂μ - ∫ ω, x k₀ ω ∂μ) := by
  let A : ℝ := Real.sqrt (2 + ε)
  let c₀ : ℝ := 1 / (8 * A)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hc₀_pos : 0 < c₀ := div_pos one_pos (by positivity)
  let B₀ : ℝ := 1 / Real.sqrt (1 - β₂)
  have hB₀_pos : 0 < B₀ := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  -- Choose `M := 2 ^ m` (`m` large) and `k := m * K_b` with `β₂ ^ K_b ≤ 1 / 8`, `β₁ ^ K_b ≤ 1 / 4`:
  -- then `β₂ ^ (m * K_b) * (2 ^ m) ^ 2 ≤ (1 / 8) ^ m * 4 ^ m = (1 / 2) ^ m`,
  -- `β₁ ^ (m * K_b + 1) * (2 ^ m + 1) ≤ (1 / 4) ^ m * (2 * 2 ^ m) = 2 * (1 / 2) ^ m`,
  -- while `(m * K_b + 1) / 2 ^ m → 0` as `m → ∞`.
  let q_m : ℝ := max β₁ (Real.sqrt β₂)
  have hqm_nn : 0 ≤ q_m := le_max_of_le_left hβ1_nn
  have hqm_lt : q_m < 1 :=
    max_lt hβ1_lt ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hβ2_lt))
  have hβ2_pow_tend : Tendsto (fun k : ℕ ↦ β₂ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ2_pos.le hβ2_lt
  have hβ1_pow_tend : Tendsto (fun k : ℕ ↦ β₁ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ1_nn hβ1_lt
  obtain ⟨K₁, hK₁_v⟩ := eventually_atTop.mp
    (hβ2_pow_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨K₂, hK₂_m⟩ := eventually_atTop.mp
    (hβ1_pow_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
  let K_b : ℕ := max 1 (max K₁ K₂)
  have hKb_v : β₂ ^ K_b ≤ 1 / 8 := hK₁_v K_b ((le_max_left _ _).trans (le_max_right _ _))
  have hKb_m : β₁ ^ K_b ≤ 1 / 4 := hK₂_m K_b ((le_max_right _ _).trans (le_max_right _ _))
  -- `(m * K_b + 1) / 2 ^ m → 0` as `m → ∞`:
  have htend_m_2 : Tendsto (fun m : ℕ ↦ ((m * K_b + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      have hratio :
          Tendsto (fun m : ℕ ↦ (((m : ℝ) + 2) / ((m : ℝ) + 1)) / 2) atTop (𝓝 (1 / 2)) := by
        have h1 : ∀ᶠ m : ℕ in atTop, (((m : ℝ) + 2) / ((m : ℝ) + 1)) / 2 =
            (1 + 1 / ((m : ℝ) + 1)) / 2 := by
          refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
          have hd : ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hd]; ring
        have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin)).div_const 2
        rw [add_zero] at h0
        exact h0.congr' (EventuallyEq.symm h1)
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
        (hratio.eventually_le_const (by norm_num : (1 / 2 : ℝ) < 3 / 4))
      let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) / (2 : ℝ) ^ m
      have hstep : ∀ m ≥ m₀, f (m + 1) ≤ (3 / 4 : ℝ) * f m := fun m hm ↦ by
        have h1 := hm₀ m hm
        have hmul : ((m : ℝ) + 2) / 2 ≤ (3 / 4) * ((m : ℝ) + 1) := by
          rw [div_le_iff₀ two_pos]
          have hd : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have h2 : ((m : ℝ) + 2) / ((m : ℝ) + 1) ≤ 3 / 2 := by linarith
          have h3 := (div_le_iff₀ hd).mp h2
          linarith
        calc f (m + 1) = (((m : ℝ) + 2) / 2) / (2 : ℝ) ^ m := by
              dsimp [f]; push_cast; rw [pow_succ]; ring
          _ ≤ ((3 / 4) * ((m : ℝ) + 1)) / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_right hmul (by positivity)
          _ = (3 / 4 : ℝ) * f m := by dsimp [f]; ring
      have hgeom : ∀ j, f (m₀ + j) ≤ (3 / 4 : ℝ) ^ j * f m₀ := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← add_assoc]
          calc f (m₀ + j + 1) ≤ (3 / 4) * f (m₀ + j) := hstep _ (by omega)
            _ ≤ (3 / 4) * ((3 / 4) ^ j * f m₀) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (3 / 4) ^ (j + 1) * f m₀ := by rw [pow_succ]; ring
      have htop : Tendsto (fun j : ℕ ↦ (3 / 4 : ℝ) ^ j * f m₀) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (f m₀)
      have ht_shift := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
        (fun j ↦ by dsimp [f]; positivity) hgeom
      dsimp [f] at ht_shift
      simp_rw [Nat.add_comm m₀] at ht_shift
      exact (tendsto_add_atTop_iff_nat m₀).mp ht_shift
    have hmul :
        Tendsto (fun m : ℕ ↦ (K_b + 1 : ℝ) * (((m : ℝ) + 1) / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (K_b + 1 : ℝ))).mul hpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun m ↦ by positivity) fun m ↦ ?_
    have hnum : ((m * K_b + 1 : ℕ) : ℝ) ≤ (K_b + 1 : ℝ) * ((m : ℝ) + 1) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) K_b]
    calc ((m * K_b + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
        ≤ ((K_b + 1 : ℝ) * ((m : ℝ) + 1)) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (K_b + 1 : ℝ) * (((m : ℝ) + 1) / (2 : ℝ) ^ m) := by ring
  let thr_p : ℝ := (1 / (8 * A)) / (1 / (2 * A) + B₀)
  have hthr_pos : 0 < thr_p := div_pos (by positivity) (by positivity)
  have htend_half : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (htend_m_2.eventually_le_const hthr_pos)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp
    (htend_half.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
  let m : ℕ := max 2 (max m₁ m₂)
  let M : ℕ := 2 ^ m
  let k₀ : ℕ := m * K_b
  let C_grad : ℝ := (M : ℝ)
  have hM2 : 2 ≤ M := by
    have hm1 : 1 ≤ m := by omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hM_eq : (M : ℝ) = (2 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
  have hk₀_v : β₂ ^ k₀ * C_grad ^ 2 ≤ 1 := by
    dsimp [C_grad]
    rw [hM_eq]
    calc β₂ ^ (m * K_b) * ((2 : ℝ) ^ m) ^ 2
        = (β₂ ^ K_b) ^ m * ((2 : ℝ) ^ 2) ^ m := by
          rw [mul_comm m K_b, pow_mul]
          congr 1
          exact pow_right_comm 2 m 2
      _ = (β₂ ^ K_b) ^ m * (4 : ℝ) ^ m := by norm_num
      _ ≤ (1 / 8 : ℝ) ^ m * (4 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hβ2_pos.le _) hKb_v m)
            (by positivity)
      _ = (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      _ ≤ 1 / 4 := hm₂ m ((le_max_right _ _).trans (le_max_right _ _))
      _ ≤ 1 := by norm_num
  have hk₀_m : β₁ ^ (k₀ + 1) * (C_grad + 1) ≤ 1 / 2 := by
    dsimp [C_grad]
    rw [hM_eq]
    have hpow_le : β₁ ^ (m * K_b + 1) ≤ (1 / 4 : ℝ) ^ m := by
      rw [pow_succ, mul_comm m K_b, pow_mul]
      calc (β₁ ^ K_b) ^ m * β₁ ≤ (1 / 4 : ℝ) ^ m * 1 :=
            mul_le_mul (pow_le_pow_left₀ (pow_nonneg hβ1_nn _) hKb_m m) hβ1_lt.le hβ1_nn
              (by positivity)
        _ = (1 / 4 : ℝ) ^ m := mul_one _
    have hC1 : (2 : ℝ) ^ m + 1 ≤ 2 * (2 : ℝ) ^ m := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    calc β₁ ^ (m * K_b + 1) * ((2 : ℝ) ^ m + 1)
        ≤ (1 / 4 : ℝ) ^ m * (2 * (2 : ℝ) ^ m) :=
          mul_le_mul hpow_le hC1 (by positivity) (by positivity)
      _ = 2 * ((1 / 4 : ℝ) * 2) ^ m := by rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← mul_pow]
      _ = 2 * (1 / 2 : ℝ) ^ m := by norm_num
      _ ≤ 2 * (1 / 4) := mul_le_mul_of_nonneg_left
            (hm₂ m ((le_max_right _ _).trans (le_max_right _ _))) zero_le_two
      _ = 1 / 2 := by norm_num
  have hprob_fail : ((k₀ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ thr_p := by
    rw [hM_eq]
    exact hm₁ m ((le_max_left _ _).trans (le_max_right _ _))
  have hkM_def : M = (M - 2) + 2 := by omega
  let kM := M - 2
  have hM_val : ((kM + 2 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hkM_def.symm
  refine ⟨kM, k₀, C_grad, c₀, ?_, hc₀_pos, fun T hT_gt ↦ ?_⟩
  · rw [hM_val]; dsimp [C_grad]; linarith
  dsimp only
  let Ω := Fin T → Fin (kM + 2)
  let zeroM : Fin (kM + 2) := 0
  let μ : Measure Ω := (PMF.uniformOfFintype Ω).toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let g : ℕ → Ω → ℝ := fun t ω ↦
    if h : t < T then (if ω ⟨t, h⟩ = 0 then C_grad else -1) else -1
  have hg_def : ∀ t (ht : t < T) ω, g t ω = if ω ⟨t, ht⟩ = zeroM then C_grad else -1 := by
    intro t ht ω; simp [g, ht, zeroM]
  have hint_all : ∀ F : Ω → ℝ, Integrable F μ := fun F ↦ Integrable.of_finite
  have hcardΩ : Fintype.card Ω = M ^ T := by
    dsimp [Ω]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    dsimp [kM]
    rw [← hkM_def]
  have hint_eq : ∀ F : Ω → ℝ, ∫ ω, F ω ∂μ = (M ^ T : ℝ)⁻¹ * ∑ ω : Ω, F ω := fun F ↦ by
    rw [MeasureTheory.integral_fintype (hint_all F)]
    have hmass : ∀ ω : Ω, μ.real {ω} = (M ^ T : ℝ)⁻¹ := fun ω ↦ by
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
        PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardΩ]
      push_cast; rfl
    simp_rw [smul_eq_mul, hmass]
    rw [← mul_sum]
  have hcoord_count : ∀ (S : Finset (Fin T)),
      (Finset.univ.filter (fun ω : Ω ↦ ∀ s ∈ S, ω s ≠ zeroM)).card =
        (M - 1) ^ S.card * M ^ (T - S.card) := fun S ↦ by
    have hfilt : Finset.univ.filter (fun ω : Ω ↦ ∀ s ∈ S, ω s ≠ zeroM) =
        Fintype.piFinset (fun s : Fin T ↦
          if s ∈ S then Finset.univ.erase zeroM else Finset.univ) := by
      ext ω
      have h1 : ω ∈ Finset.univ.filter (fun ω : Ω ↦ ∀ s ∈ S, ω s ≠ zeroM) ↔
          ∀ s ∈ S, ω s ≠ zeroM := by simp
      have h2 : ω ∈ Fintype.piFinset (fun s : Fin T ↦
            if s ∈ S then Finset.univ.erase zeroM else Finset.univ) ↔
          ∀ s : Fin T, ω s ∈ (if s ∈ S then Finset.univ.erase zeroM else Finset.univ) :=
        Fintype.mem_piFinset
      rw [h1, h2]
      constructor
      · intro h s
        by_cases hs : s ∈ S
        · simp [hs, h s hs]
        · simp [hs]
      · intro h s hs
        have h3 := h s
        simp only [hs, ↓reduceIte] at h3
        exact (Finset.mem_erase.mp h3).1
    rw [hfilt, Fintype.card_piFinset]
    have hcard_one : ∀ s : Fin T,
        (if s ∈ S then Finset.univ.erase zeroM else Finset.univ).card =
          if s ∈ S then M - 1 else M := fun s ↦ by
      split_ifs
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          ← hkM_def]
      · rw [Finset.card_univ, Fintype.card_fin, ← hkM_def]
    simp_rw [hcard_one, Finset.prod_ite, Finset.prod_const]
    have h1 : (Finset.univ.filter (· ∈ S)).card = S.card := by simp
    have h2 : (Finset.univ.filter (· ∉ S)).card = T - S.card := by
      have htot : (Finset.univ.filter (· ∈ S)).card + (Finset.univ.filter (· ∉ S)).card = T := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      omega
    rw [h1, h2]
  have hg_pos : ∀ t, t < T → 0 < ∫ ω, g t ω ∂μ := fun t ht ↦ by
    rw [hint_eq]
    have hsum : ∑ ω : Ω, g t ω = (M ^ (T - 1) : ℝ) := by
      let i₀ : Fin T := ⟨t, ht⟩
      have hsplit : ∑ ω : Ω, g t ω =
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ω i₀ = zeroM), C_grad +
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ω i₀ ≠ zeroM), (-1 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω ↦ ω i₀ = zeroM)]
        congr 1
        · refine Finset.sum_congr rfl fun ω hω ↦ ?_
          rw [Finset.mem_filter] at hω
          rw [hg_def t ht ω]; simp [i₀, hω.2]
        · refine Finset.sum_congr rfl fun ω hω ↦ ?_
          rw [Finset.mem_filter] at hω
          rw [hg_def t ht ω]; simp [i₀, hω.2]
      have hc_ne : (Finset.univ.filter (fun ω : Ω ↦ ω i₀ ≠ zeroM)).card =
          (M - 1) * M ^ (T - 1) := by
        have h := hcoord_count {i₀}
        simpa using h
      have hc_eq : (Finset.univ.filter (fun ω : Ω ↦ ω i₀ = zeroM)).card = M ^ (T - 1) := by
        have htot : (Finset.univ.filter (fun ω : Ω ↦ ω i₀ = zeroM)).card +
            (Finset.univ.filter (fun ω : Ω ↦ ω i₀ ≠ zeroM)).card = M ^ T := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ← hcardΩ]
        have hT1 : M ^ T = M * M ^ (T - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ T)]
        have hM_mul : M * M ^ (T - 1) = M ^ (T - 1) + (M - 1) * M ^ (T - 1) := by
          have h1M : 1 + (M - 1) = M := by omega
          calc M * M ^ (T - 1) = (1 + (M - 1)) * M ^ (T - 1) := by rw [h1M]
            _ = M ^ (T - 1) + (M - 1) * M ^ (T - 1) := by rw [add_mul, one_mul]
        omega
      rw [hsplit, Finset.sum_const, Finset.sum_const, hc_eq, hc_ne, nsmul_eq_mul, nsmul_eq_mul]
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      have hcast1 : ((M ^ (T - 1) : ℕ) : ℝ) * C_grad +
          (((M - 1) * M ^ (T - 1) : ℕ) : ℝ) * (-1 : ℝ) = (M ^ (T - 1) : ℝ) := by
        dsimp [C_grad]
        rw [Nat.cast_mul, hM1, Nat.cast_pow]
        ring
      exact hcast1
    rw [hsum]
    positivity
  refine ⟨hg_pos, fun η hη ↦ ?_⟩
  let x : ℕ → Ω → ℝ := fun t ω ↦ (adam1DUnprojIter β₁ β₂ ε 0 1 η (fun k ↦ g k ω) 0 t).1
  let m_it : ℕ → Ω → ℝ := fun t ω ↦ (adam1DUnprojIter β₁ β₂ ε 0 1 η (fun k ↦ g k ω) 0 t).2.1
  let v : ℕ → Ω → ℝ := fun t ω ↦ (adam1DUnprojIter β₁ β₂ ε 0 1 η (fun k ↦ g k ω) 0 t).2.2
  have hdrift : ∀ t, k₀ ≤ t → t < T →
      c₀ ≤ ∫ ω, (-m_it (t + 1) ω / Real.sqrt (v (t + 1) ω + ε)) ∂μ := fun t ht_lo ht_hi ↦ by
    let F : Ω → ℝ := fun ω ↦ -m_it (t + 1) ω / Real.sqrt (v (t + 1) ω + ε)
    let S : Finset (Fin T) :=
      Finset.univ.filter (fun s : Fin T ↦ t - k₀ ≤ s.1 ∧ s.1 ≤ t)
    have hS_card : S.card = k₀ + 1 := by
      have hbij : S = (Finset.Icc (t - k₀) t).image (fun n : ℕ ↦
          if h : n < T then ⟨n, h⟩ else ⟨0, by omega⟩) := by
        ext s
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨s.1, ⟨h1, h2⟩, by simp [s.isLt]⟩
        · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
          have hn : n < T := by omega
          simp [hn, h1, h2]
      rw [hbij, Finset.card_image_of_injOn]
      · simp only [Nat.card_Icc]; omega
      · intro a ha b hb hab
        simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
        have haT : a < T := by omega
        have hbT : b < T := by omega
        simp only [haT, hbT, ↓reduceDIte, Fin.mk.injEq] at hab
        exact hab
    let E_fin : Finset Ω := Finset.univ.filter (fun ω : Ω ↦ ∀ s ∈ S, ω s ≠ zeroM)
    have hE_card : E_fin.card = (M - 1) ^ (k₀ + 1) * M ^ (T - (k₀ + 1)) := by
      simpa [hS_card] using hcoord_count S
    have hE_prob : 1 - ((k₀ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ ((E_fin.card : ℝ) / (M ^ T : ℝ)) := by
      have hT_split : (M ^ T : ℝ) = (M : ℝ) ^ (k₀ + 1) * (M : ℝ) ^ (T - (k₀ + 1)) := by
        have h1 : M ^ T = M ^ (k₀ + 1) * M ^ (T - (k₀ + 1)) := by
          rw [← pow_add]; congr 1; omega
        exact_mod_cast h1
      rw [hE_card, hT_split]
      push_cast
      have hdiv : ((M - 1 : ℕ) : ℝ) ^ (k₀ + 1) * (M : ℝ) ^ (T - (k₀ + 1)) /
            ((M : ℝ) ^ (k₀ + 1) * (M : ℝ) ^ (T - (k₀ + 1))) =
          (1 - 1 / (M : ℝ)) ^ (k₀ + 1) := by
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        rw [hM1, mul_div_mul_right _ _ (by positivity)]
        rw [← div_pow, sub_div, div_self hM_ne]
      rw [hdiv]
      have hm_1le : (-2 : ℝ) ≤ -1 / (M : ℝ) := by
        have h1 : (-1 : ℝ) ≤ -1 / (M : ℝ) := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_self zero_le_one (by exact_mod_cast (by omega : 1 ≤ M))
        linarith only [h1]
      have hbern := one_add_mul_le_pow hm_1le (k₀ + 1)
      have hcalc : 1 - ((k₀ : ℝ) + 1) / (M : ℝ) ≤ (1 - 1 / (M : ℝ)) ^ (k₀ + 1) := by
        calc 1 - ((k₀ : ℝ) + 1) / (M : ℝ)
            = 1 + ((k₀ + 1 : ℕ) : ℝ) * (-1 / (M : ℝ)) := by push_cast; ring
          _ ≤ (1 + (-1 / (M : ℝ))) ^ (k₀ + 1) := hbern
          _ = (1 - 1 / (M : ℝ)) ^ (k₀ + 1) := by ring
      linarith only [hdiv, hcalc]
    have hE_good : ∀ ω ∈ E_fin, 1 / (2 * A) ≤ F ω := fun ω hω ↦ by
      rw [Finset.mem_filter] at hω
      have hg_neg : ∀ j, j ≤ k₀ → g (t - k₀ + j) ω = -1 := fun j hj ↦ by
        have hlt : t - k₀ + j < T := by omega
        let idx : Fin T := ⟨t - k₀ + j, hlt⟩
        have hS_mem : idx ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, idx]
          omega
        have hne := hω.2 idx hS_mem
        rw [hg_def (t - k₀ + j) hlt ω]; simp [idx, hne]
      have hC2 : (2 : ℝ) ≤ C_grad := by dsimp [C_grad]; exact_mod_cast hM2
      have hm_ub_all : ∀ s, m_it s ω ≤ C_grad := fun s ↦ by
        induction s with
        | zero => change (0 : ℝ) ≤ C_grad; positivity
        | succ k ih =>
          have hgk : g k ω ≤ C_grad := by
            dsimp [g]; split_ifs <;> linarith only [hC2]
          change β₁ * m_it k ω + (1 - β₁) * g k ω ≤ C_grad
          calc β₁ * m_it k ω + (1 - β₁) * g k ω
              ≤ β₁ * C_grad + (1 - β₁) * C_grad :=
                add_le_add (mul_le_mul_of_nonneg_left ih hβ1_nn)
                  (mul_le_mul_of_nonneg_left hgk (by linarith))
            _ = C_grad := by ring
      have hv_ub_all : ∀ s, v s ω ≤ C_grad ^ 2 := fun s ↦ by
        induction s with
        | zero =>
          change (1 : ℝ) ≤ C_grad ^ 2
          nlinarith only [hC2]
        | succ k ih =>
          have hgk2 : g k ω ^ 2 ≤ C_grad ^ 2 := by
            dsimp [g]; split_ifs
            · exact le_rfl
            · rw [neg_sq, one_pow]; nlinarith only [hC2]
            · rw [neg_sq, one_pow]; nlinarith only [hC2]
          change β₂ * v k ω + (1 - β₂) * g k ω ^ 2 ≤ C_grad ^ 2
          calc β₂ * v k ω + (1 - β₂) * g k ω ^ 2
              ≤ β₂ * C_grad ^ 2 + (1 - β₂) * C_grad ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left ih hβ2_pos.le)
                  (mul_le_mul_of_nonneg_left hgk2 (by linarith))
            _ = C_grad ^ 2 := by ring
      have hrun_m : ∀ j, j ≤ k₀ + 1 →
          m_it (t - k₀ + j) ω ≤ β₁ ^ j * (C_grad + 1) - 1 := fun j hj ↦ by
        induction j with
        | zero => simpa using hm_ub_all (t - k₀)
        | succ j ih =>
          have hgj := hg_neg j (by omega)
          rw [show t - k₀ + (j + 1) = (t - k₀ + j) + 1 by ring]
          change β₁ * m_it (t - k₀ + j) ω + (1 - β₁) * g (t - k₀ + j) ω ≤ _
          rw [hgj, show β₁ * m_it (t - k₀ + j) ω + (1 - β₁) * (-1) =
            β₁ * m_it (t - k₀ + j) ω - (1 - β₁) by ring]
          calc β₁ * m_it (t - k₀ + j) ω - (1 - β₁)
              ≤ β₁ * (β₁ ^ j * (C_grad + 1) - 1) - (1 - β₁) :=
                sub_le_sub_right (mul_le_mul_of_nonneg_left (ih (by omega)) hβ1_nn) _
            _ = β₁ ^ (j + 1) * (C_grad + 1) - 1 := by rw [pow_succ]; ring
      have hrun_v : ∀ j, j ≤ k₀ + 1 →
          v (t - k₀ + j) ω ≤ β₂ ^ j * C_grad ^ 2 + 1 := fun j hj ↦ by
        induction j with
        | zero =>
          simp only [add_zero, pow_zero, one_mul]
          linarith [hv_ub_all (t - k₀)]
        | succ j ih =>
          have hgj := hg_neg j (by omega)
          rw [show t - k₀ + (j + 1) = (t - k₀ + j) + 1 by ring]
          change β₂ * v (t - k₀ + j) ω + (1 - β₂) * g (t - k₀ + j) ω ^ 2 ≤ _
          rw [hgj]
          calc β₂ * v (t - k₀ + j) ω + (1 - β₂) * (-1) ^ 2
              ≤ β₂ * (β₂ ^ j * C_grad ^ 2 + 1) + (1 - β₂) :=
                add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) hβ2_pos.le) (by linarith)
            _ = β₂ ^ (j + 1) * C_grad ^ 2 + 1 := by rw [pow_succ]; ring
      have hidx : t - k₀ + (k₀ + 1) = t + 1 := by omega
      have hm_final : m_it (t + 1) ω ≤ -1 / 2 := by
        have h1 := hrun_m (k₀ + 1) le_rfl
        rw [hidx] at h1
        linarith
      have hv_final : v (t + 1) ω ≤ 2 := by
        have h1 := hrun_v (k₀ + 1) le_rfl
        rw [hidx] at h1
        have hpow : β₂ ^ (k₀ + 1) ≤ β₂ ^ k₀ := pow_le_pow_of_le_one hβ2_pos.le hβ2_lt.le (by omega)
        have h2 : β₂ ^ (k₀ + 1) * C_grad ^ 2 ≤ 1 :=
          (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans hk₀_v
        linarith
      have hv_pos_final : 0 < Real.sqrt (v (t + 1) ω + ε) := by
        have hv_nn_s : ∀ s, 0 ≤ v s ω := fun s ↦ by
          induction s with
          | zero => change (0 : ℝ) ≤ 1; norm_num
          | succ k ih =>
            change 0 ≤ β₂ * v k ω + (1 - β₂) * g k ω ^ 2
            exact add_nonneg (mul_nonneg hβ2_pos.le ih) (mul_nonneg (by linarith) (sq_nonneg _))
        exact Real.sqrt_pos.mpr (by linarith [hv_nn_s (t + 1)])
      have hden_le : Real.sqrt (v (t + 1) ω + ε) ≤ A := Real.sqrt_le_sqrt (by linarith)
      dsimp [F]
      calc 1 / (2 * A) = (1 / 2) / A := by ring
        _ ≤ (-m_it (t + 1) ω) / A := div_le_div_of_nonneg_right (by linarith) hA_pos.le
        _ ≤ (-m_it (t + 1) ω) / Real.sqrt (v (t + 1) ω + ε) :=
            div_le_div_of_nonneg_left (by linarith) hv_pos_final hden_le
        _ = -m_it (t + 1) ω / Real.sqrt (v (t + 1) ω + ε) := by rw [neg_div]
    have h_worst : ∀ ω : Ω, -B₀ ≤ F ω := fun ω ↦ by
      have hC1 : (1 : ℝ) ≤ C_grad := by dsimp [C_grad]; exact_mod_cast (by omega : 1 ≤ M)
      dsimp [F, B₀]
      have h_step := adam1D_unproj_worst_step hβ1_nn hβ1_lt hβ2_pos hβ2_lt hβ_ratio hε hC1
        (m_it := fun s ↦ m_it s ω) (v := fun s ↦ v s ω) (g := fun s ↦ g s ω) rfl rfl
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun s ↦ by
          dsimp [g]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl]) t
      simp only [neg_div] at h_step ⊢
      exact h_step
    rw [hint_eq]
    have hsplit_sum : ∑ ω : Ω, F ω = ∑ ω ∈ E_fin, F ω + ∑ ω ∈ Finset.univ \ E_fin, F ω := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E_fin), add_comm]
    have hE_sum : (E_fin.card : ℝ) * (1 / (2 * A)) ≤ ∑ ω ∈ E_fin, F ω := by
      calc (E_fin.card : ℝ) * (1 / (2 * A)) = ∑ _ω ∈ E_fin, (1 / (2 * A)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ E_fin, F ω := Finset.sum_le_sum hE_good
    have hEc_card : ((Finset.univ \ E_fin).card : ℝ) = (M ^ T : ℝ) - (E_fin.card : ℝ) := by
      have hsum_c := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E_fin)
      have hc : (Finset.univ : Finset Ω).card = M ^ T := hcardΩ
      have h_nat : (Finset.univ \ E_fin).card = M ^ T - E_fin.card := by omega
      have h1 : E_fin.card ≤ M ^ T := hc ▸ Finset.card_le_univ E_fin
      rw [h_nat, Nat.cast_sub h1]
      push_cast; rfl
    have hEc_sum : -((M ^ T : ℝ) - (E_fin.card : ℝ)) * B₀ ≤
        ∑ ω ∈ Finset.univ \ E_fin, F ω := by
      calc -((M ^ T : ℝ) - (E_fin.card : ℝ)) * B₀
          = ∑ _ω ∈ Finset.univ \ E_fin, (-B₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, hEc_card]; ring
        _ ≤ ∑ ω ∈ Finset.univ \ E_fin, F ω := Finset.sum_le_sum fun ω _ ↦ h_worst ω
    let p_good : ℝ := (E_fin.card : ℝ) / (M ^ T : ℝ)
    have hp_ge : 1 - ((k₀ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ p_good := hE_prob
    have hp_fail_bd : 1 - p_good ≤ thr_p := by linarith
    have h_pos_M : (0 : ℝ) < (M ^ T : ℝ) := by positivity
    have h1 : p_good * (1 / (2 * A)) - (1 - p_good) * B₀ ≤
        (M ^ T : ℝ)⁻¹ * ∑ ω : Ω, F ω := by
      rw [hsplit_sum, mul_add]
      have hA_term : p_good * (1 / (2 * A)) ≤ (M ^ T : ℝ)⁻¹ * ∑ ω ∈ E_fin, F ω := by
        rw [div_mul_eq_mul_div, ← inv_mul_eq_div]
        exact mul_le_mul_of_nonneg_left hE_sum (by positivity)
      have hB_term :
          -(1 - p_good) * B₀ ≤ (M ^ T : ℝ)⁻¹ * ∑ ω ∈ Finset.univ \ E_fin, F ω := by
        have h1 :
            -(1 - p_good) * B₀ = (M ^ T : ℝ)⁻¹ * (-((M ^ T : ℝ) - (E_fin.card : ℝ)) * B₀) := by
          dsimp [p_good]; field_simp [h_pos_M.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left hEc_sum (by positivity)
      linarith only [hA_term, hB_term]
    have hp_half : 1 / 2 ≤ p_good := by
      have h1 : thr_p ≤ 1 / 2 := by
        dsimp [thr_p]
        rw [div_le_iff₀ (by positivity)]
        have h14 : 1 / (8 * A) ≤ 1 / (4 * A) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        have h24 : 1 / (4 * A) ≤ (1 / (2 * A) + B₀) * (1 / 2) := by
          calc 1 / (4 * A) = (1 / (2 * A)) * (1 / 2) := by ring
            _ ≤ (1 / (2 * A) + B₀) * (1 / 2) :=
                mul_le_mul_of_nonneg_right (by linarith only [hB₀_pos]) (by norm_num)
        linarith only [h14, h24]
      linarith only [hp_fail_bd, h1]
    have h2 : c₀ ≤ p_good * (1 / (2 * A)) - (1 - p_good) * B₀ := by
      have hA_ge : 1 / (4 * A) ≤ p_good * (1 / (2 * A)) := by
        calc 1 / (4 * A) = (1 / 2) * (1 / (2 * A)) := by ring
          _ ≤ p_good * (1 / (2 * A)) := mul_le_mul_of_nonneg_right hp_half (by positivity)
      have hB_le : (1 - p_good) * B₀ ≤ thr_p * B₀ :=
        mul_le_mul_of_nonneg_right hp_fail_bd hB₀_pos.le
      have hthr_bd : thr_p * B₀ ≤ 1 / (8 * A) := by
        dsimp [thr_p]
        calc (1 / (8 * A) / (1 / (2 * A) + B₀)) * B₀
            = (1 / (8 * A)) * (B₀ / (1 / (2 * A) + B₀)) := by ring
          _ ≤ (1 / (8 * A)) * 1 :=
              mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).mpr
                  (by linarith [show 0 < 1 / (2 * A) by positivity]))
                (by positivity)
          _ = 1 / (8 * A) := mul_one _
      dsimp [c₀]
      have h18 : 1 / (4 * A) - 1 / (8 * A) = 1 / (8 * A) := by
        field_simp [hA_pos.ne']; ring
      linarith only [hA_ge, hB_le, hthr_bd, h18]
    exact h2.trans h1
  refine ⟨hdrift, ?_⟩
  have htele : ∀ n, k₀ ≤ n → n ≤ T →
      ((n - k₀ : ℕ) : ℝ) * (η * c₀) ≤ ∫ ω, x n ω ∂μ - ∫ ω, x k₀ ω ∂μ := fun n hlo hhi ↦ by
    induction n with
    | zero =>
      have hk0_z : k₀ = 0 := by omega
      rw [hk0_z]; simp
    | succ k ih =>
      by_cases hk : k < k₀
      · have : k + 1 = k₀ := by omega
        rw [this]; simp
      · have hk_ge : k₀ ≤ k := by omega
        have hk_lt : k < T := by omega
        have hstep_eq : ∀ ω, x (k + 1) ω - x k ω =
            η * (-m_it (k + 1) ω / Real.sqrt (v (k + 1) ω + ε)) := fun ω ↦ by
          change (x k ω - η * m_it (k + 1) ω / Real.sqrt (v (k + 1) ω + ε)) - x k ω = _
          ring
        have hdiff_int : η * c₀ ≤ ∫ ω, x (k + 1) ω ∂μ - ∫ ω, x k ω ∂μ := by
          rw [← integral_sub (hint_all _) (hint_all _)]
          simp_rw [hstep_eq, integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hdrift k hk_ge hk_lt) hη.le
        have ih_k := ih hk_ge (by omega)
        have hsub_eq : ((k + 1 - k₀ : ℕ) : ℝ) = ((k - k₀ : ℕ) : ℝ) + 1 := by
          have : k + 1 - k₀ = (k - k₀) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hsub_eq]
        linarith
  exact htele T hT_gt.le le_rfl

end AdamStochasticCounterexample

section AMSGradRegret

/-- Coordinate-wise AMSGrad recursion on `[-D, D]^d`:
`β₁ₜ = β₁ * lam ^ t`,
`m (t + 1) i = β₁ₜ * m t i + (1 - β₁ₜ) * g t i`,
`v (t + 1) i = β₂ * v t i + (1 - β₂) * g t i ^ 2`,
`vHat (t + 1) i = max (vHat t i) (v (t + 1) i)`,
`x (t + 1) i = max (-D) (min D (x t i - η t * m (t + 1) i / √(vHat (t + 1) i + ε)))`. -/
def amsgradBoxIter {d : ℕ} (β₁ lam β₂ ε D : ℝ) (η : ℕ → ℝ)
    (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (x₀ : Fin d → ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
  Nat.rec (x₀, 0, 0, 0) fun t prev ↦
    let β₁t := β₁ * lam ^ t
    let gt := g t prev.1
    let mnext : Fin d → ℝ := fun i ↦ β₁t * prev.2.1 i + (1 - β₁t) * gt i
    let vnext : Fin d → ℝ := fun i ↦ β₂ * prev.2.2.1 i + (1 - β₂) * gt i ^ 2
    let vHatnext : Fin d → ℝ := fun i ↦ max (prev.2.2.2 i) (vnext i)
    let xnext : Fin d → ℝ := fun i ↦
      max (-D) (min D (prev.1 i - η t * mnext i / Real.sqrt (vHatnext i + ε)))
    (xnext, mnext, vnext, vHatnext)

private lemma amsgrad_nonmono_abel_le {M : ℝ} (hM : 0 ≤ M) {β₁ lam : ℝ}
    (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {a Δ : ℕ → ℝ} (ha_nn : ∀ t, 0 ≤ a t) (ha_mono : ∀ t, a t ≤ a (t + 1))
    (hΔ_nn : ∀ t, 0 ≤ Δ t) (hΔ_bd : ∀ t, Δ t ≤ M) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ range T, (a t / (1 - β₁ * lam ^ t)) * (Δ t - Δ (t + 1)) ≤
      (M / (1 - β₁)) * a (T - 1) := by
  let c : ℕ → ℝ := fun t ↦ a t / (1 - β₁ * lam ^ t)
  have h1m_pos : ∀ t, 0 < 1 - β₁ * lam ^ t := fun t ↦ by
    have hpow : lam ^ t ≤ 1 := pow_le_one₀ hlam0 hlam1.le
    nlinarith [pow_nonneg hlam0 t]
  have h1m_ge : ∀ t, 1 - β₁ ≤ 1 - β₁ * lam ^ t := fun t ↦ by
    have hpow : lam ^ t ≤ 1 := pow_le_one₀ hlam0 hlam1.le
    nlinarith
  have hc_step : ∀ t, c (t + 1) - c t ≤ (a (t + 1) - a t) / (1 - β₁) := fun t ↦ by
    have hlam_decr : 1 - β₁ * lam ^ t ≤ 1 - β₁ * lam ^ (t + 1) := by
      have hpow : lam ^ (t + 1) ≤ lam ^ t := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hlam0 _) hlam1.le
      nlinarith
    have h1 : a t / (1 - β₁ * lam ^ (t + 1)) ≤ a t / (1 - β₁ * lam ^ t) :=
      div_le_div_of_nonneg_left (ha_nn t) (h1m_pos t) hlam_decr
    have h2 : c (t + 1) - c t ≤ (a (t + 1) - a t) / (1 - β₁ * lam ^ (t + 1)) := by
      dsimp [c]; rw [sub_div]; linarith
    have h3 : (a (t + 1) - a t) / (1 - β₁ * lam ^ (t + 1)) ≤ (a (t + 1) - a t) / (1 - β₁) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (ha_mono t)) (by linarith) (h1m_ge (t + 1))
    linarith
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  simp only [Nat.succ_sub_one]
  have hrearr_all : ∀ n, ∑ t ∈ range (n + 1), c t * (Δ t - Δ (t + 1)) + c n * Δ (n + 1) =
      c 0 * Δ 0 + ∑ t ∈ range n, (c (t + 1) - c t) * Δ (t + 1) := fun n ↦ by
    induction n with
    | zero => simp; ring
    | succ k ih =>
      have hstep : ∑ t ∈ range (k + 1 + 1), c t * (Δ t - Δ (t + 1)) + c (k + 1) * Δ (k + 2) =
          (∑ t ∈ range (k + 1), c t * (Δ t - Δ (t + 1)) + c k * Δ (k + 1)) +
            (c (k + 1) - c k) * Δ (k + 1) := by
        rw [sum_range_succ]; ring
      rw [hstep, ih, sum_range_succ]; ring
  have hrearr := hrearr_all N
  have hterm : ∀ t ∈ range N, (c (t + 1) - c t) * Δ (t + 1) ≤
      ((a (t + 1) - a t) / (1 - β₁)) * M := fun t _ ↦ by
    by_cases hpos : 0 ≤ c (t + 1) - c t
    · exact mul_le_mul (hc_step t) (hΔ_bd (t + 1)) (hΔ_nn (t + 1))
        (div_nonneg (sub_nonneg.mpr (ha_mono t)) (by linarith))
    · have hneg : (c (t + 1) - c t) * Δ (t + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (hΔ_nn (t + 1))
      have hrhs : 0 ≤ ((a (t + 1) - a t) / (1 - β₁)) * M :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr (ha_mono t)) (by linarith)) hM
      linarith
  have hsum_terms : ∑ t ∈ range N, (c (t + 1) - c t) * Δ (t + 1) ≤
      (M / (1 - β₁)) * (a N - a 0) := by
    calc ∑ t ∈ range N, (c (t + 1) - c t) * Δ (t + 1)
        ≤ ∑ t ∈ range N, ((a (t + 1) - a t) / (1 - β₁)) * M := Finset.sum_le_sum hterm
      _ = (M / (1 - β₁)) * ∑ t ∈ range N, (a (t + 1) - a t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (M / (1 - β₁)) * (a N - a 0) := by
          congr 1; exact Finset.sum_range_sub a N
  have hc0 : c 0 * Δ 0 ≤ (M / (1 - β₁)) * a 0 := by
    have h1 : c 0 ≤ a 0 / (1 - β₁) := div_le_div_of_nonneg_left (ha_nn 0) (by linarith) (h1m_ge 0)
    calc c 0 * Δ 0 ≤ (a 0 / (1 - β₁)) * M :=
          mul_le_mul h1 (hΔ_bd 0) (hΔ_nn 0) (div_nonneg (ha_nn 0) (by linarith))
      _ = (M / (1 - β₁)) * a 0 := by ring
  have hcN_nn : 0 ≤ c N * Δ (N + 1) :=
    mul_nonneg (div_nonneg (ha_nn N) (h1m_pos N).le) (hΔ_nn (N + 1))
  calc ∑ t ∈ range (N + 1), c t * (Δ t - Δ (t + 1))
      ≤ c 0 * Δ 0 + ∑ t ∈ range N, (c (t + 1) - c t) * Δ (t + 1) := by linarith [hrearr, hcN_nn]
    _ ≤ (M / (1 - β₁)) * a 0 + (M / (1 - β₁)) * (a N - a 0) := add_le_add hc0 hsum_terms
    _ = (M / (1 - β₁)) * a N := by ring

private lemma amsgrad_second_moment_sum_le {β₁ lam β₂ ε G_max η₀ : ℝ}
    (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1) (hβ_ratio : β₁ ^ 2 < β₂) (hε : 0 < ε)
    (hG : 0 ≤ G_max) (hη : 0 < η₀)
    {m_it v vHat g : ℕ → ℝ} (hm0 : m_it 0 = 0) (hv0 : v 0 = 0) (hvHat0 : vHat 0 = 0)
    (hm_step : ∀ t, m_it (t + 1) = (β₁ * lam ^ t) * m_it t + (1 - β₁ * lam ^ t) * g t)
    (hv_step : ∀ t, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hvHat_step : ∀ t, vHat (t + 1) = max (vHat t) (v (t + 1)))
    (hg_bd : ∀ t, |g t| ≤ G_max) (T : ℕ) :
    ∑ t ∈ range T, (η₀ / Real.sqrt ((t : ℝ) + 1)) * m_it (t + 1) ^ 2 /
        Real.sqrt (vHat (t + 1) + ε) ≤
      (2 * η₀ * G_max * Real.sqrt (T : ℝ)) /
        ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) := by
  let r : ℝ := β₁ / Real.sqrt β₂
  have hr_nn : 0 ≤ r := div_nonneg hβ1_nn (Real.sqrt_nonneg _)
  have hr_lt : r < 1 := by
    have hsq : r ^ 2 < 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt hβ2_pos.le, one_pow]
      exact (div_lt_one hβ2_pos).mpr hβ_ratio
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ by
    induction t with
    | zero => linarith [hv0]
    | succ k ih =>
      rw [hv_step]
      exact add_nonneg (mul_nonneg hβ2_pos.le ih) (mul_nonneg (by linarith) (sq_nonneg _))
  have hv_le_vHat : ∀ t, v t ≤ vHat t := fun t ↦ by
    cases t with
    | zero => linarith [hv0, hvHat0]
    | succ k => rw [hvHat_step]; exact le_max_right _ _
  have hvHat_nn : ∀ t, 0 ≤ vHat t := fun t ↦ (hv_nn t).trans (hv_le_vHat t)
  have hm_repr : ∀ t, m_it (t + 1) ^ 2 ≤
      (1 / (1 - β₁)) * ∑ j ∈ range (t + 1), β₁ ^ (t - j) * g j ^ 2 := fun t ↦ by
    -- First show `|m_it (t + 1)| ≤ ∑ j ∈ range (t + 1), β₁ ^ (t - j) * |g j|`
    have hm_abs : ∀ k, |m_it (k + 1)| ≤ ∑ j ∈ range (k + 1), β₁ ^ (k - j) * |g j| := fun k ↦ by
      induction k with
      | zero =>
        simp only [zero_add, hm_step, hm0, mul_zero, pow_zero, Nat.sub_self,
          sum_range_one, abs_mul, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by rw [abs_of_nonneg (by linarith)]; linarith)
      | succ k ih =>
        have hβk1 : β₁ * lam ^ (k + 1) ≤ β₁ :=
          mul_le_of_le_one_right hβ1_nn (pow_le_one₀ hlam0 hlam1.le)
        have h1m : 1 - β₁ * lam ^ (k + 1) ≤ 1 := by
          linarith [mul_nonneg hβ1_nn (pow_nonneg hlam0 (k + 1))]
        rw [hm_step]
        calc |β₁ * lam ^ (k + 1) * m_it (k + 1) + (1 - β₁ * lam ^ (k + 1)) * g (k + 1)|
            ≤ |β₁ * lam ^ (k + 1) * m_it (k + 1)| + |(1 - β₁ * lam ^ (k + 1)) * g (k + 1)| :=
              abs_add_le _ _
          _ = (β₁ * lam ^ (k + 1)) * |m_it (k + 1)| + (1 - β₁ * lam ^ (k + 1)) * |g (k + 1)| := by
              rw [abs_mul (β₁ * lam ^ (k + 1)), abs_mul (1 - β₁ * lam ^ (k + 1)),
                abs_of_nonneg (mul_nonneg hβ1_nn (pow_nonneg hlam0 _)),
                abs_of_nonneg (sub_nonneg.mpr (hβk1.trans hβ1_lt.le))]
          _ ≤ β₁ * |m_it (k + 1)| + 1 * |g (k + 1)| := by
              exact add_le_add (mul_le_mul_of_nonneg_right hβk1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right h1m (abs_nonneg _))
          _ ≤ β₁ * (∑ j ∈ range (k + 1), β₁ ^ (k - j) * |g j|) + |g (k + 1)| := by
              linarith [mul_le_mul_of_nonneg_left ih hβ1_nn]
          _ = ∑ j ∈ range (k + 2), β₁ ^ (k + 1 - j) * |g j| := by
              nth_rw 2 [sum_range_succ]
              rw [Nat.sub_self, pow_zero, one_mul, mul_sum]
              congr 1
              refine sum_congr rfl fun j hj ↦ ?_
              have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
              rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (range (t + 1))
      (fun j ↦ Real.sqrt (β₁ ^ (t - j))) (fun j ↦ Real.sqrt (β₁ ^ (t - j)) * |g j|)
    have hS_geom : ∑ j ∈ range (t + 1), (Real.sqrt (β₁ ^ (t - j))) ^ 2 ≤ 1 / (1 - β₁) := by
      have hsq : ∀ j ∈ range (t + 1), (Real.sqrt (β₁ ^ (t - j))) ^ 2 = β₁ ^ (t - j) := fun j _ ↦
        Real.sq_sqrt (pow_nonneg hβ1_nn _)
      rw [sum_congr rfl hsq]
      have hrev : ∑ j ∈ range (t + 1), β₁ ^ (t - j) = ∑ j ∈ range (t + 1), β₁ ^ j := by
        rw [← Finset.sum_range_reflect (fun j ↦ β₁ ^ j) (t + 1)]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj' : j < t + 1 := Finset.mem_range.mp hj
        congr 1
      rw [hrev]
      have hgeom_all : ∀ n, (1 - β₁) * ∑ j ∈ range n, β₁ ^ j = 1 - β₁ ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
      have hgeom := hgeom_all (t + 1)
      rw [le_div_iff₀ (by linarith)]
      linarith [pow_nonneg hβ1_nn (t + 1), hgeom]
    have hprod_eq : ∑ j ∈ range (t + 1),
        Real.sqrt (β₁ ^ (t - j)) * (Real.sqrt (β₁ ^ (t - j)) * |g j|) =
        ∑ j ∈ range (t + 1), β₁ ^ (t - j) * |g j| := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hβ1_nn _)]
    have hrhs_eq : ∑ j ∈ range (t + 1), (Real.sqrt (β₁ ^ (t - j)) * |g j|) ^ 2 =
        ∑ j ∈ range (t + 1), β₁ ^ (t - j) * g j ^ 2 := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ1_nn _), sq_abs]
    calc m_it (t + 1) ^ 2 = |m_it (t + 1)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j ∈ range (t + 1), β₁ ^ (t - j) * |g j|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hm_abs t) 2
      _ = (∑ j ∈ range (t + 1),
            Real.sqrt (β₁ ^ (t - j)) * (Real.sqrt (β₁ ^ (t - j)) * |g j|)) ^ 2 := by rw [hprod_eq]
      _ ≤ (∑ j ∈ range (t + 1), (Real.sqrt (β₁ ^ (t - j))) ^ 2) *
            ∑ j ∈ range (t + 1), (Real.sqrt (β₁ ^ (t - j)) * |g j|) ^ 2 := hcs2
      _ ≤ (1 / (1 - β₁)) * ∑ j ∈ range (t + 1), β₁ ^ (t - j) * g j ^ 2 := by
          rw [hrhs_eq]
          exact mul_le_mul_of_nonneg_right hS_geom
            (sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hβ1_nn _) (sq_nonneg _))
  have hv_lb : ∀ t j, j ≤ t → (1 - β₂) * β₂ ^ (t - j) * g j ^ 2 ≤ v (t + 1) := fun t j hj ↦ by
    induction t with
    | zero =>
      have : j = 0 := by omega
      subst this; simp [hv_step, hv0]
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · simp only [Nat.sub_self, pow_zero, mul_one]
        nth_rw 1 [hv_step]
        linarith [mul_nonneg hβ2_pos.le (hv_nn (k + 1))]
      · have ih' := ih (Nat.le_of_lt_succ hj')
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ, hv_step]
        calc (1 - β₂) * (β₂ ^ (k - j) * β₂) * g j ^ 2
            = β₂ * ((1 - β₂) * β₂ ^ (k - j) * g j ^ 2) := by ring
          _ ≤ β₂ * v (k + 1) + (1 - β₂) * g (k + 1) ^ 2 := by
              linarith [mul_le_mul_of_nonneg_left ih' hβ2_pos.le,
                mul_nonneg (sub_nonneg.mpr hβ2_lt.le) (sq_nonneg (g (k + 1)))]
  have hterm_step : ∀ (t : ℕ), (η₀ / Real.sqrt ((t : ℝ) + 1)) * m_it (t + 1) ^ 2 /
        Real.sqrt (vHat (t + 1) + ε) ≤
      (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
        ∑ j ∈ range (t + 1), r ^ (t - j) * (|g j| / Real.sqrt ((j : ℝ) + 1)) := fun t ↦ by
    have hsplit : ∑ j ∈ range (t + 1),
        (β₁ ^ (t - j) * g j ^ 2) / Real.sqrt (vHat (t + 1) + ε) ≤
        (1 / Real.sqrt (1 - β₂)) * ∑ j ∈ range (t + 1), r ^ (t - j) * |g j| := by
      rw [mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      have hj' : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      by_cases hg0 : g j = 0
      · simp [hg0]
      · have hgj_pos : 0 < |g j| := abs_pos.mpr hg0
        have hden : Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (t - j) * |g j| ≤
            Real.sqrt (vHat (t + 1) + ε) := by
          have h1 : (Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (t - j) * |g j|) ^ 2 ≤
              vHat (t + 1) + ε := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), pow_right_comm,
              Real.sq_sqrt hβ2_pos.le, sq_abs]
            linarith [hv_lb t j hj', hv_le_vHat (t + 1)]
          exact Real.le_sqrt_of_sq_le h1
        have hden_pos : 0 < Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (t - j) * |g j| :=
          mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith))
            (pow_pos (Real.sqrt_pos.mpr hβ2_pos) _)) hgj_pos
        calc (β₁ ^ (t - j) * g j ^ 2) / Real.sqrt (vHat (t + 1) + ε)
            ≤ (β₁ ^ (t - j) * |g j| ^ 2) /
                (Real.sqrt (1 - β₂) * Real.sqrt β₂ ^ (t - j) * |g j|) := by
              rw [sq_abs]
              exact div_le_div_of_nonneg_left (by positivity) hden_pos hden
          _ = (1 / Real.sqrt (1 - β₂)) * (r ^ (t - j) * |g j|) := by
              dsimp [r]; rw [div_pow]; field_simp [hgj_pos.ne',
                (Real.sqrt_pos.mpr hβ2_pos).ne',
                (Real.sqrt_pos.mpr (by linarith : 0 < 1 - β₂)).ne']
    have hη_le : ∀ j ∈ range (t + 1),
        (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤ 1 / Real.sqrt ((j : ℝ) + 1) := fun j hj ↦ by
      have hj' : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hj' 1))
    have h1 := mul_le_mul_of_nonneg_left (hm_repr t)
      (div_nonneg hη.le (Real.sqrt_nonneg ((t : ℝ) + 1)))
    have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg (vHat (t + 1) + ε))
    have hst_pos : Real.sqrt ((t : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1m_ne : 1 - β₁ ≠ 0 := by linarith
    have hsq2_ne : Real.sqrt (1 - β₂) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    calc (η₀ / Real.sqrt ((t : ℝ) + 1)) * m_it (t + 1) ^ 2 / Real.sqrt (vHat (t + 1) + ε)
        ≤ (η₀ / Real.sqrt ((t : ℝ) + 1)) * ((1 / (1 - β₁)) *
            ∑ j ∈ range (t + 1), β₁ ^ (t - j) * g j ^ 2) / Real.sqrt (vHat (t + 1) + ε) := h2
      _ = (η₀ / (Real.sqrt ((t : ℝ) + 1) * (1 - β₁))) *
            ∑ j ∈ range (t + 1), (β₁ ^ (t - j) * g j ^ 2) / Real.sqrt (vHat (t + 1) + ε) := by
          have hterm_eq : ∀ j,
              (η₀ / Real.sqrt ((t : ℝ) + 1)) * (1 / (1 - β₁) * (β₁ ^ (t - j) * g j ^ 2)) /
                Real.sqrt (vHat (t + 1) + ε) =
              (η₀ / (Real.sqrt ((t : ℝ) + 1) * (1 - β₁))) *
                ((β₁ ^ (t - j) * g j ^ 2) / Real.sqrt (vHat (t + 1) + ε)) := fun j ↦ by
            field_simp [hst_pos, h1m_ne]
          rw [mul_sum, mul_sum, sum_div, mul_sum]
          exact sum_congr rfl fun j _ ↦ hterm_eq j
      _ ≤ (η₀ / (Real.sqrt ((t : ℝ) + 1) * (1 - β₁))) *
            ((1 / Real.sqrt (1 - β₂)) * ∑ j ∈ range (t + 1), r ^ (t - j) * |g j|) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
            ∑ j ∈ range (t + 1), r ^ (t - j) * (|g j| / Real.sqrt ((t : ℝ) + 1)) := by
          have hL :
              (η₀ / (Real.sqrt ((t : ℝ) + 1) * (1 - β₁))) *
                ((1 / Real.sqrt (1 - β₂)) * ∑ j ∈ range (t + 1), r ^ (t - j) * |g j|) =
              ∑ j ∈ range (t + 1),
                (η₀ / (Real.sqrt ((t : ℝ) + 1) * (1 - β₁))) * (1 / Real.sqrt (1 - β₂)) *
                  (r ^ (t - j) * |g j|) := by
            rw [← mul_assoc, mul_sum]
          have hR :
              (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
                ∑ j ∈ range (t + 1), r ^ (t - j) * (|g j| / Real.sqrt ((t : ℝ) + 1)) =
              ∑ j ∈ range (t + 1),
                (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
                  (r ^ (t - j) * (|g j| / Real.sqrt ((t : ℝ) + 1))) := mul_sum _ _ _
          rw [hL, hR]
          refine sum_congr rfl fun j _ ↦ ?_
          field_simp [hst_pos, h1m_ne, hsq2_ne]
      _ ≤ (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
            ∑ j ∈ range (t + 1), r ^ (t - j) * (|g j| / Real.sqrt ((j : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_nn _)
          rw [div_eq_mul_one_div, div_eq_mul_one_div (|g j|)]
          exact mul_le_mul_of_nonneg_left (hη_le j hj) (abs_nonneg _)
  have hswap : ∑ t ∈ range T, ∑ j ∈ range (t + 1), r ^ (t - j) * (|g j| / Real.sqrt ((j : ℝ) + 1)) ≤
      (1 / (1 - r)) * ∑ j ∈ range T, (|g j| / Real.sqrt ((j : ℝ) + 1)) := by
    let a : ℕ → ℝ := fun j ↦ |g j| / Real.sqrt ((j : ℝ) + 1)
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by positivity
    have h1 : ∀ t ∈ range T, ∑ j ∈ range (t + 1), r ^ (t - j) * a j =
        ∑ j ∈ range T, if j ≤ t then r ^ (t - j) * a j else 0 := fun t ht ↦ by
      have ht' : t < T := Finset.mem_range.mp ht
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    calc ∑ t ∈ range T, ∑ j ∈ range (t + 1), r ^ (t - j) * a j
        = ∑ t ∈ range T, ∑ j ∈ range T, if j ≤ t then r ^ (t - j) * a j else 0 :=
          sum_congr rfl h1
      _ = ∑ j ∈ range T, ∑ t ∈ range T, if j ≤ t then r ^ (t - j) * a j else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ range T, a j * ∑ t ∈ range T, (if j ≤ t then r ^ (t - j) else 0) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      _ ≤ ∑ j ∈ range T, a j * (1 / (1 - r)) := by
          refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn j)
          have hj' : j < T := Finset.mem_range.mp hj
          have hsub : ∑ t ∈ range T, (if j ≤ t then r ^ (t - j) else 0) =
              ∑ k ∈ range (T - j), r ^ k := by
            have hT_eq : T = j + (T - j) := by omega
            nth_rw 1 [hT_eq]
            rw [Finset.sum_range_add]
            have hzero : ∑ t ∈ range j, (if j ≤ t then r ^ (t - j) else 0) = 0 := by
              refine sum_eq_zero fun t ht ↦ ?_
              have : t < j := Finset.mem_range.mp ht
              simp [show ¬ j ≤ t by omega]
            rw [hzero, zero_add]
            refine sum_congr rfl fun k _ ↦ ?_
            simp [show j ≤ j + k by omega]
          rw [hsub]
          have hgeom : (1 - r) * ∑ k ∈ range (T - j), r ^ k = 1 - r ^ (T - j) := by
            induction (T - j) with
            | zero => simp
            | succ m ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
          rw [le_div_iff₀ (by linarith)]
          linarith [pow_nonneg hr_nn (T - j), hgeom]
      _ = (1 / (1 - r)) * ∑ j ∈ range T, a j := by
          rw [← sum_mul, mul_comm]
  have hsqrt_sum : ∑ j ∈ range T, |g j| / Real.sqrt ((j : ℝ) + 1) ≤
      2 * G_max * Real.sqrt (T : ℝ) := by
    have hinv : ∀ j : ℕ, (1 : ℝ) / Real.sqrt ((j : ℝ) + 1) ≤
        2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) := fun j ↦ by
      have hpos1 : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hpos2 : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hdiff : (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
          (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) = 1 := by
        calc (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
              (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ))
            = Real.sqrt ((j : ℝ) + 1) ^ 2 - Real.sqrt (j : ℝ) ^ 2 := by ring
          _ = ((j : ℝ) + 1) - (j : ℝ) := by
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg j)]
          _ = 1 := by ring
      have hsum_le : Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt ((j : ℝ) + 1) := by
        linarith
      rw [div_le_iff₀ hpos1]
      calc (1 : ℝ) = (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
              (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) := hdiff.symm
        _ ≤ (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) * (2 * Real.sqrt ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hpos2)
        _ = 2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) * Real.sqrt ((j : ℝ) + 1) := by
            ring
    calc ∑ j ∈ range T, |g j| / Real.sqrt ((j : ℝ) + 1)
        ≤ ∑ j ∈ range T, G_max * (1 / Real.sqrt ((j : ℝ) + 1)) := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (hg_bd j) (by positivity)
      _ ≤ ∑ j ∈ range T, G_max * (2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ))) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hinv j) hG
      _ = 2 * G_max * ∑ j ∈ range T, (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ = 2 * G_max * (Real.sqrt (T : ℝ) - Real.sqrt (0 : ℝ)) := by
          congr 1
          have htele : ∀ n : ℕ, ∑ j ∈ range n,
              (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) =
              Real.sqrt (n : ℝ) - Real.sqrt (0 : ℝ) := fun n ↦ by
            induction n with
            | zero => simp
            | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
          exact htele T
      _ = 2 * G_max * Real.sqrt (T : ℝ) := by simp
  calc ∑ t ∈ range T, (η₀ / Real.sqrt ((t : ℝ) + 1)) * m_it (t + 1) ^ 2 /
          Real.sqrt (vHat (t + 1) + ε)
      ≤ ∑ t ∈ range T, (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
          ∑ j ∈ range (t + 1), r ^ (t - j) * (|g j| / Real.sqrt ((j : ℝ) + 1)) :=
        sum_le_sum fun t _ ↦ hterm_step t
    _ = (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
          ∑ t ∈ range T, ∑ j ∈ range (t + 1),
            r ^ (t - j) * (|g j| / Real.sqrt ((j : ℝ) + 1)) := by rw [← mul_sum]
    _ ≤ (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
          ((1 / (1 - r)) * ∑ j ∈ range T, (|g j| / Real.sqrt ((j : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hswap (by positivity)
    _ ≤ (η₀ / ((1 - β₁) * Real.sqrt (1 - β₂))) *
          ((1 / (1 - r)) * (2 * G_max * Real.sqrt (T : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_sum (by positivity))
          (by positivity)
    _ = (2 * η₀ * G_max * Real.sqrt (T : ℝ)) /
          ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) := by
        dsimp [r]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- **AMSGrad online convex regret bound (`8.15`).**
On a hypercube `[-D, D]^d`, coordinate-wise AMSGrad with decaying momentum `β₁ₜ = β₁ * lam ^ t`
(`0 ≤ β₁ < 1`, `0 ≤ lam < 1`), EMA factor `0 < β₂ < 1` satisfying `β₁² < β₂`, stabilizer `ε > 0`,
and diminishing step sizes `η t = η₀ / √(t + 1)` achieves data-dependent online convex regret
`O(d √T)`:
`∑_{t < T} (f t (x t) - f t u) ≤ (2 D² √T / (η₀ (1 - β₁))) ∑ i, √(vHat T i + ε) + ...`
(`[reddi2018]`).

This differs from [reddi2018] Theorem 4 by specializing to the `[-D, D]^d` box with explicit
stabilizer `ε > 0` and avoiding the extra `√(1 + log T)` factor via the elementary telescoping sum
`∑_{j < T} |g_j| / √(j + 1) ≤ 2 G_max √T`. -/
@[main_result,
  cite reddi2018 "Theorem 4, AMSGrad online convex regret bound" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent)
    (mode := regret)
    (rate := "O(d √T) online convex regret on [-D, D]^d")]
theorem amsgrad_convex_regret_le {d : ℕ}
    {f : ℕ → (Fin d → ℝ) → ℝ} {g : ℕ → (Fin d → ℝ) → Fin d → ℝ}
    {β₁ lam β₂ ε D G_max η₀ : ℝ}
    (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1) (hβ_ratio : β₁ ^ 2 < β₂) (hε : 0 < ε)
    (hD : 0 ≤ D) (hG : 0 ≤ G_max) (hη : 0 < η₀)
    (hconv : ∀ t x y, (∀ i, |x i| ≤ D) → (∀ i, |y i| ≤ D) →
      f t y ≥ f t x + ∑ i : Fin d, g t x i * (y i - x i))
    (hg_bd : ∀ t x, (∀ i, |x i| ≤ D) → ∀ i, |g t x i| ≤ G_max)
    (x₀ u : Fin d → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ D) (hu : ∀ i, |u i| ≤ D)
    (T : ℕ) (hT : 1 ≤ T) :
    let η : ℕ → ℝ := fun t ↦ η₀ / Real.sqrt ((t : ℝ) + 1)
    let state := amsgradBoxIter β₁ lam β₂ ε D η g x₀
    ∑ t ∈ range T, (f t (state t).1 - f t u) ≤
      (2 * D ^ 2 * Real.sqrt (T : ℝ) / (η₀ * (1 - β₁))) *
        ∑ i : Fin d, Real.sqrt ((state T).2.2.2 i + ε) +
      (d : ℝ) * (η₀ * G_max * Real.sqrt (T : ℝ) /
        ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) +
        2 * D * G_max * β₁ / ((1 - β₁) * (1 - lam))) := by
  dsimp only
  let η : ℕ → ℝ := fun t ↦ η₀ / Real.sqrt ((t : ℝ) + 1)
  let state := amsgradBoxIter β₁ lam β₂ ε D η g x₀
  let x : ℕ → Fin d → ℝ := fun t ↦ (state t).1
  let m_it : ℕ → Fin d → ℝ := fun t ↦ (state t).2.1
  let v : ℕ → Fin d → ℝ := fun t ↦ (state t).2.2.1
  let vHat : ℕ → Fin d → ℝ := fun t ↦ (state t).2.2.2
  have hη_pos : ∀ t, 0 < η t := fun t ↦ div_pos hη (Real.sqrt_pos.mpr (by positivity))
  have hx_bd : ∀ t i, |x t i| ≤ D := fun t ↦ by
    induction t with
    | zero => exact hx₀
    | succ k _ =>
      intro i
      exact (adam_clamp_box_nonexpansive hD (hu i)).1
  have hv_nn : ∀ t i, 0 ≤ v t i := fun t i ↦ by
    induction t with
    | zero => change (0 : ℝ) ≤ (0 : Fin d → ℝ) i; exact le_rfl
    | succ k ih =>
      change 0 ≤ β₂ * v k i + (1 - β₂) * g k (x k) i ^ 2
      exact add_nonneg (mul_nonneg hβ2_pos.le ih) (mul_nonneg (by linarith) (sq_nonneg _))
  have hv_le_vHat : ∀ t i, v t i ≤ vHat t i := fun t i ↦ by
    cases t with
    | zero => change (0 : Fin d → ℝ) i ≤ (0 : Fin d → ℝ) i; exact le_rfl
    | succ k =>
      change v (k + 1) i ≤ max (vHat k i) (v (k + 1) i)
      exact le_max_right _ _
  have hvHat_nn : ∀ t i, 0 ≤ vHat t i := fun t i ↦ (hv_nn t i).trans (hv_le_vHat t i)
  have hvHat_mono : ∀ t i, vHat t i ≤ vHat (t + 1) i := fun t i ↦ by
    change vHat t i ≤ max (vHat t i) _
    exact le_max_left _ _
  have hm_bd : ∀ t i, |m_it t i| ≤ G_max := fun t i ↦ by
    induction t with
    | zero => change |(0 : Fin d → ℝ) i| ≤ G_max; simpa using hG
    | succ k ih =>
      let β₁k := β₁ * lam ^ k
      have hpow0 : 0 ≤ lam ^ k := pow_nonneg hlam0 k
      have hpow1 : lam ^ k ≤ 1 := pow_le_one₀ hlam0 hlam1.le
      have hβk0 : 0 ≤ β₁k := mul_nonneg hβ1_nn hpow0
      have hβk1 : β₁k ≤ 1 := by nlinarith
      change |β₁k * m_it k i + (1 - β₁k) * g k (x k) i| ≤ G_max
      calc |β₁k * m_it k i + (1 - β₁k) * g k (x k) i|
          ≤ |β₁k * m_it k i| + |(1 - β₁k) * g k (x k) i| := abs_add_le _ _
        _ = β₁k * |m_it k i| + (1 - β₁k) * |g k (x k) i| := by
            rw [abs_mul β₁k, abs_mul (1 - β₁k), abs_of_nonneg hβk0,
              abs_of_nonneg (sub_nonneg.mpr (hβk1))]
        _ ≤ β₁k * G_max + (1 - β₁k) * G_max :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβk0)
              (mul_le_mul_of_nonneg_left (hg_bd k (x k) (hx_bd k) i) (by linarith))
        _ = G_max := by ring
  have hcoord : ∀ i : Fin d,
      ∑ t ∈ range T, g t (x t) i * (x t i - u i) ≤
        (2 * D ^ 2 * Real.sqrt (T : ℝ) / (η₀ * (1 - β₁))) *
          Real.sqrt (vHat T i + ε) +
        (η₀ * G_max * Real.sqrt (T : ℝ) /
          ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) +
          2 * D * G_max * β₁ / ((1 - β₁) * (1 - lam))) := fun i ↦ by
    have hstep_coord : ∀ t,
        g t (x t) i * (x t i - u i) ≤
          (Real.sqrt (vHat (t + 1) i + ε) / (2 * η t) / (1 - β₁ * lam ^ t)) *
              ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
            (1 / (2 * (1 - β₁))) *
              ((η t * m_it (t + 1) i ^ 2) / Real.sqrt (vHat (t + 1) i + ε)) +
            2 * D * G_max * (β₁ / (1 - β₁)) * lam ^ t := fun t ↦ by
      let β₁t := β₁ * lam ^ t
      have hpow0 : 0 ≤ lam ^ t := pow_nonneg hlam0 t
      have hpow1 : lam ^ t ≤ 1 := pow_le_one₀ hlam0 hlam1.le
      have h1m_pos : 0 < 1 - β₁t := by nlinarith
      have h1m_ge : 1 - β₁ ≤ 1 - β₁t := by nlinarith
      let w : ℝ := Real.sqrt (vHat (t + 1) i + ε)
      have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith [hvHat_nn (t + 1) i])
      have hproj := (adam_clamp_box_nonexpansive hD (hu i)
        (y := x t i - η t * m_it (t + 1) i / w)).2
      have hx1 : (x (t + 1) i - u i) ^ 2 ≤ (x t i - u i - η t * m_it (t + 1) i / w) ^ 2 := by
        calc (x (t + 1) i - u i) ^ 2
            = (max (-D) (min D (x t i - η t * m_it (t + 1) i / w)) - u i) ^ 2 := rfl
          _ ≤ (x t i - η t * m_it (t + 1) i / w - u i) ^ 2 := hproj
          _ = (x t i - u i - η t * m_it (t + 1) i / w) ^ 2 := by ring_nf
      have hexp : 2 * (η t / w) * (m_it (t + 1) i * (x t i - u i)) ≤
          ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
            (η t / w) ^ 2 * m_it (t + 1) i ^ 2 := by
        have hsq : (x t i - u i - η t * m_it (t + 1) i / w) ^ 2 =
            (x t i - u i) ^ 2 - 2 * (η t / w) * (m_it (t + 1) i * (x t i - u i)) +
              (η t / w) ^ 2 * m_it (t + 1) i ^ 2 := by ring
        linarith
      have hdiv_hw : m_it (t + 1) i * (x t i - u i) ≤
          (w / (2 * η t)) * ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
            (η t * m_it (t + 1) i ^ 2) / (2 * w) := by
        have h1 : 0 < 2 * (η t / w) := mul_pos two_pos (div_pos (hη_pos t) hw_pos)
        calc m_it (t + 1) i * (x t i - u i)
            = ((2 * (η t / w)) * (m_it (t + 1) i * (x t i - u i))) / (2 * (η t / w)) := by
              field_simp [(hη_pos t).ne', hw_pos.ne']
          _ ≤ (((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
                (η t / w) ^ 2 * m_it (t + 1) i ^ 2) / (2 * (η t / w)) :=
              div_le_div_of_nonneg_right hexp h1.le
          _ = (w / (2 * η t)) * ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
                (η t * m_it (t + 1) i ^ 2) / (2 * w) := by
              field_simp [(hη_pos t).ne', hw_pos.ne']
      have hm_eq : m_it (t + 1) i = β₁t * m_it t i + (1 - β₁t) * g t (x t) i := rfl
      have hg_split : g t (x t) i * (x t i - u i) =
          (m_it (t + 1) i * (x t i - u i)) / (1 - β₁t) -
            (β₁t / (1 - β₁t)) * (m_it t i * (x t i - u i)) := by
        rw [hm_eq]; field_simp [h1m_pos.ne']
        ring
      have hsec_le : (η t * m_it (t + 1) i ^ 2) / (2 * w) / (1 - β₁t) ≤
          (1 / (2 * (1 - β₁))) * ((η t * m_it (t + 1) i ^ 2) / w) := by
        have h1 : (η t * m_it (t + 1) i ^ 2) / (2 * w) / (1 - β₁t) =
            (1 / (2 * (1 - β₁t))) * ((η t * m_it (t + 1) i ^ 2) / w) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))
          (div_nonneg (mul_nonneg (hη_pos t).le (sq_nonneg _)) hw_pos.le)
      have hmom_bd : -(β₁t / (1 - β₁t)) * (m_it t i * (x t i - u i)) ≤
          2 * D * G_max * (β₁ / (1 - β₁)) * lam ^ t := by
        have hx_u : |x t i - u i| ≤ 2 * D := by
          calc |x t i - u i| ≤ |x t i| + |u i| := abs_sub _ _
            _ ≤ D + D := add_le_add (hx_bd t i) (hu i)
            _ = 2 * D := by ring
        have hprod : -(m_it t i * (x t i - u i)) ≤ 2 * D * G_max := by
          calc -(m_it t i * (x t i - u i)) ≤ |m_it t i * (x t i - u i)| := neg_le_abs _
            _ = |m_it t i| * |x t i - u i| := abs_mul _ _
            _ ≤ G_max * (2 * D) := mul_le_mul (hm_bd t i) hx_u (abs_nonneg _) hG
            _ = 2 * D * G_max := by ring
        have hratio : β₁t / (1 - β₁t) ≤ (β₁ / (1 - β₁)) * lam ^ t := by
          dsimp [β₁t]
          calc (β₁ * lam ^ t) / (1 - β₁ * lam ^ t)
              ≤ (β₁ * lam ^ t) / (1 - β₁) :=
                div_le_div_of_nonneg_left (mul_nonneg hβ1_nn hpow0) (by linarith) h1m_ge
            _ = (β₁ / (1 - β₁)) * lam ^ t := by ring
        calc -(β₁t / (1 - β₁t)) * (m_it t i * (x t i - u i))
            = (β₁t / (1 - β₁t)) * (-(m_it t i * (x t i - u i))) := by ring
          _ ≤ (β₁t / (1 - β₁t)) * (2 * D * G_max) :=
              mul_le_mul_of_nonneg_left hprod (div_nonneg (mul_nonneg hβ1_nn hpow0) h1m_pos.le)
          _ ≤ ((β₁ / (1 - β₁)) * lam ^ t) * (2 * D * G_max) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = 2 * D * G_max * (β₁ / (1 - β₁)) * lam ^ t := by ring
      have hdiv_1m := div_le_div_of_nonneg_right hdiv_hw h1m_pos.le
      have hlin_eq : (w / (2 * η t) * ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
            η t * m_it (t + 1) i ^ 2 / (2 * w)) / (1 - β₁t) =
          (w / (2 * η t) / (1 - β₁t)) * ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
            (η t * m_it (t + 1) i ^ 2) / (2 * w) / (1 - β₁t) := by ring
      linarith [hg_split, hdiv_1m, hlin_eq, hsec_le, hmom_bd]
    have htele : ∑ t ∈ range T, (Real.sqrt (vHat (t + 1) i + ε) / (2 * η t) / (1 - β₁ * lam ^ t)) *
          ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) ≤
        (2 * D ^ 2 * Real.sqrt (T : ℝ) / (η₀ * (1 - β₁))) * Real.sqrt (vHat T i + ε) := by
      let a : ℕ → ℝ := fun t ↦ Real.sqrt (vHat (t + 1) i + ε) / (2 * η t)
      have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by dsimp [a]; positivity
      have ha_mono : ∀ t, a t ≤ a (t + 1) := fun t ↦ by
        dsimp [a, η]
        have hv : vHat (t + 1) i ≤ vHat (t + 2) i := hvHat_mono (t + 1) i
        have hsqv : Real.sqrt (vHat (t + 1) i + ε) ≤ Real.sqrt (vHat (t + 2) i + ε) :=
          Real.sqrt_le_sqrt (by linarith)
        have hsqt : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt (((t + 1 : ℕ) : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        calc Real.sqrt (vHat (t + 1) i + ε) / (2 * (η₀ / Real.sqrt ((t : ℝ) + 1)))
            = Real.sqrt (vHat (t + 1) i + ε) * Real.sqrt ((t : ℝ) + 1) / (2 * η₀) := by
              simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
          _ ≤ Real.sqrt (vHat (t + 2) i + ε) * Real.sqrt (((t + 1 : ℕ) : ℝ) + 1) / (2 * η₀) :=
              div_le_div_of_nonneg_right
                (mul_le_mul hsqv hsqt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
          _ = Real.sqrt (vHat (t + 2) i + ε) / (2 * (η₀ / Real.sqrt (((t + 1 : ℕ) : ℝ) + 1))) := by
              simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      have hΔ_bd : ∀ t, (x t i - u i) ^ 2 ≤ 4 * D ^ 2 := fun t ↦ by
        have hx_u : |x t i - u i| ≤ 2 * D := by
          calc |x t i - u i| ≤ |x t i| + |u i| := abs_sub _ _
            _ ≤ D + D := add_le_add (hx_bd t i) (hu i)
            _ = 2 * D := by ring
        calc (x t i - u i) ^ 2 = |x t i - u i| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx_u 2
          _ = 4 * D ^ 2 := by ring
      have hab := amsgrad_nonmono_abel_le (show 0 ≤ 4 * D ^ 2 by positivity)
        hβ1_nn hβ1_lt hlam0 hlam1 ha_nn ha_mono (fun _ ↦ sq_nonneg _) hΔ_bd hT
      have haT_eq : a (T - 1) =
          Real.sqrt (vHat T i + ε) * Real.sqrt (T : ℝ) / (2 * η₀) := by
        dsimp [a, η]
        have hT_sub : (T - 1) + 1 = T := Nat.sub_add_cancel hT
        have hT_real : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by exact_mod_cast hT_sub
        rw [hT_sub, hT_real]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      calc ∑ t ∈ range T, (Real.sqrt (vHat (t + 1) i + ε) / (2 * η t) / (1 - β₁ * lam ^ t)) *
            ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2)
          ≤ (4 * D ^ 2 / (1 - β₁)) * a (T - 1) := hab
        _ = (2 * D ^ 2 * Real.sqrt (T : ℝ) / (η₀ * (1 - β₁))) * Real.sqrt (vHat T i + ε) := by
            rw [haT_eq]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hsec : ∑ t ∈ range T, (1 / (2 * (1 - β₁))) *
          ((η t * m_it (t + 1) i ^ 2) / Real.sqrt (vHat (t + 1) i + ε)) ≤
        η₀ * G_max * Real.sqrt (T : ℝ) /
          ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) := by
      have hm0i : m_it 0 i = 0 := rfl
      have hv0i : v 0 i = 0 := rfl
      have hvH0i : vHat 0 i = 0 := rfl
      have h2 := amsgrad_second_moment_sum_le hβ1_nn hβ1_lt hlam0 hlam1 hβ2_pos hβ2_lt hβ_ratio hε
        hG hη (m_it := fun t ↦ m_it t i) (v := fun t ↦ v t i) (vHat := fun t ↦ vHat t i)
        (g := fun t ↦ g t (x t) i) hm0i hv0i hvH0i
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun k ↦ hg_bd k (x k) (hx_bd k) i) T
      calc ∑ t ∈ range T, (1 / (2 * (1 - β₁))) *
            ((η t * m_it (t + 1) i ^ 2) / Real.sqrt (vHat (t + 1) i + ε))
          = (1 / (2 * (1 - β₁))) * ∑ t ∈ range T,
              (η₀ / Real.sqrt ((t : ℝ) + 1)) * m_it (t + 1) i ^ 2 /
                Real.sqrt (vHat (t + 1) i + ε) := by rw [mul_sum]
        _ ≤ (1 / (2 * (1 - β₁))) * ((2 * η₀ * G_max * Real.sqrt (T : ℝ)) /
              ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = η₀ * G_max * Real.sqrt (T : ℝ) /
              ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) := by
            have h1 : 1 - β₁ ≠ 0 := by linarith
            have h2 : Real.sqrt (1 - β₂) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            have h3 : 1 - β₁ / Real.sqrt β₂ ≠ 0 := by
              intro h
              have hsq : (β₁ / Real.sqrt β₂) ^ 2 = 1 ^ 2 := by rw [sub_eq_zero.mp h]
              rw [div_pow, Real.sq_sqrt hβ2_pos.le, one_pow,
                div_eq_one_iff_eq hβ2_pos.ne'] at hsq
              linarith [hβ_ratio]
            field_simp [h1, h2, h3]
    have hmom_sum : ∑ t ∈ range T, 2 * D * G_max * (β₁ / (1 - β₁)) * lam ^ t ≤
        2 * D * G_max * β₁ / ((1 - β₁) * (1 - lam)) := by
      have hgeom_all : ∀ n, (1 - lam) * ∑ t ∈ range n, lam ^ t = 1 - lam ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
      have hgeom := hgeom_all T
      have hlam_sum : ∑ t ∈ range T, lam ^ t ≤ 1 / (1 - lam) := by
        rw [le_div_iff₀ (by linarith)]
        linarith [pow_nonneg hlam0 T, hgeom]
      calc ∑ t ∈ range T, 2 * D * G_max * (β₁ / (1 - β₁)) * lam ^ t
          = (2 * D * G_max * (β₁ / (1 - β₁))) * ∑ t ∈ range T, lam ^ t := by rw [mul_sum]
        _ ≤ (2 * D * G_max * (β₁ / (1 - β₁))) * (1 / (1 - lam)) :=
            mul_le_mul_of_nonneg_left hlam_sum (by positivity)
        _ = 2 * D * G_max * β₁ / ((1 - β₁) * (1 - lam)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
    calc ∑ t ∈ range T, g t (x t) i * (x t i - u i)
        ≤ ∑ t ∈ range T, ((Real.sqrt (vHat (t + 1) i + ε) / (2 * η t) / (1 - β₁ * lam ^ t)) *
              ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2) +
            (1 / (2 * (1 - β₁))) *
              ((η t * m_it (t + 1) i ^ 2) / Real.sqrt (vHat (t + 1) i + ε)) +
            2 * D * G_max * (β₁ / (1 - β₁)) * lam ^ t) :=
          sum_le_sum fun t _ ↦ hstep_coord t
      _ = (∑ t ∈ range T, (Real.sqrt (vHat (t + 1) i + ε) / (2 * η t) / (1 - β₁ * lam ^ t)) *
              ((x t i - u i) ^ 2 - (x (t + 1) i - u i) ^ 2)) +
            (∑ t ∈ range T, (1 / (2 * (1 - β₁))) *
              ((η t * m_it (t + 1) i ^ 2) / Real.sqrt (vHat (t + 1) i + ε))) +
            ∑ t ∈ range T, 2 * D * G_max * (β₁ / (1 - β₁)) * lam ^ t := by
          simp only [sum_add_distrib]
      _ ≤ (2 * D ^ 2 * Real.sqrt (T : ℝ) / (η₀ * (1 - β₁))) * Real.sqrt (vHat T i + ε) +
            (η₀ * G_max * Real.sqrt (T : ℝ) /
              ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) +
              2 * D * G_max * β₁ / ((1 - β₁) * (1 - lam))) := by
          linarith [htele, hsec, hmom_sum]
  have hconv_sum : ∑ t ∈ range T, (f t (x t) - f t u) ≤
      ∑ i : Fin d, ∑ t ∈ range T, g t (x t) i * (x t i - u i) := by
    calc ∑ t ∈ range T, (f t (x t) - f t u)
        ≤ ∑ t ∈ range T, ∑ i : Fin d, g t (x t) i * (x t i - u i) := by
          refine sum_le_sum fun t _ ↦ ?_
          have hc := hconv t (x t) u (hx_bd t) hu
          have heq : ∑ i : Fin d, g t (x t) i * (u i - x t i) =
              -∑ i : Fin d, g t (x t) i * (x t i - u i) := by
            rw [← sum_neg_distrib]
            refine sum_congr rfl fun i _ ↦ by ring
          linarith [hc, heq]
      _ = ∑ i : Fin d, ∑ t ∈ range T, g t (x t) i * (x t i - u i) := Finset.sum_comm
  calc ∑ t ∈ range T, (f t (x t) - f t u)
      ≤ ∑ i : Fin d, ((2 * D ^ 2 * Real.sqrt (T : ℝ) / (η₀ * (1 - β₁))) *
          Real.sqrt (vHat T i + ε) +
          (η₀ * G_max * Real.sqrt (T : ℝ) /
            ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) +
            2 * D * G_max * β₁ / ((1 - β₁) * (1 - lam)))) :=
        hconv_sum.trans (sum_le_sum fun i _ ↦ hcoord i)
    _ = (2 * D ^ 2 * Real.sqrt (T : ℝ) / (η₀ * (1 - β₁))) *
          ∑ i : Fin d, Real.sqrt (vHat T i + ε) +
        (d : ℝ) * (η₀ * G_max * Real.sqrt (T : ℝ) /
          ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) +
          2 * D * G_max * β₁ / ((1 - β₁) * (1 - lam))) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul, ← mul_add]

end AMSGradRegret

section AdamNonconvex

/-- Coordinate-wise Adam recursion on `Fin d → ℝ` (unbiased-horizon form with stabilizer `ε > 0`):
`m (t + 1) ω i = β₁ * m t ω i + (1 - β₁) * G t ω i`,
`v (t + 1) ω i = β₂ * v t ω i + (1 - β₂) * G t ω i ^ 2`,
`x (t + 1) ω i = x t ω i - η * m (t + 1) ω i / √(v (t + 1) ω i + ε)`. -/
def adamIter {d : ℕ} {Ω : Type*} (η β₁ β₂ ε v₀ : ℝ)
    (G : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (x₀ : Fin d → ℝ) :
    ℕ → Ω → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
  fun t ω ↦ Nat.rec (x₀, 0, fun _ ↦ v₀) (fun k prev ↦
    let g := G k prev.1 ω
    let mnext : Fin d → ℝ := fun i ↦ β₁ * prev.2.1 i + (1 - β₁) * g i
    let vnext : Fin d → ℝ := fun i ↦ β₂ * prev.2.2 i + (1 - β₂) * g i ^ 2
    let xnext : Fin d → ℝ := fun i ↦ prev.1 i - η * mnext i / Real.sqrt (vnext i + ε)
    (xnext, mnext, vnext)) t

private lemma adam_coord_step_algebra
    {L η β₁ β₂ ε G_max V_max x0 x1 m0 m1 v0 v1 z0 z1 gx gz g ξ : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1)
    (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1) (hε : 0 < ε) (hG : 0 ≤ G_max)
    (hV_pos : 0 < V_max) (hG2_V : G_max ^ 2 ≤ V_max)
    (hg_def : g = gx + ξ)
    (hx_eq : x1 = x0 - η * m1 / Real.sqrt (v1 + ε))
    (hm_eq : m1 = β₁ * m0 + (1 - β₁) * g)
    (hv_eq : v1 = β₂ * v0 + (1 - β₂) * g ^ 2)
    (hz0_eq : z0 = x0 - (η * β₁ / (1 - β₁)) * m0 / Real.sqrt (v0 + ε))
    (hz1_eq : z1 = x1 - (η * β₁ / (1 - β₁)) * m1 / Real.sqrt (v1 + ε))
    (hv0_nn : 0 ≤ v0) (hv1_nn : 0 ≤ v1) (hv0_le : v0 ≤ V_max)
    (hg_abs : |g| ≤ G_max) (hm0_abs : |m0| ≤ G_max)
    (hgrad_zx : |gz - gx| ≤ L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) :
    let C_var : ℝ :=
      L * η * G_max ^ 2 / ε +
      L * η * (β₁ / (1 - β₁)) ^ 2 * G_max ^ 2 * (1 - β₂) ^ 2 * V_max ^ 2 / (4 * ε ^ 3) +
      (L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) *
        (G_max / Real.sqrt ε + (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))
    let C_ema : ℝ :=
      (1 - β₂) ^ 2 * G_max ^ 6 / (ε ^ 2 * Real.sqrt ε) +
      (β₁ / (1 - β₁)) ^ 2 * (1 - β₂) ^ 2 * G_max ^ 2 * V_max ^ 2 / (4 * ε ^ 2 * Real.sqrt ε)
    gz * (z1 - z0) + (L / 2) * (z1 - z0) ^ 2 ≤
      -(η / 2) * (gx ^ 2 / Real.sqrt (β₂ * v0 + ε)) -
        η * (gx / Real.sqrt (β₂ * v0 + ε) * ξ) + η * (C_var + C_ema) := by
  intro C_var C_ema
  let w : ℝ := (Real.sqrt (β₂ * v0 + ε))⁻¹
  let w' : ℝ := (Real.sqrt (v1 + ε))⁻¹
  let w₀ : ℝ := (Real.sqrt (v0 + ε))⁻¹
  have hbv : 0 ≤ β₂ * v0 := mul_nonneg hβ2_pos.le hv0_nn
  have hA : 0 < β₂ * v0 + ε := by linarith
  have hv1_eq : v1 + ε = (β₂ * v0 + ε) + (1 - β₂) * g ^ 2 := by rw [hv_eq]; ring
  have hAB : β₂ * v0 + ε ≤ v1 + ε := by
    rw [hv1_eq]; linarith [mul_nonneg (sub_nonneg.mpr hβ2_lt.le) (sq_nonneg g)]
  have hA0 : β₂ * v0 + ε ≤ v0 + ε := by
    linarith [mul_le_of_le_one_left hv0_nn hβ2_lt.le]
  have hw_pos : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr hA)
  have hw'_pos : 0 < w' := inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB))
  have hw0_pos : 0 < w₀ := inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hA0))
  have hw_le_eps : w ≤ (Real.sqrt ε)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith))
  have hw0_le_w : w₀ ≤ w := inv_anti₀ (Real.sqrt_pos.mpr hA) (Real.sqrt_le_sqrt hA0)
  have hz1 : z1 - z0 = -η * g / Real.sqrt (v1 + ε) -
      (η * β₁ / (1 - β₁)) * m0 * (w' - w₀) := by
    have hne : 1 - β₁ ≠ 0 := by linarith
    rw [hz1_eq, hz0_eq, hx_eq, hm_eq]
    dsimp [w', w₀]
    field_simp [hne]; ring
  have hv_diff : |v1 - v0| ≤ (1 - β₂) * V_max := by
    have hv_diff_eq : v1 - v0 = (1 - β₂) * (g ^ 2 - v0) := by rw [hv_eq]; ring
    have hG2 : g ^ 2 ≤ V_max := by
      calc g ^ 2 = |g| ^ 2 := (sq_abs _).symm
        _ ≤ G_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg_abs 2
        _ ≤ V_max := hG2_V
    have hsub : |g ^ 2 - v0| ≤ V_max := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg g]
    rw [hv_diff_eq, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hsub (by linarith)
  have hdw_bd : |w' - w₀| ≤ ((1 - β₂) * V_max / (2 * ε)) * w := by
    have hs_p : 0 < Real.sqrt (v1 + ε) := Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB)
    have hs_0 : 0 < Real.sqrt (v0 + ε) := Real.sqrt_pos.mpr (lt_of_lt_of_le hA hA0)
    have h_id : |w' - w₀| =
        |v0 - v1| / (Real.sqrt (v1 + ε) * Real.sqrt (v0 + ε) *
          (Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε))) := by
      have hnum : (Real.sqrt (v0 + ε) - Real.sqrt (v1 + ε)) *
          (Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε)) = v0 - v1 := by
        calc _ = Real.sqrt (v0 + ε) ^ 2 - Real.sqrt (v1 + ε) ^ 2 := by ring
          _ = (v0 + ε) - (v1 + ε) := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
          _ = _ := by ring
      have hfrac : w' - w₀ = (v0 - v1) /
          (Real.sqrt (v1 + ε) * Real.sqrt (v0 + ε) *
            (Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε))) := by
        dsimp [w', w₀]
        rw [← hnum]
        field_simp [hs_p.ne', hs_0.ne',
          (show Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε) ≠ 0 by positivity)]
      rw [hfrac, abs_div, abs_of_pos (mul_pos (mul_pos hs_p hs_0) (add_pos hs_p hs_0))]
    have hs_p_lb : Real.sqrt ε ≤ Real.sqrt (v1 + ε) := Real.sqrt_le_sqrt (by linarith)
    have hs_sum_lb : 2 * Real.sqrt ε ≤ Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε) := by
      have hs_0_lb : Real.sqrt ε ≤ Real.sqrt (v0 + ε) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hden_lb : Real.sqrt ε * (2 * Real.sqrt ε) ≤
        Real.sqrt (v1 + ε) * (Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε)) :=
      mul_le_mul hs_p_lb hs_sum_lb (by positivity) (by positivity)
    have hden_eq : Real.sqrt ε * (2 * Real.sqrt ε) = 2 * ε := by
      calc Real.sqrt ε * (2 * Real.sqrt ε) = 2 * (Real.sqrt ε * Real.sqrt ε) := by ring
        _ = 2 * ε := by rw [Real.mul_self_sqrt hε.le]
    rw [h_id]
    calc |v0 - v1| / (Real.sqrt (v1 + ε) * Real.sqrt (v0 + ε) *
            (Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε)))
        = (|v1 - v0| / (Real.sqrt (v1 + ε) *
            (Real.sqrt (v1 + ε) + Real.sqrt (v0 + ε)))) * w₀ := by
          rw [abs_sub_comm]; dsimp [w₀]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ ((1 - β₂) * V_max / (2 * ε)) * w := by
          refine mul_le_mul ?_ hw0_le_w hw0_pos.le (by positivity)
          exact div_le_div₀ (by positivity) hv_diff (by positivity) (hden_eq ▸ hden_lb)
  have hstep_abs : |z1 - z0| ≤ η * (G_max / Real.sqrt ε +
      (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε)) := by
    have hterm1 : |-η * g / Real.sqrt (v1 + ε)| ≤ η * (G_max / Real.sqrt ε) := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB)), abs_mul, abs_neg,
        abs_of_pos hη]
      calc η * |g| / Real.sqrt (v1 + ε) ≤ η * G_max / Real.sqrt ε :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hg_abs hη.le)
              (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith))
        _ = η * (G_max / Real.sqrt ε) := by ring
    have hterm2 : |(η * β₁ / (1 - β₁)) * m0 * (w' - w₀)| ≤
        η * ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η * β₁ / (1 - β₁))]
      have hdw_eps : |w' - w₀| ≤ ((1 - β₂) * V_max / (2 * ε)) * (Real.sqrt ε)⁻¹ :=
        hdw_bd.trans (mul_le_mul_of_nonneg_left hw_le_eps (by positivity))
      calc (η * β₁ / (1 - β₁)) * |m0| * |w' - w₀|
          ≤ (η * β₁ / (1 - β₁)) * G_max * (((1 - β₂) * V_max / (2 * ε)) * (Real.sqrt ε)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm0_abs (by positivity)) hdw_eps
              (abs_nonneg _) (by positivity)
        _ = η * ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε)) := by
            rw [div_eq_mul_inv]; ring
    rw [hz1]
    calc |-η * g / Real.sqrt (v1 + ε) - (η * β₁ / (1 - β₁)) * m0 * (w' - w₀)|
        ≤ |-η * g / Real.sqrt (v1 + ε)| + |(η * β₁ / (1 - β₁)) * m0 * (w' - w₀)| := abs_sub _ _
      _ ≤ η * (G_max / Real.sqrt ε) +
            η * ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε)) :=
          add_le_add hterm1 hterm2
      _ = _ := by ring
  have hquad_bd : (L / 2) * (z1 - z0) ^ 2 ≤ η * (L * η * G_max ^ 2 / ε +
      L * η * (β₁ / (1 - β₁)) ^ 2 * G_max ^ 2 * (1 - β₂) ^ 2 * V_max ^ 2 / (4 * ε ^ 3)) := by
    have h1 : (z1 - z0) ^ 2 ≤ 2 * ((η * (G_max / Real.sqrt ε)) ^ 2 +
        (η * ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))) ^ 2) := by
      have hsq : (z1 - z0) ^ 2 = |z1 - z0| ^ 2 := (sq_abs _).symm
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hstep_abs 2
      rw [← hsq] at h2
      nlinarith [sq_nonneg (η * (G_max / Real.sqrt ε) -
        η * ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε)))]
    have hsq1 : (G_max / Real.sqrt ε) ^ 2 = G_max ^ 2 / ε := by
      rw [div_pow, Real.sq_sqrt hε.le]
    have hsq2 : ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε)) ^ 2 =
        (β₁ / (1 - β₁)) ^ 2 * G_max ^ 2 * (1 - β₂) ^ 2 * V_max ^ 2 / (4 * ε ^ 3) := by
      rw [div_pow]; simp only [mul_pow, Real.sq_sqrt hε.le]; ring
    calc (L / 2) * (z1 - z0) ^ 2
        ≤ (L / 2) * (2 * ((η * (G_max / Real.sqrt ε)) ^ 2 +
            (η * ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η * (L * η * (G_max / Real.sqrt ε) ^ 2 +
            L * η * ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε)) ^ 2) := by
          ring
      _ = _ := by rw [hsq1, hsq2]; ring
  have hcross_zx : (gz - gx) * (z1 - z0) ≤ η * ((L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) *
      (G_max / Real.sqrt ε +
        (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))) := by
    calc (gz - gx) * (z1 - z0) ≤ |(gz - gx) * (z1 - z0)| := le_abs_self _
      _ = |gz - gx| * |z1 - z0| := abs_mul _ _
      _ ≤ (L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) * (η * (G_max / Real.sqrt ε +
            (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))) :=
          mul_le_mul hgrad_zx hstep_abs (abs_nonneg _) (by positivity)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring
  have hbias_diff : 0 ≤ w - w' ∧ w - w' ≤ ((1 - β₂) * G_max ^ 2 / ε) * w := by
    have hw_ge : w' ≤ w := inv_anti₀ (Real.sqrt_pos.mpr hA) (Real.sqrt_le_sqrt hAB)
    refine ⟨sub_nonneg.mpr hw_ge, ?_⟩
    have hr_nn : 0 ≤ Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε) := by positivity
    have hr_le1 : Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB))).mpr (Real.sqrt_le_sqrt hAB)
    have h1mr : 1 - Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε) ≤
        1 - (β₂ * v0 + ε) / (v1 + ε) := by
      have hsq : (β₂ * v0 + ε) / (v1 + ε) ≤
          Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε) := by
        have hq : (Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε)) ^ 2 =
            (β₂ * v0 + ε) / (v1 + ε) := by
          rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt (lt_of_lt_of_le hA hAB).le]
        have h1 : (Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε)) ^ 2 ≤
            Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε) := by
          rw [sq]; exact mul_le_of_le_one_left hr_nn hr_le1
        rw [← hq]; exact h1
      linarith
    have hdiff_eq : w - w' = (1 - Real.sqrt (β₂ * v0 + ε) / Real.sqrt (v1 + ε)) * w := by
      dsimp [w, w']
      field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB)).ne']
    have hfrac_le : 1 - (β₂ * v0 + ε) / (v1 + ε) ≤ (1 - β₂) * G_max ^ 2 / ε := by
      have hB : 0 < v1 + ε := lt_of_lt_of_le hA hAB
      have hfrac_eq : 1 - (β₂ * v0 + ε) / (v1 + ε) = ((1 - β₂) * g ^ 2) / (v1 + ε) := by
        rw [eq_div_iff hB.ne']
        calc (1 - (β₂ * v0 + ε) / (v1 + ε)) * (v1 + ε) = (v1 + ε) - (β₂ * v0 + ε) := by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ hB.ne']
          _ = (1 - β₂) * g ^ 2 := by rw [hv1_eq]; ring
      rw [hfrac_eq]
      have hG2 : g ^ 2 ≤ G_max ^ 2 := by
        calc g ^ 2 = |g| ^ 2 := (sq_abs _).symm
          _ ≤ G_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg_abs 2
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hG2 (sub_nonneg.mpr hβ2_lt.le)) hε (by linarith)
    rw [hdiff_eq]
    exact mul_le_mul_of_nonneg_right (h1mr.trans hfrac_le) hw_pos.le
  have hbias1 : η * (w - w') * (gx * g) ≤ (η / 4) * (w * gx ^ 2) +
      η * ((1 - β₂) ^ 2 * G_max ^ 6 / (ε ^ 2 * Real.sqrt ε)) := by
    let δ_b := (1 - β₂) * G_max ^ 2 / ε
    have hδb_nn : 0 ≤ δ_b := div_nonneg (mul_nonneg (sub_nonneg.mpr hβ2_lt.le) (sq_nonneg _)) hε.le
    have h1 : η * (w - w') * (gx * g) ≤ η * (δ_b * w) * (|gx| * G_max) := by
      calc η * (w - w') * (gx * g) ≤ η * (w - w') * (|gx| * |g|) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_mul _ _).le)
              (mul_nonneg hη.le hbias_diff.1)
        _ ≤ η * (δ_b * w) * (|gx| * G_max) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbias_diff.2 hη.le)
              (mul_le_mul_of_nonneg_left hg_abs (abs_nonneg _)) (by positivity) (by positivity)
    have hyoung : η * (δ_b * w) * (|gx| * G_max) ≤
        (η / 4) * (w * gx ^ 2) + η * (w * (δ_b ^ 2 * G_max ^ 2)) := by
      have h0 : 0 ≤ (η / 4) * w * (|gx| - 2 * δ_b * G_max) ^ 2 := by positivity
      have hsq : |gx| ^ 2 = gx ^ 2 := sq_abs _
      have hexp : (η / 4) * (w * gx ^ 2) + η * (w * (δ_b ^ 2 * G_max ^ 2)) -
          η * (δ_b * w) * (|gx| * G_max) =
          (η / 4) * w * (|gx| - 2 * δ_b * G_max) ^ 2 := by rw [← hsq]; ring
      linarith
    have htail : η * (w * (δ_b ^ 2 * G_max ^ 2)) ≤
        η * ((1 - β₂) ^ 2 * G_max ^ 6 / (ε ^ 2 * Real.sqrt ε)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw_le_eps (mul_nonneg (sq_nonneg δ_b) (sq_nonneg G_max))) hη.le
      exact h1.trans_eq (by dsimp [δ_b]; simp only [div_eq_mul_inv, mul_inv, mul_pow]; ring)
    exact h1.trans (hyoung.trans (add_le_add le_rfl htail))
  have hbias2 : -(η * β₁ / (1 - β₁)) * m0 * gx * (w' - w₀) ≤ (η / 4) * (w * gx ^ 2) +
      η * ((β₁ / (1 - β₁)) ^ 2 * (1 - β₂) ^ 2 * G_max ^ 2 * V_max ^ 2 /
        (4 * ε ^ 2 * Real.sqrt ε)) := by
    let δ_m := (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε)
    have hδm_nn : 0 ≤ δ_m := by positivity
    have h1 : -(η * β₁ / (1 - β₁)) * m0 * gx * (w' - w₀) ≤ η * (δ_m * w) * |gx| := by
      calc -(η * β₁ / (1 - β₁)) * m0 * gx * (w' - w₀)
          ≤ |-(η * β₁ / (1 - β₁)) * m0 * gx * (w' - w₀)| := le_abs_self _
        _ = (η * β₁ / (1 - β₁)) * |m0| * |w' - w₀| * |gx| := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (by positivity : 0 ≤ η * β₁ / (1 - β₁))]; ring
        _ ≤ ((η * β₁ / (1 - β₁)) * G_max * (((1 - β₂) * V_max / (2 * ε)) * w)) * |gx| :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm0_abs
              (by positivity)) hdw_bd (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = η * (δ_m * w) * |gx| := by dsimp [δ_m]; ring
    have hyoung : η * (δ_m * w) * |gx| ≤ (η / 4) * (w * gx ^ 2) + η * (w * δ_m ^ 2) := by
      have h0 : 0 ≤ (η / 4) * w * (|gx| - 2 * δ_m) ^ 2 := by positivity
      have hsq : |gx| ^ 2 = gx ^ 2 := sq_abs _
      have hexp : (η / 4) * (w * gx ^ 2) + η * (w * δ_m ^ 2) - η * (δ_m * w) * |gx| =
          (η / 4) * w * (|gx| - 2 * δ_m) ^ 2 := by rw [← hsq]; ring
      linarith only [h0, hexp]
    have htail : η * (w * δ_m ^ 2) ≤ η * ((β₁ / (1 - β₁)) ^ 2 * (1 - β₂) ^ 2 *
        G_max ^ 2 * V_max ^ 2 / (4 * ε ^ 2 * Real.sqrt ε)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw_le_eps (sq_nonneg δ_m)) hη.le
      refine h1.trans_eq ?_
      dsimp [δ_m]
      have hsq_dm : ((β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε)) ^ 2 =
          (β₁ / (1 - β₁)) ^ 2 * G_max ^ 2 * (1 - β₂) ^ 2 * V_max ^ 2 / (4 * ε ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
      rw [hsq_dm]; simp only [div_eq_mul_inv, mul_inv]; ring
    exact h1.trans (hyoung.trans (add_le_add le_rfl htail))
  have hlin_split : gz * (z1 - z0) = (gz - gx) * (z1 - z0) +
      (-(η / 2) * (gx ^ 2 / Real.sqrt (β₂ * v0 + ε)) -
        (η / 4) * (w * gx ^ 2) - (η / 4) * (w * gx ^ 2)) -
      η * (gx / Real.sqrt (β₂ * v0 + ε) * ξ) + η * (w - w') * (gx * g) +
      (-(η * β₁ / (1 - β₁)) * m0 * gx * (w' - w₀)) := by
    rw [hz1, hg_def]; dsimp [w, w', w₀]; ring
  calc gz * (z1 - z0) + (L / 2) * (z1 - z0) ^ 2
      = (gz - gx) * (z1 - z0) + (-(η / 2) * (gx ^ 2 / Real.sqrt (β₂ * v0 + ε)) -
          (η / 4) * (w * gx ^ 2) - (η / 4) * (w * gx ^ 2)) -
          η * (gx / Real.sqrt (β₂ * v0 + ε) * ξ) + η * (w - w') * (gx * g) +
          (-(η * β₁ / (1 - β₁)) * m0 * gx * (w' - w₀)) + (L / 2) * (z1 - z0) ^ 2 := by
        rw [hlin_split]
    _ ≤ η * ((L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) *
            (G_max / Real.sqrt ε +
              (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))) +
          (-(η / 2) * (gx ^ 2 / Real.sqrt (β₂ * v0 + ε)) -
            (η / 4) * (w * gx ^ 2) - (η / 4) * (w * gx ^ 2)) -
          η * (gx / Real.sqrt (β₂ * v0 + ε) * ξ) +
          ((η / 4) * (w * gx ^ 2) + η * ((1 - β₂) ^ 2 * G_max ^ 6 / (ε ^ 2 * Real.sqrt ε))) +
          ((η / 4) * (w * gx ^ 2) + η * ((β₁ / (1 - β₁)) ^ 2 * (1 - β₂) ^ 2 *
            G_max ^ 2 * V_max ^ 2 / (4 * ε ^ 2 * Real.sqrt ε))) +
          η * (L * η * G_max ^ 2 / ε +
            L * η * (β₁ / (1 - β₁)) ^ 2 * G_max ^ 2 * (1 - β₂) ^ 2 * V_max ^ 2 / (4 * ε ^ 3)) := by
        gcongr
    _ = -(η / 2) * (gx ^ 2 / Real.sqrt (β₂ * v0 + ε)) -
          η * (gx / Real.sqrt (β₂ * v0 + ε) * ξ) + η * (C_var + C_ema) := by
        dsimp only [C_var, C_ema]; ring

/-- **Adam finite-time smooth nonconvex stationarity bound (`8.15`).**
For coordinate-wise Adam with momentum `0 ≤ β₁ < 1`, EMA factor `0 < β₂ < 1`, stabilizer `ε > 0`,
initialization `v₀ > 0`, step size `η > 0`, `L`-smooth objective `f : (Fin d → ℝ) → ℝ` bounded
below by `fInf`, and stochastic gradients `G t z ω i = grad z i + ξ t ω i` with
martingale-difference noise `ξ t` and coordinate bound `|G t ω i| ≤ G_max` (a.e.), the expected
average squared gradient norm satisfies
`(1 / T) ∑_{t < T} E[∑ i, grad (x t) i ^ 2] ≤ 2 √(V_max + ε) * ((f x₀ - fInf) / (η T) + d * C)`
with explicit `O(η)` step-variance and `O((1 - β₂)²)` EMA-bias terms (`[defossez2022]`).

This differs from [defossez2022] Theorem 1 by working on finite-sum `v_t ≤ max v₀ G_max²` with
an explicit `ε > 0` stabilizer and proving exact `z_t = x_t - (η β₁ / (1 - β₁)) m_t / √(v_t + ε)`
Lyapunov telescoping. -/
@[main_result,
  cite defossez2022 "Theorem 1, smooth nonconvex convergence of Adam" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation)
    (rate := "O(1/(η T) + η + (1 - β₂)²) expected gradient norm squared")]
theorem adam_smooth_nonconvex_stationarity_le {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : (Fin d → ℝ) → ℝ} {grad : (Fin d → ℝ) → Fin d → ℝ}
    {L fInf η β₁ β₂ ε v₀ G_max : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hβ1_nn : 0 ≤ β₁) (hβ1_lt : β₁ < 1)
    (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 1) (hε : 0 < ε) (hv₀ : 0 < v₀) (hG : 0 ≤ G_max)
    (hf_cont : Continuous f) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_smooth : ∀ u v, f v ≤ f u + ∑ i : Fin d, grad u i * (v i - u i) +
      (L / 2) * ∑ i : Fin d, (v i - u i) ^ 2)
    (hf_inf : ∀ u, fInf ≤ f u)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_zero : ∀ t i, μ[fun ω ↦ ξ t ω i | ℱ t] =ᵐ[μ] 0)
    (x₀ : Fin d → ℝ)
    (hG_bd : ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d,
      |grad (adamIter η β₁ β₂ ε v₀ (fun k z ω' ↦ grad z + ξ k ω') x₀ t ω).1 i + ξ t ω i| ≤
        G_max)
    (T : ℕ) (hT : 1 ≤ T) :
    let G : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → Fin d → ℝ := fun t ω ↦ (adamIter η β₁ β₂ ε v₀ G x₀ t ω).1
    let V_max : ℝ := max v₀ (G_max ^ 2)
    let C_var : ℝ :=
      L * η * G_max ^ 2 / ε +
      L * η * (β₁ / (1 - β₁)) ^ 2 * G_max ^ 2 * (1 - β₂) ^ 2 * V_max ^ 2 / (4 * ε ^ 3) +
      (L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) *
        (G_max / Real.sqrt ε + (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))
    let C_ema : ℝ :=
      (1 - β₂) ^ 2 * G_max ^ 6 / (ε ^ 2 * Real.sqrt ε) +
      (β₁ / (1 - β₁)) ^ 2 * (1 - β₂) ^ 2 * G_max ^ 2 * V_max ^ 2 / (4 * ε ^ 2 * Real.sqrt ε)
    ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ∑ i : Fin d, grad (x t ω) i ^ 2 ∂μ ≤
      2 * Real.sqrt (V_max + ε) * ((f x₀ - fInf) / (η * (T : ℝ)) + (d : ℝ) * (C_var + C_ema)) := by
  dsimp only
  have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
    refine ⟨δ / (L + 1), by positivity, fun v hv ↦ ?_⟩
    calc dist (grad v) (grad u) = ‖grad v - grad u‖ := dist_eq_norm _ _
      _ ≤ L * ‖v - u‖ := hgrad_lip v u
      _ < (L + 1) * (δ / (L + 1)) := by
          rw [← dist_eq_norm v u]
          exact mul_lt_mul' (by linarith) hv dist_nonneg (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  let G : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → Fin d → ℝ := fun t ω ↦ (adamIter η β₁ β₂ ε v₀ G x₀ t ω).1
  let m_it : ℕ → Ω → Fin d → ℝ := fun t ω ↦ (adamIter η β₁ β₂ ε v₀ G x₀ t ω).2.1
  let v : ℕ → Ω → Fin d → ℝ := fun t ω ↦ (adamIter η β₁ β₂ ε v₀ G x₀ t ω).2.2
  let V_max : ℝ := max v₀ (G_max ^ 2)
  let z : ℕ → Ω → Fin d → ℝ := fun t ω i ↦
    x t ω i - (η * β₁ / (1 - β₁)) * m_it t ω i / Real.sqrt (v t ω i + ε)
  have hV_pos : 0 < V_max := lt_of_lt_of_le hv₀ (le_max_left _ _)
  have hv_nn : ∀ t ω i, 0 ≤ v t ω i := fun t ω i ↦ by
    induction t with
    | zero => exact hv₀.le
    | succ k ih =>
      change 0 ≤ β₂ * v k ω i + (1 - β₂) * G k (x k ω) ω i ^ 2
      exact add_nonneg (mul_nonneg hβ2_pos.le ih) (mul_nonneg (by linarith) (sq_nonneg _))
  have hv_le : ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d, v t ω i ≤ V_max := fun t ↦ by
    induction t with
    | zero => exact ae_of_all _ fun _ _ ↦ le_max_left _ _
    | succ k ih =>
      filter_upwards [ih, hG_bd k] with ω hvk hGk i
      change β₂ * v k ω i + (1 - β₂) * G k (x k ω) ω i ^ 2 ≤ V_max
      have hG2 : G k (x k ω) ω i ^ 2 ≤ V_max := by
        calc G k (x k ω) ω i ^ 2 = |G k (x k ω) ω i| ^ 2 := (sq_abs _).symm
          _ ≤ G_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hGk i) 2
          _ ≤ V_max := le_max_right _ _
      calc β₂ * v k ω i + (1 - β₂) * G k (x k ω) ω i ^ 2
          ≤ β₂ * V_max + (1 - β₂) * V_max :=
            add_le_add (mul_le_mul_of_nonneg_left (hvk i) hβ2_pos.le)
              (mul_le_mul_of_nonneg_left hG2 (by linarith))
        _ = V_max := by ring
  have hm_bd : ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d, |m_it t ω i| ≤ G_max := fun t ↦ by
    induction t with
    | zero =>
      refine ae_of_all _ fun _ _ ↦ ?_
      change |(0 : Fin d → ℝ) _| ≤ G_max
      simpa using hG
    | succ k ih =>
      filter_upwards [ih, hG_bd k] with ω hmk hGk i
      change |β₁ * m_it k ω i + (1 - β₁) * G k (x k ω) ω i| ≤ G_max
      calc |β₁ * m_it k ω i + (1 - β₁) * G k (x k ω) ω i|
          ≤ |β₁ * m_it k ω i| + |(1 - β₁) * G k (x k ω) ω i| := abs_add_le _ _
        _ = β₁ * |m_it k ω i| + (1 - β₁) * |G k (x k ω) ω i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hβ1_nn, abs_of_nonneg (sub_nonneg.mpr hβ1_lt.le)]
        _ ≤ β₁ * G_max + (1 - β₁) * G_max :=
            add_le_add (mul_le_mul_of_nonneg_left (hmk i) hβ1_nn)
              (mul_le_mul_of_nonneg_left (hGk i) (by linarith))
        _ = G_max := by ring
  have hxmv_sm : ∀ t, StronglyMeasurable[ℱ t] (x t) ∧
      StronglyMeasurable[ℱ t] (m_it t) ∧ StronglyMeasurable[ℱ t] (v t) := fun t ↦ by
    induction t with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ k ih =>
      have hGm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ G k (x k ω) ω) :=
        ((hgrad_cont.comp_stronglyMeasurable ih.1).mono (ℱ.mono (Nat.le_succ k))).add (hξ_m k)
      have hmm : StronglyMeasurable[ℱ (k + 1)] (m_it (k + 1)) := by
        refine adam_stronglyMeasurable_fin_pi (ℱ (k + 1)) fun i ↦ ?_
        have hmi :=
          ((continuous_apply i).comp_stronglyMeasurable ih.2.1).mono (ℱ.mono (Nat.le_succ k))
        have hGi := (continuous_apply i).comp_stronglyMeasurable hGm
        exact (hmi.const_mul β₁).add (hGi.const_mul (1 - β₁))
      have hvm : StronglyMeasurable[ℱ (k + 1)] (v (k + 1)) := by
        refine adam_stronglyMeasurable_fin_pi (ℱ (k + 1)) fun i ↦ ?_
        have hvi :=
          ((continuous_apply i).comp_stronglyMeasurable ih.2.2).mono (ℱ.mono (Nat.le_succ k))
        have hGi := (continuous_apply i).comp_stronglyMeasurable hGm
        exact (hvi.const_mul β₂).add ((hGi.pow 2).const_mul (1 - β₂))
      have hxm : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        refine adam_stronglyMeasurable_fin_pi (ℱ (k + 1)) fun i ↦ ?_
        have hxi :=
          ((continuous_apply i).comp_stronglyMeasurable ih.1).mono (ℱ.mono (Nat.le_succ k))
        have hmi1 := (continuous_apply i).comp_stronglyMeasurable hmm
        have hvi1 := (continuous_apply i).comp_stronglyMeasurable hvm
        exact hxi.sub ((hmi1.const_mul η).div
          (Real.continuous_sqrt.comp_stronglyMeasurable (hvi1.add stronglyMeasurable_const)))
      exact ⟨hxm, hmm, hvm⟩
  have hz_sm : ∀ t, StronglyMeasurable[ℱ t] (z t) := fun t ↦ by
    refine adam_stronglyMeasurable_fin_pi (ℱ t) fun i ↦ ?_
    have hxi := (continuous_apply i).comp_stronglyMeasurable (hxmv_sm t).1
    have hmi := (continuous_apply i).comp_stronglyMeasurable (hxmv_sm t).2.1
    have hvi := (continuous_apply i).comp_stronglyMeasurable (hxmv_sm t).2.2
    exact hxi.sub ((hmi.const_mul (η * β₁ / (1 - β₁))).div
      (Real.continuous_sqrt.comp_stronglyMeasurable (hvi.add stronglyMeasurable_const)))
  have hz_x_disp : ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d,
      |z t ω i - x t ω i| ≤ η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε) := fun t ↦ by
    filter_upwards [hm_bd t] with ω hmk i
    have h1 : z t ω i - x t ω i = -(η * β₁ / (1 - β₁)) * m_it t ω i / Real.sqrt (v t ω i + ε) := by
      dsimp [z]; ring
    rw [h1, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith [hv_nn t ω i])), abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ η * β₁ / (1 - β₁))]
    have hden : Real.sqrt ε ≤ Real.sqrt (v t ω i + ε) :=
      Real.sqrt_le_sqrt (by linarith [hv_nn t ω i])
    calc (η * β₁ / (1 - β₁)) * |m_it t ω i| / Real.sqrt (v t ω i + ε)
        ≤ (η * β₁ / (1 - β₁)) * G_max / Real.sqrt ε :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hmk i) (by positivity))
            (Real.sqrt_pos.mpr hε) hden
      _ = η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have hx_disp :
      ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d, |x t ω i - x₀ i| ≤ (t : ℝ) * (η * G_max / Real.sqrt ε) :=
    fun t ↦ by
      induction t with
      | zero => simp [show x 0 = fun _ ↦ x₀ from rfl]
      | succ k ih =>
        filter_upwards [ih, hm_bd (k + 1)] with ω hxk hmk i
        have hx1 : x (k + 1) ω i - x k ω i =
            -η * m_it (k + 1) ω i / Real.sqrt (v (k + 1) ω i + ε) := by
          change x k ω i - η * m_it (k + 1) ω i / Real.sqrt (v (k + 1) ω i + ε) - x k ω i = _
          ring
        have hstep : |x (k + 1) ω i - x k ω i| ≤ η * G_max / Real.sqrt ε := by
          rw [hx1, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith [hv_nn (k + 1) ω i])),
            abs_mul, abs_neg, abs_of_pos hη]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hmk i) hη.le)
            (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith [hv_nn (k + 1) ω i]))
        calc |x (k + 1) ω i - x₀ i| = |(x (k + 1) ω i - x k ω i) + (x k ω i - x₀ i)| := by
              congr 1; ring
          _ ≤ |x (k + 1) ω i - x k ω i| + |x k ω i - x₀ i| := abs_add_le _ _
          _ ≤ η * G_max / Real.sqrt ε + (k : ℝ) * (η * G_max / Real.sqrt ε) :=
              add_le_add hstep (hxk i)
          _ = ((k + 1 : ℕ) : ℝ) * (η * G_max / Real.sqrt ε) := by push_cast; ring
  have hcomp_bd : ∀ t, ∃ Mf Mg Mfz, 0 ≤ Mf ∧ 0 ≤ Mg ∧ 0 ≤ Mfz ∧
      ∀ᵐ ω ∂μ, |f (x t ω)| ≤ Mf ∧ (∀ i : Fin d, |grad (x t ω) i| ≤ Mg) ∧ |f (z t ω)| ≤ Mfz :=
    fun t ↦ by
      let R_x := (t : ℝ) * (η * G_max / Real.sqrt ε)
      let R_z := R_x + η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)
      let Mf_hi := |f x₀| + (d : ℝ) * (‖grad x₀‖ * R_x + (L / 2) * R_x ^ 2)
      let Mfz_hi := |f x₀| + (d : ℝ) * (‖grad x₀‖ * R_z + (L / 2) * R_z ^ 2)
      let Mf := max |fInf| Mf_hi
      let Mfz := max |fInf| Mfz_hi
      let Mg := ‖grad x₀‖ + L * R_x
      refine ⟨Mf, Mg, Mfz, (abs_nonneg _).trans (le_max_left _ _), by positivity,
        (abs_nonneg _).trans (le_max_left _ _), ?_⟩
      filter_upwards [hx_disp t, hz_x_disp t] with ω hωx hωzx
      have hωz : ∀ i : Fin d, |z t ω i - x₀ i| ≤ R_z := fun i ↦ by
        calc |z t ω i - x₀ i| = |(z t ω i - x t ω i) + (x t ω i - x₀ i)| := by congr 1; ring
          _ ≤ |z t ω i - x t ω i| + |x t ω i - x₀ i| := abs_add_le _ _
          _ ≤ η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε) + R_x := add_le_add (hωzx i) (hωx i)
          _ = R_z := by ring
      have hnorm_x : ‖x t ω - x₀‖ ≤ R_x := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hωx
      have hgrad_bd : ∀ i : Fin d, |grad (x t ω) i| ≤ Mg := fun i ↦ by
        have h1 : ‖grad (x t ω)‖ ≤ ‖grad x₀‖ + L * R_x := by
          calc ‖grad (x t ω)‖ ≤ ‖grad x₀‖ + ‖grad (x t ω) - grad x₀‖ := by
                simpa only [add_sub_cancel] using norm_add_le (grad x₀) (grad (x t ω) - grad x₀)
            _ ≤ ‖grad x₀‖ + L * ‖x t ω - x₀‖ := add_le_add le_rfl (hgrad_lip _ _)
            _ ≤ ‖grad x₀‖ + L * R_x := add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_x hL)
        exact (norm_le_pi_norm (grad (x t ω)) i).trans h1
      have h_ub : ∀ (y : Fin d → ℝ) (Ry : ℝ), 0 ≤ Ry → (∀ i, |y i - x₀ i| ≤ Ry) →
          f y ≤ |f x₀| + (d : ℝ) * (‖grad x₀‖ * Ry + (L / 2) * Ry ^ 2) := fun y Ry hRy hy ↦ by
        have hsm := hf_smooth x₀ y
        have hlin : ∑ i : Fin d, grad x₀ i * (y i - x₀ i) ≤ (d : ℝ) * (‖grad x₀‖ * Ry) := by
          calc ∑ i : Fin d, grad x₀ i * (y i - x₀ i)
              ≤ ∑ _i : Fin d, ‖grad x₀‖ * Ry := by
                refine sum_le_sum fun i _ ↦ ?_
                calc grad x₀ i * (y i - x₀ i) ≤ |grad x₀ i * (y i - x₀ i)| := le_abs_self _
                  _ = |grad x₀ i| * |y i - x₀ i| := abs_mul _ _
                  _ ≤ ‖grad x₀‖ * Ry := mul_le_mul (norm_le_pi_norm (grad x₀) i) (hy i)
                      (abs_nonneg _) (norm_nonneg _)
            _ = (d : ℝ) * (‖grad x₀‖ * Ry) := by simp
        have hsq : (L / 2) * ∑ i : Fin d, (y i - x₀ i) ^ 2 ≤ (d : ℝ) * ((L / 2) * Ry ^ 2) := by
          calc (L / 2) * ∑ i : Fin d, (y i - x₀ i) ^ 2
              ≤ (L / 2) * ∑ _i : Fin d, Ry ^ 2 := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
                calc (y i - x₀ i) ^ 2 = |y i - x₀ i| ^ 2 := (sq_abs _).symm
                  _ ≤ Ry ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
            _ = (d : ℝ) * ((L / 2) * Ry ^ 2) := by simp; ring
        have hfx0 : f x₀ ≤ |f x₀| := le_abs_self _
        have hdist : (d : ℝ) * (‖grad x₀‖ * Ry + (L / 2) * Ry ^ 2) =
            (d : ℝ) * (‖grad x₀‖ * Ry) + (d : ℝ) * ((L / 2) * Ry ^ 2) := by ring
        linarith
      refine ⟨abs_le.mpr ⟨(le_max_left |fInf| Mf_hi |> neg_le_neg).trans
          ((neg_abs_le fInf).trans (hf_inf (x t ω))),
          (h_ub (x t ω) R_x (by positivity) hωx).trans (le_max_right _ _)⟩,
        hgrad_bd,
        abs_le.mpr ⟨(le_max_left |fInf| Mfz_hi |> neg_le_neg).trans
          ((neg_abs_le fInf).trans (hf_inf (z t ω))),
          (h_ub (z t ω) R_z (by positivity) hωz).trans (le_max_right _ _)⟩⟩
  have hfz_int : ∀ t, Integrable (fun ω ↦ f (z t ω)) μ := fun t ↦ by
    obtain ⟨_, _, Mfz, _, _, _, hbd⟩ := hcomp_bd t
    refine (integrable_const Mfz).mono'
      ((hf_cont.comp_stronglyMeasurable ((hz_sm t).mono (ℱ.le t))).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ω hω; exact hω.2.2
  have hgrad_lp2 : ∀ t i, MemLp (fun ω ↦ grad (x t ω) i) 2 μ := fun t i ↦ by
    obtain ⟨_, Mg, _, _, hMg, _, hbd⟩ := hcomp_bd t
    refine (memLp_const Mg).of_le
      ((((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable
        ((hxmv_sm t).1.mono (ℱ.le t))).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ω hω
    rw [Real.norm_of_nonneg hMg, Real.norm_eq_abs]; exact hω.2.1 i
  have hξ_lp2 : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 μ := fun t i ↦ by
    obtain ⟨_, Mg, _, _, hMg, _, hbd⟩ := hcomp_bd t
    refine (memLp_const (G_max + Mg)).of_le
      ((((continuous_apply i).comp_stronglyMeasurable (hξ_m t)).mono
        (ℱ.le (t + 1))).aestronglyMeasurable) ?_
    filter_upwards [hG_bd t, hbd] with ω hGω hω
    rw [Real.norm_of_nonneg (add_nonneg hG hMg), Real.norm_eq_abs]
    calc |ξ t ω i| = |(grad (x t ω) i + ξ t ω i) - grad (x t ω) i| := by congr 1; ring
      _ ≤ |grad (x t ω) i + ξ t ω i| + |grad (x t ω) i| := abs_sub _ _
      _ ≤ G_max + Mg := add_le_add (hGω i) (hω.2.1 i)
  let C_var : ℝ :=
    L * η * G_max ^ 2 / ε +
    L * η * (β₁ / (1 - β₁)) ^ 2 * G_max ^ 2 * (1 - β₂) ^ 2 * V_max ^ 2 / (4 * ε ^ 3) +
    (L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) *
      (G_max / Real.sqrt ε + (β₁ / (1 - β₁)) * G_max * (1 - β₂) * V_max / (2 * ε * Real.sqrt ε))
  let C_ema : ℝ :=
    (1 - β₂) ^ 2 * G_max ^ 6 / (ε ^ 2 * Real.sqrt ε) +
    (β₁ / (1 - β₁)) ^ 2 * (1 - β₂) ^ 2 * G_max ^ 2 * V_max ^ 2 / (4 * ε ^ 2 * Real.sqrt ε)
  have h_one_step : ∀ t,
      ∫ ω, f (z (t + 1) ω) ∂μ ≤
        ∫ ω, f (z t ω) ∂μ - (η / 2) * ∑ i : Fin d,
          ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ +
          (d : ℝ) * η * (C_var + C_ema) := fun t ↦ by
    have hcoord_cross : ∀ i : Fin d,
        Integrable (fun ω ↦ grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) μ ∧
        ∫ ω, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i ∂μ = 0 := fun i ↦ by
      let u : Ω → ℝ := fun ω ↦ grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε)
      have hu_sm : StronglyMeasurable[ℱ t] u := by
        have hgi := ((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable (hxmv_sm t).1
        have hvi := (continuous_apply i).comp_stronglyMeasurable (hxmv_sm t).2.2
        exact hgi.div (Real.continuous_sqrt.comp_stronglyMeasurable
          ((hvi.const_mul β₂).add stronglyMeasurable_const))
      have hu_lp : MemLp u 2 μ := by
        refine ((hgrad_lp2 t i).norm.const_mul (Real.sqrt ε)⁻¹).of_le
          ((hu_sm.mono (ℱ.le t)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
        have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ2_pos.le (hv_nn t ω i)
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)),
          Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
        rw [div_eq_inv_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith)))
          (abs_nonneg _)
      have hint : Integrable (fun ω ↦ u ω * ξ t ω i) μ := by
        refine (hu_lp.integrable_sq.add (hξ_lp2 t i).integrable_sq).mono'
          (hu_lp.aestronglyMeasurable.mul (hξ_lp2 t i).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        change |u ω| * |ξ t ω i| ≤ u ω ^ 2 + ξ t ω i ^ 2
        nlinarith [sq_nonneg (|u ω| - |ξ t ω i|), sq_abs (u ω), sq_abs (ξ t ω i)]
      have hce :=
        condExp_mul_of_stronglyMeasurable_left hu_sm hint ((hξ_lp2 t i).integrable one_le_two)
      have hce0 : μ[fun ω ↦ u ω * ξ t ω i | ℱ t] =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hce, hξ_zero t i] with ω hω h0
        change μ[fun ω' ↦ u ω' * ξ t ω' i | ℱ t] ω = u ω * μ[fun ω' ↦ ξ t ω' i | ℱ t] ω at hω
        change μ[fun ω' ↦ ξ t ω' i | ℱ t] ω = 0 at h0
        rw [hω, h0, mul_zero]
      exact ⟨hint, by rw [← integral_condExp (ℱ.le t), integral_congr_ae hce0, integral_zero]⟩
    have hpt : ∀ᵐ ω ∂μ, f (z (t + 1) ω) ≤
        f (z t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
          η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i +
          (d : ℝ) * η * (C_var + C_ema) := by
      filter_upwards [hG_bd t, hv_le t, hm_bd t, hz_x_disp t] with ω hGω hvt hmt hzx
      have hsm := hf_smooth (z t ω) (z (t + 1) ω)
      have hz_norm_diff : ‖z t ω - x t ω‖ ≤ η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hzx
      have hgrad_zx_bd : ∀ i : Fin d,
          |grad (z t ω) i - grad (x t ω) i| ≤
            L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε) := fun i ↦ by
        calc |grad (z t ω) i - grad (x t ω) i| = ‖(grad (z t ω) - grad (x t ω)) i‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖grad (z t ω) - grad (x t ω)‖ := norm_le_pi_norm _ i
          _ ≤ L * ‖z t ω - x t ω‖ := hgrad_lip _ _
          _ ≤ L * (η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε)) :=
              mul_le_mul_of_nonneg_left hz_norm_diff hL
          _ = L * η * β₁ * G_max / ((1 - β₁) * Real.sqrt ε) := by ring
      have hcoord_step : ∀ i : Fin d,
          grad (z t ω) i * (z (t + 1) ω i - z t ω i) + (L / 2) * (z (t + 1) ω i - z t ω i) ^ 2 ≤
            -(η / 2) * (grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) -
              η * (grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) +
              η * (C_var + C_ema) := fun i ↦
        adam_coord_step_algebra hL hη hβ1_nn hβ1_lt hβ2_pos hβ2_lt hε hG hV_pos
          (le_max_right _ _) rfl rfl rfl rfl rfl rfl
          (hv_nn t ω i) (hv_nn (t + 1) ω i) (hvt i) (hGω i) (hmt i) (hgrad_zx_bd i)
      calc f (z (t + 1) ω)
          ≤ f (z t ω) + ∑ i : Fin d, (grad (z t ω) i * (z (t + 1) ω i - z t ω i) +
              (L / 2) * (z (t + 1) ω i - z t ω i) ^ 2) := by
            have h1 := hsm
            rw [mul_sum, add_assoc, ← sum_add_distrib] at h1
            exact h1
        _ ≤ f (z t ω) + ∑ i : Fin d,
              (-(η / 2) * (grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) -
                η * (grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) +
                η * (C_var + C_ema)) :=
            add_le_add le_rfl (sum_le_sum fun i _ ↦ hcoord_step i)
        _ = f (z t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
              η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i +
              (d : ℝ) * η * (C_var + C_ema) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_fin,
              nsmul_eq_mul]
            ring
    have i_grad : ∀ i : Fin d,
        Integrable (fun ω ↦ grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ := fun i ↦ by
      refine (((hgrad_lp2 t i).integrable_sq).const_mul (Real.sqrt ε)⁻¹).mono' ?_
        (ae_of_all _ fun ω ↦ ?_)
      · have hgi := ((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable
          ((hxmv_sm t).1.mono (ℱ.le t))
        have hvi := (continuous_apply i).comp_stronglyMeasurable ((hxmv_sm t).2.2.mono (ℱ.le t))
        exact ((hgi.pow 2).div (Real.continuous_sqrt.comp_stronglyMeasurable
          ((hvi.const_mul β₂).add stronglyMeasurable_const))).aestronglyMeasurable
      · have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ2_pos.le (hv_nn t ω i)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith))) (sq_nonneg _)
    have i_sum_grad : Integrable
        (fun ω ↦ ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ :=
      integrable_finsetSum univ fun i _ ↦ i_grad i
    have i_sum_cross : Integrable
        (fun ω ↦ ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) μ :=
      integrable_finsetSum univ fun i _ ↦ (hcoord_cross i).1
    have hi1 : Integrable (fun ω ↦ f (z t ω) - (η / 2) *
        ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ :=
      ((hfz_int t).sub (i_sum_grad.const_mul (η / 2))).congr (ae_of_all _ fun _ ↦ rfl)
    have hi12 : Integrable (fun ω ↦
        f (z t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
          η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) μ :=
      (hi1.sub (i_sum_cross.const_mul η)).congr (ae_of_all _ fun _ ↦ rfl)
    have hi_rhs : Integrable (fun ω ↦
        f (z t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
          η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i +
          (d : ℝ) * η * (C_var + C_ema)) μ :=
      hi12.add (integrable_const _)
    have hint := integral_mono_ae (hfz_int (t + 1)) hi_rhs hpt
    have hcross0 : ∫ ω, ∑ i : Fin d,
        grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i ∂μ = 0 := by
      rw [integral_finsetSum univ fun i _ ↦ (hcoord_cross i).1]
      exact sum_eq_zero fun i _ ↦ (hcoord_cross i).2
    rw [integral_add hi12 (integrable_const _), integral_sub hi1 (i_sum_cross.const_mul η),
      integral_sub (hfz_int t) (i_sum_grad.const_mul (η / 2)), integral_const_mul,
      integral_const_mul, hcross0, mul_zero, sub_zero, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_finsetSum univ fun i _ ↦ i_grad i] at hint
    exact hint
  have hsum_steps : (η / 2) * ∑ t ∈ range T, ∑ i : Fin d,
      ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ ≤
      (f x₀ - fInf) + (T : ℝ) * ((d : ℝ) * η * (C_var + C_ema)) := by
    have htele : ∑ t ∈ range T, (∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) =
        f x₀ - ∫ ω, f (z T ω) ∂μ := by
      have htele_all : ∀ n : ℕ, ∑ t ∈ range n, (∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) =
          ∫ ω, f (z 0 ω) ∂μ - ∫ ω, f (z n ω) ∂μ := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; ring
      have hz0 : z 0 = fun _ ↦ x₀ := by
        ext ω i
        change x₀ i - (η * β₁ / (1 - β₁)) * (0 : Fin d → ℝ) i / Real.sqrt (v₀ + ε) = x₀ i
        simp
      have h0 : ∫ ω, f (z 0 ω) ∂μ = f x₀ := by simp [hz0]
      rw [htele_all T, h0]
    have hfT : fInf ≤ ∫ ω, f (z T ω) ∂μ := by
      have h1 := integral_mono_ae (integrable_const fInf) (hfz_int T)
        (ae_of_all _ fun ω ↦ hf_inf (z T ω))
      simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul] using h1
    have hstep_rearr : ∀ t, (η / 2) * ∑ i : Fin d,
        ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ ≤
        (∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) + (d : ℝ) * η * (C_var + C_ema) :=
      fun t ↦ by linarith [h_one_step t]
    calc (η / 2) * ∑ t ∈ range T, ∑ i : Fin d,
          ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ
        = ∑ t ∈ range T, (η / 2) * ∑ i : Fin d,
            ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ := by rw [mul_sum]
      _ ≤ ∑ t ∈ range T, ((∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) +
            (d : ℝ) * η * (C_var + C_ema)) := sum_le_sum fun t _ ↦ hstep_rearr t
      _ = (f x₀ - ∫ ω, f (z T ω) ∂μ) + (T : ℝ) * ((d : ℝ) * η * (C_var + C_ema)) := by
          rw [sum_add_distrib, htele, sum_const, card_range, nsmul_eq_mul]
      _ ≤ (f x₀ - fInf) + (T : ℝ) * ((d : ℝ) * η * (C_var + C_ema)) := by linarith
  have hden_le : ∀ t, ∫ ω, ∑ i : Fin d, grad (x t ω) i ^ 2 ∂μ ≤
      Real.sqrt (V_max + ε) * ∑ i : Fin d,
        ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ := fun t ↦ by
    have hi_lhs : Integrable (fun ω ↦ ∑ i : Fin d, grad (x t ω) i ^ 2) μ :=
      integrable_finsetSum univ fun i _ ↦ (hgrad_lp2 t i).integrable_sq
    have hi_coord : ∀ i : Fin d,
        Integrable (fun ω ↦ grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ := fun i ↦ by
      refine (((hgrad_lp2 t i).integrable_sq).const_mul (Real.sqrt ε)⁻¹).mono' ?_
        (ae_of_all _ fun ω ↦ ?_)
      · have hgi := ((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable
          ((hxmv_sm t).1.mono (ℱ.le t))
        have hvi := (continuous_apply i).comp_stronglyMeasurable ((hxmv_sm t).2.2.mono (ℱ.le t))
        exact ((hgi.pow 2).div (Real.continuous_sqrt.comp_stronglyMeasurable
          ((hvi.const_mul β₂).add stronglyMeasurable_const))).aestronglyMeasurable
      · have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ2_pos.le (hv_nn t ω i)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith))) (sq_nonneg _)
    have hi_rhs : Integrable (fun ω ↦ Real.sqrt (V_max + ε) *
        ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ :=
      (integrable_finsetSum univ fun i _ ↦ hi_coord i).const_mul _
    have hpt : ∀ᵐ ω ∂μ, ∑ i : Fin d, grad (x t ω) i ^ 2 ≤
        Real.sqrt (V_max + ε) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) := by
      filter_upwards [hv_le t] with ω hω
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ2_pos.le (hv_nn t ω i)
      have hden_pos : 0 < Real.sqrt (β₂ * v t ω i + ε) := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_le : Real.sqrt (β₂ * v t ω i + ε) ≤ Real.sqrt (V_max + ε) :=
        Real.sqrt_le_sqrt (by nlinarith [hω i, hV_pos])
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      exact (mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg _)).trans_eq (mul_comm _ _)
    refine (integral_mono_ae hi_lhs hi_rhs hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hi_coord i]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  calc ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ∑ i : Fin d, grad (x t ω) i ^ 2 ∂μ
      ≤ ((T : ℝ)⁻¹) * (Real.sqrt (V_max + ε) *
          ∑ t ∈ range T, ∑ i : Fin d,
            ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_sum]
        exact sum_le_sum fun t _ ↦ hden_le t
    _ = (2 * Real.sqrt (V_max + ε) / (η * (T : ℝ))) *
          ((η / 2) * ∑ t ∈ range T, ∑ i : Fin d,
            ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ) := by
        field_simp [hη.ne', hT_pos.ne']
    _ ≤ (2 * Real.sqrt (V_max + ε) / (η * (T : ℝ))) *
          ((f x₀ - fInf) + (T : ℝ) * ((d : ℝ) * η * (C_var + C_ema))) :=
        mul_le_mul_of_nonneg_left hsum_steps (by positivity)
    _ = 2 * Real.sqrt (V_max + ε) *
          ((f x₀ - fInf) / (η * (T : ℝ)) + (d : ℝ) * (C_var + C_ema)) := by
        field_simp [hη.ne', hT_pos.ne']

end AdamNonconvex

end OptimizationDynamics.StochasticOptimization

