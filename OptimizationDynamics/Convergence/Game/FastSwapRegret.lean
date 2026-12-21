/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Game.CorrelatedEquilibrium
public import OptimizationDynamics.Game.Learning.RegretMatching
import OptimizationDynamics.Convergence.Game.RegretMatching

/-!
# Fast swap-regret algorithms and correlated equilibrium rates (`11.07`)

Extends `RegretMatching.lean` with tighter swap-regret reductions and correlated equilibrium
convergence rates:

1. **`blum_mansour_hedge_swap_regret_le` (`[blum2007]`)**:
   Coupling `|α|` independent Hedge (exponential weights) base learners via `stationarySimplex`
   achieves exact finite-horizon swap regret `D * √(|α| * T * log |α| / 2)`, strictly improving
   the `|α| * D * √T` Regret Matching bound by `√(|α| / log |α|)`.
2. **`blum_mansour_hedge_approx_correlated_equilibrium` (`[blum2007]`)**:
   Uncoupled self-play of Blum–Mansour + Hedge converges to correlated equilibria at rate
   `D * √(N * log N / (2 * T))`.
3. **`blum_mansour_blackbox_swap_regret_le` (`[blum2007]`)**:
   General variance-sensitive black-box reduction: coupling any `|α|` external-regret learners
   whose regret on losses scaled by `x_t(i)` is at most `C * √(∑_{t < T} x_t(i))` yields
   `swapRegret ≤ C * √(|α| * T)`.
4. **`approx_fixed_point_swap_regret_le` (`[blum2007]`)**:
   Sharp `L¹` fixed-point perturbation bound: if `x_t` satisfies `‖x_t - x_t Q_t‖₁ ≤ ε_t` on
   losses of range `≤ D`, swap regret picks up at most `(D / 2) * ∑_t ε_t` slack beyond the
   base learners' external regrets (sharp constant `D / 2` via midpoint centering).
5. **`multi_epoch_blum_mansour_hedge_swap_regret_le` (`[dagan2024]`)**:
   Multi-epoch restarted Blum–Mansour + Hedge over `T = M * m` rounds achieving local-range
   swap regret `(∑ b < M, D_blk b) * √(|α| * m * log |α| / 2)`.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

section HoeffdingLemma

/-- Elementary Hoeffding cumulant-generating inequality on `[0, 1]`:
for any `p ∈ [0, 1]` and `u ∈ ℝ`, `log (1 - p + p * exp u) ≤ p * u + u ^ 2 / 8`. -/
private lemma log_bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    Real.log (1 - p + p * Real.exp u) ≤ p * u + u ^ 2 / 8 := by
  let g : ℝ → ℝ := fun s ↦ 1 - p + p * Real.exp s
  have hg_pos (s : ℝ) : 0 < g s := by
    by_cases hp : p = 0
    · subst hp; simp [g]
    · have : 0 < p * Real.exp s := mul_pos (lt_of_le_of_ne hp0 (Ne.symm hp)) (Real.exp_pos s)
      dsimp [g]; linarith
  let φ : ℝ → ℝ := fun s ↦ p * s + s ^ 2 / 8 - Real.log (g s)
  let φ' : ℝ → ℝ := fun s ↦ p + s / 4 - p * Real.exp s / g s
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have h1 : HasDerivAt (fun s ↦ p * s) p s := by
      simpa using (hasDerivAt_id s).const_mul p
    have h2 : HasDerivAt (fun s ↦ s ^ 2 / 8) (s / 4) s := by
      have := ((hasDerivAt_pow 2 s).div_const 8)
      exact this.congr_deriv (by ring)
    have h3 : HasDerivAt g (p * Real.exp s) s := by
      have := ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
      exact this
    have h4 : HasDerivAt (fun s ↦ Real.log (g s)) (p * Real.exp s / g s) s :=
      h3.log (hg_pos s).ne'
    exact (h1.add h2).sub h4
  have hφ'_deriv (s : ℝ) :
      HasDerivAt φ' (1 / 4 - (p * Real.exp s / g s) * (1 - p * Real.exp s / g s)) s := by
    have h1 : HasDerivAt (fun s ↦ p + s / 4) (1 / 4) s := by
      have := ((hasDerivAt_id s).div_const 4).const_add p
      exact this.congr_deriv (by ring)
    have hnum : HasDerivAt (fun s ↦ p * Real.exp s) (p * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul p
    have hden : HasDerivAt g (p * Real.exp s) s :=
      ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
    have hq := hnum.div hden (hg_pos s).ne'
    have heq : (p * Real.exp s * g s - p * Real.exp s * (p * Real.exp s)) / g s ^ 2 =
        (p * Real.exp s / g s) * (1 - p * Real.exp s / g s) := by
      have hgne := (hg_pos s).ne'
      field_simp [hgne]
    exact h1.sub (hq.congr_deriv heq)
  have hφ'_mono : Monotone φ' :=
    monotone_of_deriv_nonneg (fun s ↦ (hφ'_deriv s).differentiableAt) fun s ↦ by
      rw [(hφ'_deriv s).deriv]
      have hsq := sq_nonneg (p * Real.exp s / g s - 1 / 2)
      nlinarith
  have hφ'0 : φ' 0 = 0 := by simp [φ', g]
  have hφ0 : φ 0 = 0 := by simp [φ, g]
  have hφ_nn : 0 ≤ φ u := by
    rcases le_total 0 u with hu | hu
    · have hmono : MonotoneOn φ (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hφ_deriv s).deriv, ← hφ'0]
            have hmem : 0 ≤ s := interior_subset hs
            exact hφ'_mono hmem)
      have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
      linarith
    · have hanti : AntitoneOn φ (Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hmem : s ∈ Iic (0 : ℝ) := interior_subset hs
            have hle : φ' s ≤ φ' 0 := hφ'_mono (mem_Iic.mp hmem)
            rw [(hφ_deriv s).deriv]
            linarith [hφ'0])
      have := hanti (mem_Iic.mpr hu) (mem_Iic.mpr le_rfl) hu
      linarith
  dsimp [φ, g] at hφ_nn
  linarith

/-- **Finite-support Hoeffding lemma**: for any distribution `q ∈ simplex α`, any function
`v : α → ℝ` taking values in `[m, m + B]` (`B ≥ 0`), and any `η : ℝ`,
`log (∑ a, q a * exp (-η * v a)) ≤ -η * (∑ a, q a * v a) + η ^ 2 * B ^ 2 / 8`. -/
private lemma hedge_log_sum_exp_le {α : Type*} [Fintype α] {q v : α → ℝ} (hq : q ∈ simplex α)
    {m B : ℝ} (hB : 0 ≤ B) (hv_lo : ∀ a, m ≤ v a) (hv_hi : ∀ a, v a ≤ m + B) (η : ℝ) :
    Real.log (∑ a, q a * Real.exp (-η * v a)) ≤
      -η * (∑ a, q a * v a) + η ^ 2 * B ^ 2 / 8 := by
  by_cases hB0 : B = 0
  · subst hB0
    have hconst (a : α) : v a = m := le_antisymm (by linarith [hv_hi a]) (hv_lo a)
    simp only [hconst, ← sum_mul, sum_eq_one_of_mem_simplex hq, one_mul,
      Real.log_exp, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, le_rfl]
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  let p : ℝ := (∑ a, q a * (v a - m)) / B
  have hp0 : 0 ≤ p := div_nonneg (sum_nonneg fun a _ ↦
    mul_nonneg (nonneg_of_mem_simplex hq a) (sub_nonneg.mpr (hv_lo a))) hBpos.le
  have hp1 : p ≤ 1 := (div_le_one hBpos).mpr <| by
    calc ∑ a, q a * (v a - m) ≤ ∑ a, q a * B :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by linarith [hv_hi a])
            (nonneg_of_mem_simplex hq a)
      _ = B := by rw [← sum_mul, sum_eq_one_of_mem_simplex hq, one_mul]
  let u : ℝ := -η * B
  have hexp_conv (a : α) : Real.exp (-η * (v a - m)) ≤
      1 - (v a - m) / B + ((v a - m) / B) * Real.exp u := by
    let t : ℝ := (v a - m) / B
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hv_lo a)) hBpos.le
    have ht1 : t ≤ 1 := (div_le_one hBpos).mpr (by linarith [hv_hi a])
    have harg : -η * (v a - m) = (1 - t) * 0 + t * u := by
      dsimp [t, u]; field_simp [hBpos.ne']; ring
    rw [harg]
    have hcv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ u) (sub_nonneg.mpr ht1) ht0
      (by ring : (1 - t) + t = 1)
    simpa [smul_eq_mul] using hcv
  have hsum_pos : 0 < ∑ a, q a * Real.exp (-η * (v a - m)) := by
    have hne : ∃ a, 0 < q a := by
      by_contra h; push Not at h
      have h0 : ∑ a, q a = 0 := sum_eq_zero fun a _ ↦
        le_antisymm (h a) (nonneg_of_mem_simplex hq a)
      linarith [sum_eq_one_of_mem_simplex hq]
    obtain ⟨a₀, ha₀⟩ := hne
    exact lt_of_lt_of_le (mul_pos ha₀ (Real.exp_pos _))
      (single_le_sum (fun a _ ↦ mul_nonneg (nonneg_of_mem_simplex hq a) (Real.exp_pos _).le)
        (mem_univ a₀))
  have hsum_le : ∑ a, q a * Real.exp (-η * (v a - m)) ≤ 1 - p + p * Real.exp u := by
    calc ∑ a, q a * Real.exp (-η * (v a - m))
        ≤ ∑ a, q a * (1 - (v a - m) / B + ((v a - m) / B) * Real.exp u) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hexp_conv a)
            (nonneg_of_mem_simplex hq a)
      _ = 1 - p + p * Real.exp u := by
          have hp_eq : ∑ a, q a * ((v a - m) / B) = p := by
            dsimp [p]; rw [sum_div]
            exact sum_congr rfl fun a _ ↦ by ring
          simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
            sum_eq_one_of_mem_simplex hq, hp_eq,
            show ∑ a, q a * ((v a - m) / B * Real.exp u) =
              (∑ a, q a * ((v a - m) / B)) * Real.exp u by
                rw [sum_mul]; exact sum_congr rfl fun a _ ↦ by ring]
  have hfactor : ∑ a, q a * Real.exp (-η * v a) =
      Real.exp (-η * m) * ∑ a, q a * Real.exp (-η * (v a - m)) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, mul_comm (Real.exp (-η * m)) (q a), mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hfactor, Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
  have hlog := (Real.log_le_log hsum_pos hsum_le).trans (log_bernoulli_mgf_le hp0 hp1 u)
  have hpm : -η * m + p * u = -η * ∑ a, q a * v a := by
    dsimp [p, u]
    have hsub : ∑ a, q a * (v a - m) = (∑ a, q a * v a) - m := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_eq_one_of_mem_simplex hq, one_mul]
    rw [hsub]; field_simp [hBpos.ne']; ring
  have hu2 : u ^ 2 / 8 = η ^ 2 * B ^ 2 / 8 := by dsimp [u]; ring
  linarith

/-- Self-contained Hedge (exponential weights) external-regret bound with per-round range `B t`. -/
private lemma hedge_per_round_range_regret_le {α : Type*} [Fintype α] [Nonempty α]
    (y : ℕ → α → ℝ) {η : ℝ} (hη : 0 < η) (B : ℕ → ℝ) (hB : ∀ t, 0 ≤ B t)
    (hrange : ∀ t a b, |y t a - y t b| ≤ B t) (T : ℕ) (aStar : α) :
    let w : ℕ → α → ℝ := fun t a ↦ Real.exp (-η * ∑ s ∈ range t, y s a)
    let q : ℕ → α → ℝ := fun t a ↦ w t a / ∑ b, w t b
    ∑ t ∈ range T, ((∑ a, q t a * y t a) - y t aStar) ≤
      Real.log (Fintype.card α : ℝ) / η + (η / 8) * ∑ t ∈ range T, (B t) ^ 2 := by
  intro w q
  have hZ_pos (t : ℕ) : 0 < ∑ b : α, w t b :=
    sum_pos (fun b _ ↦ Real.exp_pos _) univ_nonempty
  have hq_mem (t : ℕ) : q t ∈ simplex α := by
    refine mem_simplex.mpr ⟨fun a ↦ div_nonneg (Real.exp_pos _).le (hZ_pos t).le, ?_⟩
    dsimp [q]; rw [← sum_div, div_self (hZ_pos t).ne']
  have hstep (t : ℕ) :
      Real.log (∑ b, w (t + 1) b) - Real.log (∑ b, w t b) ≤
        -η * ∑ a, q t a * y t a + η ^ 2 * (B t) ^ 2 / 8 := by
    have hrat : (∑ b, w (t + 1) b) / (∑ b, w t b) = ∑ a, q t a * Real.exp (-η * y t a) := by
      rw [sum_div]
      refine sum_congr rfl fun a _ ↦ ?_
      dsimp [w, q]
      rw [sum_range_succ, mul_add, Real.exp_add, mul_div_right_comm]
    rw [← Real.log_div (hZ_pos (t + 1)).ne' (hZ_pos t).ne', hrat]
    let m := univ.inf' univ_nonempty (y t)
    have hlo (a : α) : m ≤ y t a := inf'_le (y t) (mem_univ a)
    have hhi (a : α) : y t a ≤ m + B t := by
      obtain ⟨a₀, _, ha₀⟩ := exists_mem_eq_inf' univ_nonempty (y t)
      have := (abs_le.mp (hrange t a a₀)).2
      linarith
    exact hedge_log_sum_exp_le (hq_mem t) (hB t) hlo hhi η
  have htel : Real.log (∑ b, w T b) - Real.log (Fintype.card α : ℝ) ≤
      ∑ t ∈ range T, (-η * ∑ a, q t a * y t a + η ^ 2 * (B t) ^ 2 / 8) := by
    induction T with
    | zero => simp [w]
    | succ t ih =>
      rw [sum_range_succ]
      linarith [hstep t]
  have hlow : -η * ∑ s ∈ range T, y s aStar ≤ Real.log (∑ b, w T b) := by
    have h1 : w T aStar ≤ ∑ b, w T b :=
      single_le_sum (f := w T) (fun b _ ↦ (Real.exp_pos _).le) (mem_univ aStar)
    calc -η * ∑ s ∈ range T, y s aStar
        = Real.log (w T aStar) := (Real.log_exp _).symm
      _ ≤ Real.log (∑ b, w T b) := Real.log_le_log (Real.exp_pos _) h1
  have hcomb : -η * ∑ s ∈ range T, y s aStar - Real.log (Fintype.card α : ℝ) ≤
      -η * ∑ t ∈ range T, ∑ a, q t a * y t a + (η ^ 2 / 8) * ∑ t ∈ range T, (B t) ^ 2 := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_div] at htel
    linarith [hlow, htel]
  have hmul : η * ∑ t ∈ range T, ((∑ a, q t a * y t a) - y t aStar) ≤
      Real.log (Fintype.card α : ℝ) + (η ^ 2 / 8) * ∑ t ∈ range T, (B t) ^ 2 := by
    simp only [sum_sub_distrib, mul_sub]
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul hη.le
  calc ∑ t ∈ range T, ((∑ a, q t a * y t a) - y t aStar)
      = η * (∑ t ∈ range T, ((∑ a, q t a * y t a) - y t aStar)) / η := by field_simp [hη.ne']
    _ ≤ (Real.log (Fintype.card α : ℝ) + (η ^ 2 / 8) * ∑ t ∈ range T, (B t) ^ 2) / η := hdiv
    _ = Real.log (Fintype.card α : ℝ) / η + (η / 8) * ∑ t ∈ range T, (B t) ^ 2 := by
        field_simp [hη.ne']

end HoeffdingLemma

section BlumMansourHedge

variable {α : Type*} [Fintype α] [Nonempty α]

/-- **Blum–Mansour + Hedge internal state**: at round `t`, maintains `|α|` independent Hedge
base learners `q_t(i, ·) ∈ Δ(α)` with learning rate `η`, plays the stationary distribution
`x_t = stationarySimplex Q_t`, and feeds learner `i` the scaled loss vector `x_t(i) • ℓ_t`. -/
noncomputable def blumMansourHedgeAux (ℓ : ℕ → α → ℝ) (η : ℝ) : ℕ → α → α → ℝ :=
  Nat.rec (fun _ _ ↦ 0) fun t L ↦
    let Q : α → α → ℝ := fun i j ↦
      Real.exp (-η * L i j) / ∑ b, Real.exp (-η * L i b)
    let x := stationarySimplex Q
    fun i j ↦ L i j + x i * ℓ t j

/-- Row-stochastic transition matrix of the `|α|` Hedge base learners at round `t`. -/
noncomputable def blumMansourHedgeKernel (ℓ : ℕ → α → ℝ) (η : ℝ) (t : ℕ) (i j : α) : ℝ :=
  Real.exp (-η * blumMansourHedgeAux ℓ η t i j) /
    ∑ b, Real.exp (-η * blumMansourHedgeAux ℓ η t i b)

/-- Strategy profile `x_t = stationarySimplex Q_t` played by Blum–Mansour + Hedge at round `t`. -/
noncomputable def blumMansourHedgeStrategy (ℓ : ℕ → α → ℝ) (η : ℝ) (t : ℕ) : α → ℝ :=
  stationarySimplex (blumMansourHedgeKernel ℓ η t)

/-- Each kernel row is a probability distribution on `α`. -/
@[folklore, nolint taxonomy]
lemma blumMansourHedgeKernel_mem (ℓ : ℕ → α → ℝ) (η : ℝ) (t : ℕ) (i : α) :
    blumMansourHedgeKernel ℓ η t i ∈ simplex α := by
  have hpos : 0 < ∑ b : α, Real.exp (-η * blumMansourHedgeAux ℓ η t i b) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  refine mem_simplex.mpr ⟨fun j ↦ div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  dsimp [blumMansourHedgeKernel]; rw [← sum_div, div_self hpos.ne']

/-- Every iterate of Blum–Mansour + Hedge lies in the simplex `Δ(α)`. -/
@[folklore, nolint taxonomy]
lemma blumMansourHedgeStrategy_mem (ℓ : ℕ → α → ℝ) (η : ℝ) (t : ℕ) :
    blumMansourHedgeStrategy ℓ η t ∈ simplex α :=
  stationarySimplex_mem (blumMansourHedgeKernel ℓ η t)

private lemma blumMansourHedgeAux_eq_sum (ℓ : ℕ → α → ℝ) (η : ℝ) (t : ℕ) (i j : α) :
    blumMansourHedgeAux ℓ η t i j =
      ∑ s ∈ range t, blumMansourHedgeStrategy ℓ η s i * ℓ s j := by
  induction t with
  | zero => simp [blumMansourHedgeAux]
  | succ t ih =>
    rw [sum_range_succ, ← ih]
    change blumMansourHedgeAux ℓ η t i j + blumMansourHedgeStrategy ℓ η t i * ℓ t j = _
    rfl

/-- **Blum–Mansour + Hedge fast swap-regret bound (`11.07`, `[blum2007]`).**
If per-round loss ranges are bounded by `D > 0` (`∀ t a b, |ℓ t a - ℓ t b| ≤ D`), `|α| ≥ 2`,
and `T ≥ 1`, then Blum–Mansour coupled with `|α|` Hedge base learners at the optimal learning rate
`η = √(8 |α| log |α| / T) / D` achieves cumulative swap regret at most
`D * √(|α| * T * log |α| / 2)` for **every** swap map `φ : α → α`.

This strictly improves the `|α| * D * √T` Regret Matching bound by `√(|α| / log |α|)` via the
key probability-simplex variance identity `∑ i, x_t(i)² ≤ ∑ i, x_t(i) = 1`.

This differs from `[blum2007]` Theorem 4 by proving the explicit finite-horizon constant
`1 / √2` with exact Hoeffding variance bound `η² B² / 8` and `stationarySimplex` fixed points. -/
@[main_result, cite blum2007 "Theorem 4 (Fast swap regret via Hedge base learners)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "D * sqrt(|A| * T * log(|A|) / 2) swap regret")]
theorem blum_mansour_hedge_swap_regret_le (ℓ : ℕ → α → ℝ)
    {D : ℝ} (hD : 0 < D) (hcard : 2 ≤ Fintype.card α)
    (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D)
    {T : ℕ} (hT : 1 ≤ T) (φ : α → α) :
    let η : ℝ := Real.sqrt (8 * (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) / T) / D
    swapRegret ℓ (blumMansourHedgeStrategy ℓ η) T φ ≤
      D * Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ) * Real.log (Fintype.card α : ℝ) / 2) := by
  intro η
  have hlog_pos : 0 < Real.log (Fintype.card α : ℝ) :=
    Real.log_pos (by exact_mod_cast hcard : (1 : ℝ) < Fintype.card α)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hApos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by positivity
  let x := blumMansourHedgeStrategy ℓ η
  let Q := blumMansourHedgeKernel ℓ η
  have hx_mem (t : ℕ) : x t ∈ simplex α := blumMansourHedgeStrategy_mem ℓ η t
  have hstat (t : ℕ) (j : α) : ∑ i, x t i * Q t i j = x t j :=
    stationarySimplex_eq (blumMansourHedgeKernel ℓ η t) (blumMansourHedgeKernel_mem ℓ η t) j
  rw [blumMansour_swap_regret_eq_sum ℓ x Q hstat T φ]
  have hbase (i : α) :
      ∑ t ∈ range T, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i)) ≤
        Real.log (Fintype.card α : ℝ) / η +
          (η / 8) * ∑ t ∈ range T, (x t i * D) ^ 2 := by
    let y : ℕ → α → ℝ := fun t j ↦ x t i * ℓ t j
    have hrange (t : ℕ) (a b : α) : |y t a - y t b| ≤ x t i * D := by
      dsimp [y]; rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg_of_mem_simplex (hx_mem t) i)]
      exact mul_le_mul_of_nonneg_left (hbound t a b) (nonneg_of_mem_simplex (hx_mem t) i)
    have hh := hedge_per_round_range_regret_le y hη_pos (fun t ↦ x t i * D)
      (fun t ↦ mul_nonneg (nonneg_of_mem_simplex (hx_mem t) i) hD.le) hrange T (φ i)
    have hq_eq (t : ℕ) (j : α) :
        Real.exp (-η * ∑ s ∈ range t, y s j) /
          ∑ b, Real.exp (-η * ∑ s ∈ range t, y s b) = Q t i j := by
      dsimp [Q, blumMansourHedgeKernel]
      simp_rw [blumMansourHedgeAux_eq_sum ℓ η t i]; rfl
    simpa only [hq_eq, y] using hh
  have hsum_sq_le : ∑ i : α, ∑ t ∈ range T, (x t i * D) ^ 2 ≤ (T : ℝ) * D ^ 2 := by
    rw [sum_comm]
    calc ∑ t ∈ range T, ∑ i : α, (x t i * D) ^ 2
        = ∑ t ∈ range T, (∑ i : α, (x t i) ^ 2) * D ^ 2 :=
          sum_congr rfl fun t _ ↦ by
            rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ t ∈ range T, (1 : ℝ) * D ^ 2 := by
          refine sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg D)
          calc ∑ i : α, (x t i) ^ 2 ≤ ∑ i : α, x t i :=
                sum_le_sum fun i _ ↦ by
                  have h0 := nonneg_of_mem_simplex (hx_mem t) i
                  have h1 := le_one_of_mem_simplex (hx_mem t) i
                  nlinarith
            _ = 1 := sum_eq_one_of_mem_simplex (hx_mem t)
      _ = (T : ℝ) * D ^ 2 := by simp
  have htot :
      ∑ i : α, ∑ t ∈ range T, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i)) ≤
        (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) / η +
          (η / 8) * ((T : ℝ) * D ^ 2) := by
    calc _ ≤ ∑ i : α, (Real.log (Fintype.card α : ℝ) / η +
              (η / 8) * ∑ t ∈ range T, (x t i * D) ^ 2) := sum_le_sum fun i _ ↦ hbase i
      _ = (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) / η +
            (η / 8) * ∑ i : α, ∑ t ∈ range T, (x t i * D) ^ 2 := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)) _
  refine htot.trans_eq ?_
  let r : ℝ := 8 * (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) / T
  have hr_pos : 0 < r := by positivity
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hη_eq : η = Real.sqrt r / D := rfl
  rw [hη_eq]
  have hsq_rhs : (Fintype.card α : ℝ) * (T : ℝ) * Real.log (Fintype.card α : ℝ) / 2 =
      ((T : ℝ) * Real.sqrt r / 4) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hr_pos.le]
    dsimp [r]; field_simp [hTpos.ne']; ring
  have hsqrt_eq :
      Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ) * Real.log (Fintype.card α : ℝ) / 2) =
        (T : ℝ) * Real.sqrt r / 4 := by
    rw [hsq_rhs, Real.sqrt_sq (by positivity)]
  rw [hsqrt_eq]
  have hterm1 : (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) / (Real.sqrt r / D) =
      D * ((T : ℝ) * Real.sqrt r / 8) := by
    have hsq := Real.sq_sqrt hr_pos.le
    dsimp [r] at hsq
    field_simp [hD.ne', hsqrt_pos.ne', hTpos.ne']
    nlinarith [hsq]
  rw [hterm1]; field_simp [hD.ne']; ring

/-- **Fast correlated equilibrium convergence via Blum–Mansour + Hedge (`11.07`, `[blum2007]`).**
When every player runs Blum–Mansour + Hedge independently against her realized expected loss
vectors `lossVector ℓ i (x s)` with `2 ≤ |A i| ≤ N` and loss range `D > 0`, the empirical joint
product distribution after `T ≥ 1` rounds is a `D * √(N * log N / (2 * T))`-approximate
correlated equilibrium (improving `N * D / √T` by `√(N / log N)`).

This differs from `[blum2007]` Corollary 5 by deriving the swap-regret bound directly from
`blum_mansour_hedge_swap_regret_le` on the coupled self-play sequence `x`. -/
@[main_result, cite blum2007 "Corollary 5 (Fast convergence to correlated equilibria)"
    (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := betterResponse) (mode := ergodic)
    (rate := "D * sqrt(N * log(N) / (2 * T)) correlated equilibrium")]
theorem blum_mansour_hedge_approx_correlated_equilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {D : ℝ} (hD : 0 < D)
    {N : ℕ} (hN_ge2 : 2 ≤ N) (hcard_ge2 : ∀ i, 2 ≤ Fintype.card (A i))
    (hN : ∀ i, Fintype.card (A i) ≤ N)
    (hbound : ∀ i x a b, |lossVector ℓ i x a - lossVector ℓ i x b| ≤ D)
    {T : ℕ} (hT : 1 ≤ T)
    (x : ℕ → ∀ i, A i → ℝ)
    (hx_eq : ∀ t i, x t i =
      blumMansourHedgeStrategy (fun s ↦ lossVector ℓ i (x s))
        (Real.sqrt (8 * (Fintype.card (A i) : ℝ) *
          Real.log (Fintype.card (A i) : ℝ) / T) / D) t) :
    IsApproxCorrelatedEquilibrium ℓ
      (D * Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ))))
      (averageDistribution (fun t ↦ productDistribution (x t)) T) := by
  have hx : ∀ t i, x t i ∈ simplex (A i) := fun t i ↦ by
    rw [hx_eq t i]; exact blumMansourHedgeStrategy_mem _ _ t
  have hprod : ∀ t, productDistribution (x t) ∈ simplex (∀ j, A j) :=
    fun t ↦ productDistribution_mem (hx t)
  rw [isApproxCorrelatedEquilibrium_averageDistribution_iff hprod (by omega)]
  intro i φ
  have hcongr : ∑ t ∈ range T, ∑ a, productDistribution (x t) a *
        (ℓ i a - ℓ i (deviate a i (φ (a i)))) =
      swapRegret (fun t ↦ lossVector ℓ i (x t)) (fun t ↦ x t i) T φ := by
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, sum_sub_distrib, sum_productDistribution_mul,
      sum_productDistribution_mul_deviate, expectedLoss_eq_sum_mul_lossVector]
  rw [hcongr]
  have hseq : (fun t ↦ x t i) =
      blumMansourHedgeStrategy (fun s ↦ lossVector ℓ i (x s))
        (Real.sqrt (8 * (Fintype.card (A i) : ℝ) *
          Real.log (Fintype.card (A i) : ℝ) / T) / D) := funext fun t ↦ hx_eq t i
  rw [hseq]
  have hswap := blum_mansour_hedge_swap_regret_le (fun s ↦ lossVector ℓ i (x s))
    hD (hcard_ge2 i) (fun t a b ↦ hbound i (x t) a b) hT φ
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlog_mono : Real.log (Fintype.card (A i) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr (hN i))
  have hlog_nn : 0 ≤ Real.log (Fintype.card (A i) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_pos.ne'))
  have harg_le : (Fintype.card (A i) : ℝ) * (T : ℝ) * Real.log (Fintype.card (A i) : ℝ) / 2 ≤
      (N : ℝ) * (T : ℝ) * Real.log (N : ℝ) / 2 := by
    have hc : (Fintype.card (A i) : ℝ) ≤ N := Nat.cast_le.mpr (hN i)
    have h1 := mul_le_mul hc hlog_mono hlog_nn (Nat.cast_nonneg _)
    nlinarith [hTpos]
  have hsqrt_le :
      Real.sqrt ((Fintype.card (A i) : ℝ) * (T : ℝ) * Real.log (Fintype.card (A i) : ℝ) / 2) ≤
        Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ))) * (T : ℝ) := by
    have heq : Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ))) * (T : ℝ) =
        Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (N : ℝ) / 2) := by
      have hlogN : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      have harg : (N : ℝ) * (T : ℝ) * Real.log (N : ℝ) / 2 =
          (N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ)) * (T : ℝ) ^ 2 := by
        field_simp [hTpos.ne']
      have hsqT : Real.sqrt ((T : ℝ) ^ 2) = (T : ℝ) := Real.sqrt_sq hTpos.le
      calc Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ))) * (T : ℝ)
          = Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ))) *
              Real.sqrt ((T : ℝ) ^ 2) := by rw [hsqT]
        _ = Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ)) * (T : ℝ) ^ 2) :=
              (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (N : ℝ) / 2) := by rw [← harg]
    rw [heq]
    exact Real.sqrt_le_sqrt harg_le
  refine hswap.trans ?_
  calc D * Real.sqrt ((Fintype.card (A i) : ℝ) * (T : ℝ) *
          Real.log (Fintype.card (A i) : ℝ) / 2)
      ≤ D * (Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ))) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hD.le
    _ = D * Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (2 * (T : ℝ))) * (T : ℝ) := by ring

/-- **General variance-sensitive Blum–Mansour black-box reduction (`11.07`, `[blum2007]`).**
For any sequence of row-stochastic matrices `Q t` with stationary distributions `x t`, if each
base learner `i` achieves external regret at most `C * √(∑ t < T, x t i)` on the scaled loss
vectors `x t i • ℓ t`, then Cauchy–Schwarz over `i ∈ α` yields the action-optimal
`C * √(|α| * T)` swap-regret bound.

This differs from `[blum2007]` Theorem 2 by stating the exact Cauchy–Schwarz lifting from
probability-weighted `L²` base-learner regret bounds to swap regret. -/
@[main_result, cite blum2007 "Theorem 2 (Black-box external-to-swap reduction)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "C * sqrt(|A| * T) swap regret")]
theorem blum_mansour_blackbox_swap_regret_le (ℓ : ℕ → α → ℝ)
    (x : ℕ → α → ℝ) (hx : ∀ t, x t ∈ simplex α)
    (Q : ℕ → α → α → ℝ) (hstat : ∀ t j, ∑ i, x t i * Q t i j = x t j)
    {C : ℝ} (hC : 0 ≤ C) (T : ℕ)
    (hreg : ∀ i j,
      ∑ t ∈ range T, ((∑ b, Q t i b * (x t i * ℓ t b)) - x t i * ℓ t j) ≤
        C * Real.sqrt (∑ t ∈ range T, x t i))
    (φ : α → α) :
    swapRegret ℓ x T φ ≤ C * Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ)) := by
  rw [blumMansour_swap_regret_eq_sum ℓ x Q hstat T φ]
  have h1 : ∑ i : α, ∑ t ∈ range T, ((∑ b, Q t i b * (x t i * ℓ t b)) - x t i * ℓ t (φ i)) ≤
      C * ∑ i : α, Real.sqrt (∑ t ∈ range T, x t i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ hreg i (φ i)
  have hcs : (∑ i : α, Real.sqrt (∑ t ∈ range T, x t i)) ^ 2 ≤
      (Fintype.card α : ℝ) * (T : ℝ) := by
    have hnn : 0 ≤ ∑ i : α,
        ((Fintype.card α : ℝ) * Real.sqrt (∑ t ∈ range T, x t i) -
          ∑ j : α, Real.sqrt (∑ t ∈ range T, x t j)) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hexp : ∑ i : α,
        ((Fintype.card α : ℝ) * Real.sqrt (∑ t ∈ range T, x t i) -
          ∑ j : α, Real.sqrt (∑ t ∈ range T, x t j)) ^ 2 =
        (Fintype.card α : ℝ) *
          ((Fintype.card α : ℝ) * ∑ i : α, (Real.sqrt (∑ t ∈ range T, x t i)) ^ 2 -
            (∑ i : α, Real.sqrt (∑ t ∈ range T, x t i)) ^ 2) := by
      simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
        sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [hexp] at hnn
    have hsq := nonneg_of_mul_nonneg_right hnn hcard_pos
    have hsum_x : ∑ i : α, (Real.sqrt (∑ t ∈ range T, x t i)) ^ 2 = (T : ℝ) := by
      calc ∑ i : α, (Real.sqrt (∑ t ∈ range T, x t i)) ^ 2
          = ∑ i : α, ∑ t ∈ range T, x t i := sum_congr rfl fun i _ ↦
              Real.sq_sqrt (sum_nonneg fun t _ ↦ nonneg_of_mem_simplex (hx t) i)
        _ = ∑ t ∈ range T, ∑ i : α, x t i := sum_comm
        _ = ∑ _t ∈ range T, (1 : ℝ) := sum_congr rfl fun t _ ↦ sum_eq_one_of_mem_simplex (hx t)
        _ = (T : ℝ) := by simp
    rw [hsum_x] at hsq
    linarith
  have hsqrt_bd : ∑ i : α, Real.sqrt (∑ t ∈ range T, x t i) ≤
      Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ)) := by
    have hnn : 0 ≤ ∑ i : α, Real.sqrt (∑ t ∈ range T, x t i) :=
      sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    exact (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).mp
      (hcs.trans_eq (Real.sq_sqrt (by positivity)).symm)
  exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_bd hC)

/-- **Approximate fixed-point perturbation bound for Blum–Mansour swap regret (`11.07`,
`[blum2007]`).**
If `Q t` is row-stochastic and `x t ∈ Δ(α)` is an `ε t`-approximate stationary distribution in `L¹`
(`∑ j, |x t j - ∑ i, x t i * Q t i j| ≤ ε t`), and each round loss has range at most `D ≥ 0`
(`∀ t a b, |ℓ t a - ℓ t b| ≤ D`), then the swap regret against any `φ : α → α` exceeds the sum of
base-learner external regrets by at most `(D / 2) * ∑ t < T, ε t`.

The sharp factor `1 / 2` comes from midpoint centering `m t = (min ℓ t + max ℓ t) / 2` using the
mass-conservation identity `∑ j, (x t j - ∑ i, x t i * Q t i j) = 0`.

This differs from `[blum2007]` Theorem 2 by relaxing exact stationarity `x_t Q_t = x_t` to an
arbitrary `L¹` defect `ε_t` with the sharp midpoint-centered constant `D / 2`. -/
@[main_result, cite blum2007 "Theorem 2 (Approximate stationary distribution stability)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "sum_i ExtReg_i + (D / 2) * sum_t eps_t swap regret")]
theorem approx_fixed_point_swap_regret_le (ℓ : ℕ → α → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D)
    (x : ℕ → α → ℝ) (hx : ∀ t, x t ∈ simplex α)
    (Q : ℕ → α → α → ℝ) (hQ : ∀ t i, Q t i ∈ simplex α)
    (ε : ℕ → ℝ) (hfp : ∀ t, ∑ j, |x t j - ∑ i, x t i * Q t i j| ≤ ε t)
    (T : ℕ) (φ : α → α) :
    swapRegret ℓ x T φ ≤
      (∑ i : α, ∑ t ∈ range T, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i))) +
        (D / 2) * ∑ t ∈ range T, ε t := by
  have hround (t : ℕ) :
      (∑ a, x t a * (ℓ t a - ℓ t (φ a))) ≤
        (∑ i : α, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i))) +
          (D / 2) * ε t := by
    let lo : ℝ := univ.inf' univ_nonempty (ℓ t)
    let hi : ℝ := univ.sup' univ_nonempty (ℓ t)
    let mid : ℝ := (lo + hi) / 2
    have hhi_lo : hi - lo ≤ D := by
      obtain ⟨a₁, _, ha₁⟩ := exists_mem_eq_sup' univ_nonempty (ℓ t)
      obtain ⟨a₀, _, ha₀⟩ := exists_mem_eq_inf' univ_nonempty (ℓ t)
      have := (abs_le.mp (hbound t a₁ a₀)).2
      linarith
    have hdev (j : α) : |ℓ t j - mid| ≤ D / 2 := by
      have h1 : lo ≤ ℓ t j := inf'_le (ℓ t) (mem_univ j)
      have h2 : ℓ t j ≤ hi := le_sup' (ℓ t) (mem_univ j)
      exact abs_le.mpr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    let δ : α → ℝ := fun j ↦ x t j - ∑ i, x t i * Q t i j
    have hδ_sum : ∑ j : α, δ j = 0 := by
      simp only [δ, sum_sub_distrib, sum_eq_one_of_mem_simplex (hx t)]
      have hswap_sum : ∑ j : α, ∑ i : α, x t i * Q t i j = 1 := by
        rw [sum_comm]
        calc ∑ i : α, ∑ j : α, x t i * Q t i j
            = ∑ i : α, x t i * ∑ j : α, Q t i j := sum_congr rfl fun i _ ↦ (mul_sum ..).symm
          _ = ∑ i : α, x t i := sum_congr rfl fun i _ ↦ by
                rw [sum_eq_one_of_mem_simplex (hQ t i), mul_one]
          _ = 1 := sum_eq_one_of_mem_simplex (hx t)
      linarith
    have hdiff_eq : (∑ a, x t a * (ℓ t a - ℓ t (φ a))) -
        (∑ i : α, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i))) =
        ∑ j : α, δ j * (ℓ t j - mid) := by
      have hbase_eq :
          ∑ i : α, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i)) =
            (∑ j : α, (∑ i : α, x t i * Q t i j) * ℓ t j) - ∑ i : α, x t i * ℓ t (φ i) := by
        rw [sum_sub_distrib]
        congr 1
        simp_rw [show ∀ i j, Q t i j * (x t i * ℓ t j) = (x t i * Q t i j) * ℓ t j by
          intro i j; ring]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ (sum_mul ..).symm
      rw [hbase_eq]
      have hmid_zero : ∑ j : α, δ j * mid = 0 := by rw [← sum_mul, hδ_sum, zero_mul]
      calc (∑ a, x t a * (ℓ t a - ℓ t (φ a))) -
            ((∑ j : α, (∑ i : α, x t i * Q t i j) * ℓ t j) - ∑ i : α, x t i * ℓ t (φ i))
          = (∑ j : α, δ j * ℓ t j) - ∑ j : α, δ j * mid := by
              rw [hmid_zero, sub_zero]
              simp only [mul_sub, sum_sub_distrib, δ, sub_mul]
              ring
        _ = ∑ j : α, δ j * (ℓ t j - mid) := by
              rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
    have herr_le : ∑ j : α, δ j * (ℓ t j - mid) ≤ (D / 2) * ε t := by
      calc ∑ j : α, δ j * (ℓ t j - mid)
          ≤ ∑ j : α, |δ j| * (D / 2) := sum_le_sum fun j _ ↦ by
              calc δ j * (ℓ t j - mid)
                  ≤ |δ j * (ℓ t j - mid)| := le_abs_self _
                _ = |δ j| * |ℓ t j - mid| := abs_mul _ _
                _ ≤ |δ j| * (D / 2) := mul_le_mul_of_nonneg_left (hdev j) (abs_nonneg _)
        _ = (D / 2) * ∑ j : α, |δ j| := by rw [← sum_mul]; ring
        _ ≤ (D / 2) * ε t := mul_le_mul_of_nonneg_left (hfp t) (by linarith)
    linarith
  dsimp only [swapRegret]
  calc ∑ t ∈ range T, ∑ a, x t a * (ℓ t a - ℓ t (φ a))
      ≤ ∑ t ∈ range T, ((∑ i : α, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i))) +
          (D / 2) * ε t) := sum_le_sum fun t _ ↦ hround t
    _ = (∑ i : α, ∑ t ∈ range T, ((∑ j, Q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i))) +
          (D / 2) * ∑ t ∈ range T, ε t := by
          rw [sum_add_distrib, ← mul_sum, sum_comm]

/-- **Multi-epoch restarted Blum–Mansour + Hedge strategy (`11.07`, `[dagan2024]`).**
On horizon `T = M * m`, restarts a fresh Blum–Mansour + Hedge instance at the start of every
epoch `b` of length `m` using the epoch's own loss-range bound `D_blk b > 0`. -/
noncomputable def epochBlumMansourHedge (ℓ : ℕ → α → ℝ) (m : ℕ) (D_blk : ℕ → ℝ) (t : ℕ) : α → ℝ :=
  let b := t / m
  let r := t % m
  let η := Real.sqrt (8 * (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) / m) / D_blk b
  blumMansourHedgeStrategy (fun s ↦ ℓ (b * m + s)) η r

/-- **Multi-epoch local-range swap-regret bound (`11.07`, `[dagan2024]`).**
For any horizon `T = M * m` (`m ≥ 1`) and `|α| ≥ 2`, restarting Blum–Mansour + Hedge on each
epoch `b < M` with local loss-range bound `D_blk b > 0`
(`∀ r < m, ∀ a c, |ℓ (b * m + r) a - ℓ (b * m + r) c| ≤ D_blk b`) guarantees cumulative swap
regret at most `(∑ b < M, D_blk b) * √(|α| * m * log |α| / 2)`. In particular, when all epochs
share uniform range `D`, this gives `D * √(M * |α| * T * log |α| / 2)`, and when losses vary
slowly inside each epoch (`D_blk b ≪ D`), it strictly improves the global-range bound.

This differs from `[dagan2024]` Section 3 by proving the exact local-range epoch-restarted
Blum–Mansour + Hedge bound directly via `blum_mansour_hedge_swap_regret_le`. -/
@[main_result, cite dagan2024 "Section 3 (Multi-epoch local-range swap-regret reduction)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "(sum_b D_b) * sqrt(|A| * m * log(|A|) / 2) swap regret")]
theorem multi_epoch_blum_mansour_hedge_swap_regret_le (ℓ : ℕ → α → ℝ)
    {M m : ℕ} (hm : 1 ≤ m) (hcard : 2 ≤ Fintype.card α)
    (D_blk : ℕ → ℝ) (hD_pos : ∀ b < M, 0 < D_blk b)
    (hbound : ∀ b < M, ∀ r < m, ∀ a c, |ℓ (b * m + r) a - ℓ (b * m + r) c| ≤ D_blk b)
    (φ : α → α) :
    swapRegret ℓ (epochBlumMansourHedge ℓ m D_blk) (M * m) φ ≤
      (∑ b ∈ range M, D_blk b) *
        Real.sqrt ((Fintype.card α : ℝ) * (m : ℝ) * Real.log (Fintype.card α : ℝ) / 2) := by
  have hm_pos : 0 < m := by omega
  have hsplit : ∀ k : ℕ,
      swapRegret ℓ (epochBlumMansourHedge ℓ m D_blk) (k * m) φ =
        ∑ b ∈ range k, ∑ r ∈ range m,
          ∑ a, epochBlumMansourHedge ℓ m D_blk (b * m + r) a *
            (ℓ (b * m + r) a - ℓ (b * m + r) (φ a)) := by
    intro k
    induction k with
    | zero => simp [swapRegret]
    | succ k ih =>
      rw [sum_range_succ, ← ih]
      dsimp [swapRegret]
      rw [show (k + 1) * m = k * m + m by ring, sum_range_add]
  rw [hsplit M, sum_mul]
  refine sum_le_sum fun b hb ↦ ?_
  have hbM : b < M := mem_range.mp hb
  let ℓ_b : ℕ → α → ℝ := fun r ↦ if r < m then ℓ (b * m + r) else fun _ ↦ 0
  have hbd_b : ∀ r a c, |ℓ_b r a - ℓ_b r c| ≤ D_blk b := fun r a c ↦ by
    dsimp [ℓ_b]
    split_ifs with hr
    · exact hbound b hbM r hr a c
    · simp [(hD_pos b hbM).le]
  let η_b : ℝ := Real.sqrt (8 * (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) / m) / D_blk b
  have haux_eq : ∀ r ≤ m,
      blumMansourHedgeAux (fun s ↦ ℓ (b * m + s)) η_b r = blumMansourHedgeAux ℓ_b η_b r := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hrm : r < m := by omega
      have hih := ih hrm.le
      have hℓ_eq : ℓ (b * m + r) = ℓ_b r := by simp [ℓ_b, hrm]
      have hstep (f : ℕ → α → ℝ) (k : ℕ) :
          blumMansourHedgeAux f η_b (k + 1) =
            fun i j ↦ blumMansourHedgeAux f η_b k i j +
              blumMansourHedgeStrategy f η_b k i * f k j := rfl
      rw [hstep, hstep, hih]
      have hK_eq : blumMansourHedgeStrategy (fun s ↦ ℓ (b * m + s)) η_b r =
          blumMansourHedgeStrategy ℓ_b η_b r := by
        have hk : blumMansourHedgeKernel (fun s ↦ ℓ (b * m + s)) η_b r =
            blumMansourHedgeKernel ℓ_b η_b r := by
          funext i j; simp only [blumMansourHedgeKernel, hih]
        dsimp only [blumMansourHedgeStrategy]; rw [hk]
      rw [hK_eq, hℓ_eq]
  have hstrat_eq : ∀ r ∈ range m,
      epochBlumMansourHedge ℓ m D_blk (b * m + r) = blumMansourHedgeStrategy ℓ_b η_b r := by
    intro r hr
    have hrm : r < m := mem_range.mp hr
    have hdiv : (b * m + r) / m = b := by
      rw [mul_comm b m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hrm, add_zero]
    have hmod : (b * m + r) % m = r := by
      rw [mul_comm b m, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
    have haux_fn : blumMansourHedgeAux (fun s ↦ ℓ (b * m + s)) η_b r =
        blumMansourHedgeAux ℓ_b η_b r := haux_eq r hrm.le
    dsimp only [epochBlumMansourHedge]
    rw [hdiv, hmod]
    have hK_eq : blumMansourHedgeKernel (fun s ↦ ℓ (b * m + s)) η_b r =
        blumMansourHedgeKernel ℓ_b η_b r := by
      funext i j; simp only [blumMansourHedgeKernel, haux_fn]
    change stationarySimplex (blumMansourHedgeKernel (fun s ↦ ℓ (b * m + s)) η_b r) =
      stationarySimplex (blumMansourHedgeKernel ℓ_b η_b r)
    rw [hK_eq]
  have hsum_eq :
      ∑ r ∈ range m, ∑ a, epochBlumMansourHedge ℓ m D_blk (b * m + r) a *
          (ℓ (b * m + r) a - ℓ (b * m + r) (φ a)) =
        swapRegret ℓ_b (blumMansourHedgeStrategy ℓ_b η_b) m φ := by
    dsimp only [swapRegret]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrm : r < m := mem_range.mp hr
    rw [hstrat_eq r hr]
    have hℓ_eq : ℓ (b * m + r) = ℓ_b r := by simp [ℓ_b, hrm]
    rw [hℓ_eq]
  rw [hsum_eq]
  exact blum_mansour_hedge_swap_regret_le ℓ_b (hD_pos b hbM) hcard hbd_b hm φ

end BlumMansourHedge

end OptimizationDynamics.Game
