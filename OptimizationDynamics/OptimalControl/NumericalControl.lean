/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.OpenLoop
import Mathlib.MeasureTheory.Function.Floor
import OptimizationDynamics.Meta.Provenance

/-!
# Direct and indirect numerical optimal control

Error bounds, value convergence, and control accumulation for direct piecewise-constant forward
Euler transcription of finite-horizon Bolza optimal control problems in arbitrary complete real
Banach spaces, together with sensitivity and quadratic Newton convergence for indirect shooting on
two-point boundary-value problems.

## Main definitions

* `OptimizationDynamics.OptimalControl.eulerGridPoint`: uniform grid nodes `a + k (b - a) / N`.
* `OptimizationDynamics.OptimalControl.eulerState`: explicit forward Euler state recursion.
* `OptimizationDynamics.OptimalControl.piecewiseConstControl`: step control associated with discrete
  control values `w : ℕ → U`.
* `OptimizationDynamics.OptimalControl.eulerBolzaCost`: direct-transcription discrete Bolza
  objective.
* `OptimizationDynamics.OptimalControl.shootingResidual`: terminal transversality residual of an
  indirect shooting map.
* `OptimizationDynamics.OptimalControl.newtonShootingStep`: exact Newton shooting update.

## Main results

* `OptimizationDynamics.OptimalControl.euler_state_error_le`: explicit `O(h)` global forward Euler
  state error bound via discrete Gronwall inequality in arbitrary complete real Banach spaces.
* `OptimizationDynamics.OptimalControl.euler_bolza_cost_error_le`: explicit `O(h)` Bolza cost
  consistency error between the continuous reduced objective and direct Euler transcription.
* `OptimizationDynamics.OptimalControl.direct_transcription_value_convergence`: value convergence
  `J_N^* → J^*` for direct piecewise-constant Euler transcription.
* `OptimizationDynamics.OptimalControl.direct_transcription_strong_accumulation`: quantitative
  `L²` strong control accumulation under quadratic growth around an optimal control.
* `OptimizationDynamics.OptimalControl.indirect_shooting_sensitivity`: exact Fréchet derivative
  representation and remainder bound for the indirect shooting residual.
* `OptimizationDynamics.OptimalControl.indirect_shooting_newton_convergence`: local quadratic
  convergence of Newton shooting iterations to a regular root of the TPBVP residual.

## References

* J. T. Betts, *Practical Methods for Optimal Control and Estimation Using Nonlinear Programming*,
  2nd ed., SIAM (2010) `[betts2010]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamics
namespace OptimalControl

section DirectTranscription

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Step size `h = (b - a) / N` of a uniform `N`-interval grid on `[a, b]`. -/
def eulerStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / N

/-- Grid point `t_k = a + k * h` of a uniform `N`-interval grid on `[a, b]`. -/
def eulerGridPoint (a b : ℝ) (N k : ℕ) : ℝ := a + (k : ℝ) * eulerStep a b N

theorem eulerGridPoint_zero (a b : ℝ) (N : ℕ) : eulerGridPoint a b N 0 = a := by
  simp [eulerGridPoint]

theorem eulerGridPoint_self (a b : ℝ) {N : ℕ} (hN : 0 < N) : eulerGridPoint a b N N = b := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  simp [eulerGridPoint, eulerStep, mul_div_cancel₀ _ hne]

theorem eulerGridPoint_succ (a b : ℝ) (N k : ℕ) :
    eulerGridPoint a b N (k + 1) = eulerGridPoint a b N k + eulerStep a b N := by
  simp [eulerGridPoint, Nat.cast_add, Nat.cast_one]; ring

theorem eulerStep_nonneg {a b : ℝ} (hab : a ≤ b) (N : ℕ) : 0 ≤ eulerStep a b N :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)

theorem eulerStep_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) : 0 < eulerStep a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

theorem eulerGridPoint_mem_Icc {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hk : k ≤ N) :
    eulerGridPoint a b N k ∈ Icc a b := by
  have hh : 0 ≤ eulerStep a b N := eulerStep_nonneg hab N
  constructor
  · simp only [eulerGridPoint, le_add_iff_nonneg_right]
    exact mul_nonneg (Nat.cast_nonneg k) hh
  · rcases N.eq_zero_or_pos with rfl | hN
    · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0; simpa [eulerGridPoint] using hab
    · calc eulerGridPoint a b N k
          ≤ eulerGridPoint a b N N := by
            simp only [eulerGridPoint, add_le_add_iff_left]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh
        _ = b := eulerGridPoint_self a b hN

/-- Explicit forward Euler state recursion for discrete control values `w : ℕ → U`. -/
def eulerState (f : ℝ → E → U → E) (x₀ : E) (a b : ℝ) (N : ℕ) (w : ℕ → U) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    let yk := eulerState f x₀ a b N w k
    yk + eulerStep a b N • f (eulerGridPoint a b N k) yk (w k)

/-- Piecewise-constant control on `[a, b]` taking value `w k` on `[t_k, t_{k+1})`. -/
def piecewiseConstControl (a b : ℝ) (N : ℕ) (w : ℕ → U) (t : ℝ) : U :=
  let h := eulerStep a b N
  let k := min (Nat.floor ((t - a) / h)) (N - 1)
  w k

theorem measurable_piecewiseConstControl [MeasurableSpace U] (a b : ℝ) (N : ℕ) (w : ℕ → U) :
    Measurable (piecewiseConstControl a b N w) := by
  have hfloor : Measurable (fun t : ℝ ↦ Nat.floor ((t - a) / eulerStep a b N)) :=
    Nat.measurable_floor.comp ((measurable_id.sub_const a).div_const _)
  have hmin : Measurable (fun t : ℝ ↦ min (Nat.floor ((t - a) / eulerStep a b N)) (N - 1)) :=
    hfloor.min measurable_const
  exact (measurable_of_countable w).comp hmin

theorem piecewiseConstControl_eq_on {a b : ℝ} (hab : a < b) {N k : ℕ} (hN : 0 < N)
    (hk : k < N) (w : ℕ → U) {t : ℝ}
    (ht : t ∈ Ico (eulerGridPoint a b N k) (eulerGridPoint a b N (k + 1))) :
    piecewiseConstControl a b N w t = w k := by
  have hh : 0 < eulerStep a b N := eulerStep_pos hab hN
  have hlo : (k : ℝ) ≤ (t - a) / eulerStep a b N := by
    rw [le_div_iff₀ hh]
    have := ht.1
    simp only [eulerGridPoint] at this
    linarith
  have hhi : (t - a) / eulerStep a b N < (k + 1 : ℕ) := by
    rw [div_lt_iff₀ hh]
    have h2 := ht.2
    simp only [eulerGridPoint, Nat.cast_add, Nat.cast_one] at h2 ⊢
    linarith
  have hfl : Nat.floor ((t - a) / eulerStep a b N) = k :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo)).mpr ⟨hlo, by simpa using hhi⟩
  simp only [piecewiseConstControl, hfl, min_eq_left (by omega : k ≤ N - 1)]

theorem piecewiseConstControl_mem {U_set : Set U} (a b : ℝ) (N : ℕ) {w : ℕ → U}
    (hw : ∀ k < N, w k ∈ U_set) (hN : 0 < N) (t : ℝ) :
    piecewiseConstControl a b N w t ∈ U_set := by
  exact hw _ (lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.one_pos))

/-- Direct-transcription forward Euler Bolza cost functional. -/
def eulerBolzaCost (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    (x₀ : E) (a b : ℝ) (N : ℕ) (w : ℕ → U) : ℝ :=
  let y := eulerState f x₀ a b N w
  Φ (y N) + ∑ k ∈ Finset.range N,
    eulerStep a b N * L (eulerGridPoint a b N k) (y k) (w k)

/-- Discrete Gronwall inequality for nonnegative step recurrences
`e (k + 1) ≤ (1 + h * L) * e k + C * h^2`. -/
private theorem discrete_gronwall_le {N : ℕ} {e : ℕ → ℝ} {h L C : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C) (he0 : e 0 = 0)
    (hstep : ∀ k < N, e (k + 1) ≤ (1 + h * L) * e k + C * h ^ 2) :
    ∀ k ≤ N, e k ≤ C * (k * h) * h * Real.exp (L * (k * h)) := by
  intro k hk
  induction k with
  | zero => simp [he0]
  | succ m ih =>
    have hm : m ≤ N := by omega
    have ih' := ih hm
    have h1 : 1 + h * L ≤ Real.exp (h * L) := by linarith [Real.add_one_le_exp (h * L)]
    have hnonneg_e : 0 ≤ C * (m * h) * h * Real.exp (L * (m * h)) := by positivity
    have hpow : 1 ≤ Real.exp (L * ((m + 1 : ℕ) * h)) :=
      Real.one_le_exp (by positivity)
    calc e (m + 1)
        ≤ (1 + h * L) * e m + C * h ^ 2 := hstep m (by omega)
      _ ≤ Real.exp (h * L) * (C * (m * h) * h * Real.exp (L * (m * h))) +
            C * h ^ 2 * Real.exp (L * ((m + 1 : ℕ) * h)) := by
          refine add_le_add ?_ ?_
          · calc (1 + h * L) * e m
                ≤ (1 + h * L) * (C * (m * h) * h * Real.exp (L * (m * h))) :=
                  mul_le_mul_of_nonneg_left ih' (by positivity)
              _ ≤ Real.exp (h * L) * (C * (m * h) * h * Real.exp (L * (m * h))) :=
                  mul_le_mul_of_nonneg_right h1 hnonneg_e
          · exact le_mul_of_one_le_right (by positivity) hpow
      _ = C * ((m + 1 : ℕ) * h) * h * Real.exp (L * ((m + 1 : ℕ) * h)) := by
          have hexp : Real.exp (h * L) * Real.exp (L * (m * h)) =
              Real.exp (L * ((m + 1 : ℕ) * h)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc Real.exp (h * L) * (C * (m * h) * h * Real.exp (L * (m * h))) +
                C * h ^ 2 * Real.exp (L * ((m + 1 : ℕ) * h))
              = C * (m * h) * h * (Real.exp (h * L) * Real.exp (L * (m * h))) +
                C * h ^ 2 * Real.exp (L * ((m + 1 : ℕ) * h)) := by ring
            _ = C * (m * h) * h * Real.exp (L * ((m + 1 : ℕ) * h)) +
                C * h ^ 2 * Real.exp (L * ((m + 1 : ℕ) * h)) := by rw [hexp]
            _ = C * ((m + 1 : ℕ) * h) * h * Real.exp (L * ((m + 1 : ℕ) * h)) := by
                push_cast; ring

/-- **Global `O(h)` error bound for direct forward Euler transcription.** In any complete real
Banach space `E`, if `f` is bounded by `M` and Lipschitz in time (constant `L_t`) and state
(constant `L_x`), and `x` is the exact integral trajectory driven by `piecewiseConstControl w`,
then at every grid point `t_k`,
`‖eulerState k - x (t_k)‖ ≤ (L_t + L_x * M) * (b - a) * exp (L_x * (b - a)) * h`
(adapted from [betts2010], Section 4.1). This differs from the smooth-control tableau analysis by
proving the explicit bound directly for piecewise-constant controls in arbitrary Banach spaces. -/
@[main_result, cite betts2010 "Section 4.1" (relation := adapted)]
theorem euler_state_error_le
    (f : ℝ → E → U → E) (x₀ : E) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (w : ℕ → U) (x : ℝ → E)
    {M L_t L_x : ℝ} (hM : 0 ≤ M) (hLt : 0 ≤ L_t) (hLx : 0 ≤ L_x)
    (hbound : ∀ t ∈ Icc a b, ∀ y : E, ∀ u : U, ‖f t y u‖ ≤ M)
    (hlip : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ y z : E, ∀ u : U,
      ‖f t y u - f s z u‖ ≤ L_t * |t - s| + L_x * ‖y - z‖)
    (hx0 : x a = x₀)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      x t - x s = ∫ r in s..t, f r (x r) (piecewiseConstControl a b N w r))
    (hx_int : ∀ k < N, IntervalIntegrable
      (fun r ↦ f r (x r) (piecewiseConstControl a b N w r)) volume
      (eulerGridPoint a b N k) (eulerGridPoint a b N (k + 1))) :
    let h := eulerStep a b N
    let C := (L_t + L_x * M) * (b - a) * Real.exp (L_x * (b - a))
    ∀ k ≤ N, ‖eulerState f x₀ a b N w k - x (eulerGridPoint a b N k)‖ ≤ C * h := by
  intro h C
  have hh_pos : 0 < h := eulerStep_pos hab hN
  have hh_nn : 0 ≤ h := le_of_lt hh_pos
  let y := eulerState f x₀ a b N w
  let e : ℕ → ℝ := fun k ↦ ‖y k - x (eulerGridPoint a b N k)‖
  have he0 : e 0 = 0 := by
    simp [e, y, eulerState, eulerGridPoint_zero, hx0]
  -- Exact Lipschitz bound on `x` along `[a, b]`.
  have hx_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖x t - x s‖ ≤ M * (t - s) := by
    intro s hs t ht hst
    rw [hx_eq s hs t ht hst]
    calc ‖∫ r in s..t, f r (x r) (piecewiseConstControl a b N w r)‖
        ≤ M * |t - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
            rw [uIoc_of_le hst] at hr
            exact hbound r ⟨le_trans hs.1 (le_of_lt hr.1), le_trans hr.2 ht.2⟩ _ _
      _ = M * (t - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  have hstep : ∀ k < N, e (k + 1) ≤ (1 + h * L_x) * e k + (L_t + L_x * M) * h ^ 2 := by
    intro k hk
    let tk := eulerGridPoint a b N k
    let tk1 := eulerGridPoint a b N (k + 1)
    have htk_mem : tk ∈ Icc a b := eulerGridPoint_mem_Icc (le_of_lt hab) (le_of_lt hk)
    have htk1_mem : tk1 ∈ Icc a b := eulerGridPoint_mem_Icc (le_of_lt hab) hk
    have hlen : tk1 - tk = h := by simp [tk, tk1, eulerGridPoint_succ, h]
    have htk_le : tk ≤ tk1 := by linarith
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ f tk (y k) (w k)) volume tk tk1 :=
      intervalIntegrable_const
    have hdiff_eq : y (k + 1) - x tk1 = (y k - x tk) +
        ∫ r in tk..tk1, (f tk (y k) (w k) - f r (x r) (piecewiseConstControl a b N w r)) := by
      have h1 : y (k + 1) = y k + h • f tk (y k) (w k) := rfl
      have h2 : x tk1 = x tk + ∫ r in tk..tk1, f r (x r) (piecewiseConstControl a b N w r) :=
        eq_add_of_sub_eq' (hx_eq tk htk_mem tk1 htk1_mem htk_le)
      rw [h1, h2, intervalIntegral.integral_sub hconst_int (hx_int k hk),
        intervalIntegral.integral_const, hlen]
      abel
    have htrunc : ‖∫ r in tk..tk1,
        (f tk (y k) (w k) - f r (x r) (piecewiseConstControl a b N w r))‖ ≤
        h * L_x * e k + (L_t + L_x * M) * h ^ 2 := by
      have hbd : ∀ r ∈ Ioo tk tk1,
          ‖f tk (y k) (w k) - f r (x r) (piecewiseConstControl a b N w r)‖ ≤
            L_x * e k + (L_t + L_x * M) * h := by
        intro r hr
        have hr_mem : r ∈ Icc a b :=
          ⟨le_trans htk_mem.1 (le_of_lt hr.1), le_trans (le_of_lt hr.2) htk1_mem.2⟩
        have hpc : piecewiseConstControl a b N w r = w k :=
          piecewiseConstControl_eq_on hab hN hk w ⟨le_of_lt hr.1, hr.2⟩
        rw [hpc]
        have h1 := hlip tk htk_mem r hr_mem (y k) (x r) (w k)
        have h2 : |tk - r| ≤ h := by
          rw [abs_of_neg (by linarith [hr.1])]; linarith [hr.2, hlen]
        have h3 : ‖y k - x r‖ ≤ e k + ‖x tk - x r‖ := by
          calc ‖y k - x r‖ = ‖(y k - x tk) + (x tk - x r)‖ := by abel_nf
            _ ≤ ‖y k - x tk‖ + ‖x tk - x r‖ := norm_add_le _ _
        have h4 : ‖x tk - x r‖ ≤ M * h := by
          rw [norm_sub_rev]
          calc ‖x r - x tk‖ ≤ M * (r - tk) := hx_lip tk htk_mem r hr_mem (le_of_lt hr.1)
            _ ≤ M * h := mul_le_mul_of_nonneg_left (by linarith [hr.2, hlen]) hM
        calc ‖f tk (y k) (w k) - f r (x r) (w k)‖
            ≤ L_t * |tk - r| + L_x * ‖y k - x r‖ := h1
          _ ≤ L_t * h + L_x * (e k + M * h) := by
              nlinarith [mul_le_mul_of_nonneg_left h2 hLt,
                mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right h4 (e k))) hLx]
          _ = L_x * e k + (L_t + L_x * M) * h := by ring
      have hae_bd : ∀ᵐ r ∂volume, r ∈ uIoc tk tk1 →
          ‖f tk (y k) (w k) - f r (x r) (piecewiseConstControl a b N w r)‖ ≤
            L_x * e k + (L_t + L_x * M) * h := by
        have hne_tk1 : ∀ᵐ r ∂volume, r ≠ tk1 := by
          rw [ae_iff]; simp
        exact hne_tk1.mono fun r hrne hr ↦ by
          rw [uIoc_of_le htk_le] at hr
          exact hbd r ⟨hr.1, lt_of_le_of_ne hr.2 hrne⟩
      calc ‖∫ r in tk..tk1, (f tk (y k) (w k) - f r (x r) (piecewiseConstControl a b N w r))‖
          ≤ (L_x * e k + (L_t + L_x * M) * h) * |tk1 - tk| :=
            intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bd
        _ = (L_x * e k + (L_t + L_x * M) * h) * h := by rw [hlen, abs_of_pos hh_pos]
        _ = h * L_x * e k + (L_t + L_x * M) * h ^ 2 := by ring
    calc e (k + 1)
        = ‖y (k + 1) - x tk1‖ := rfl
      _ ≤ ‖y k - x tk‖ +
            ‖∫ r in tk..tk1, (f tk (y k) (w k) - f r (x r) (piecewiseConstControl a b N w r))‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ e k + (h * L_x * e k + (L_t + L_x * M) * h ^ 2) := add_le_add_right htrunc _
      _ = (1 + h * L_x) * e k + (L_t + L_x * M) * h ^ 2 := by ring
  have hgron := discrete_gronwall_le hh_nn hLx (by positivity : 0 ≤ L_t + L_x * M) he0 hstep
  intro k hk
  have hkh : (k : ℝ) * h ≤ b - a := by
    have : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    have hNh : (N : ℝ) * h = b - a := by
      simp only [h, eulerStep]
      exact mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr (ne_of_gt hN))
    calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right this hh_nn
      _ = b - a := hNh
  calc e k
      ≤ (L_t + L_x * M) * (k * h) * h * Real.exp (L_x * (k * h)) := hgron k hk
    _ ≤ (L_t + L_x * M) * (b - a) * h * Real.exp (L_x * (b - a)) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkh hLx))
          (Real.exp_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkh (by positivity)) hh_nn
    _ = C * h := by simp only [C]; ring

/-- **`O(h)` consistency bound for the direct Euler Bolza objective.** Under Lipschitz bounds on
the terminal cost `Φ` and running cost `L` together with the Euler state error `C_x * h`, the
discrete transcription objective differs from the true Bolza objective of the piecewise-constant
control by at most `C_J * h` with an explicit constant `C_J` (adapted from [betts2010],
Section 4.1). This differs from collocation error theorems by specializing to forward Euler. -/
@[main_result, cite betts2010 "Section 4.1" (relation := adapted)]
theorem euler_bolza_cost_error_le
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    (x₀ : E) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (w : ℕ → U) (x : ℝ → E)
    {M L_t L_x L_Φ L_Lt L_Lx : ℝ}
    (hM : 0 ≤ M) (hLt : 0 ≤ L_t) (hLx : 0 ≤ L_x)
    (hLΦ : 0 ≤ L_Φ) (hLLt : 0 ≤ L_Lt) (hLLx : 0 ≤ L_Lx)
    (hbound : ∀ t ∈ Icc a b, ∀ y : E, ∀ u : U, ‖f t y u‖ ≤ M)
    (hlip : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ y z : E, ∀ u : U,
      ‖f t y u - f s z u‖ ≤ L_t * |t - s| + L_x * ‖y - z‖)
    (hΦ_lip : ∀ y z : E, |Φ y - Φ z| ≤ L_Φ * ‖y - z‖)
    (hL_lip : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ y z : E, ∀ u : U,
      |L t y u - L s z u| ≤ L_Lt * |t - s| + L_Lx * ‖y - z‖)
    (hx0 : x a = x₀)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      x t - x s = ∫ r in s..t, f r (x r) (piecewiseConstControl a b N w r))
    (hx_int : ∀ k < N, IntervalIntegrable
      (fun r ↦ f r (x r) (piecewiseConstControl a b N w r)) volume
      (eulerGridPoint a b N k) (eulerGridPoint a b N (k + 1)))
    (hL_int : ∀ k < N, IntervalIntegrable
      (fun r ↦ L r (x r) (piecewiseConstControl a b N w r)) volume
      (eulerGridPoint a b N k) (eulerGridPoint a b N (k + 1))) :
    let h := eulerStep a b N
    let C_x := (L_t + L_x * M) * (b - a) * Real.exp (L_x * (b - a))
    let C_J := L_Φ * C_x + (b - a) * (L_Lt + L_Lx * (C_x + M))
    |eulerBolzaCost f L Φ x₀ a b N w -
        bolzaCost L Φ a b x (piecewiseConstControl a b N w)| ≤ C_J * h := by
  intro h C_x C_J
  have hh_pos : 0 < h := eulerStep_pos hab hN
  have hh_nn : 0 ≤ h := le_of_lt hh_pos
  have hstate := euler_state_error_le f x₀ hab hN w x hM hLt hLx hbound hlip hx0 hx_eq hx_int
  let y := eulerState f x₀ a b N w
  have hx_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖x t - x s‖ ≤ M * (t - s) := by
    intro s hs t ht hst
    rw [hx_eq s hs t ht hst]
    calc ‖∫ r in s..t, f r (x r) (piecewiseConstControl a b N w r)‖
        ≤ M * |t - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
            rw [uIoc_of_le hst] at hr
            exact hbound r ⟨le_trans hs.1 (le_of_lt hr.1), le_trans hr.2 ht.2⟩ _ _
      _ = M * (t - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  have hterm : |Φ (y N) - Φ (x b)| ≤ L_Φ * C_x * h := by
    calc |Φ (y N) - Φ (x b)|
        ≤ L_Φ * ‖y N - x b‖ := hΦ_lip _ _
      _ = L_Φ * ‖y N - x (eulerGridPoint a b N N)‖ := by rw [eulerGridPoint_self a b hN]
      _ ≤ L_Φ * (C_x * h) := mul_le_mul_of_nonneg_left (hstate N le_rfl) hLΦ
      _ = L_Φ * C_x * h := by ring
  have hsplit : ∫ r in a..b, L r (x r) (piecewiseConstControl a b N w r) =
      ∑ k ∈ Finset.range N, ∫ r in eulerGridPoint a b N k..eulerGridPoint a b N (k + 1),
        L r (x r) (piecewiseConstControl a b N w r) := by
    have := intervalIntegral.sum_integral_adjacent_intervals hL_int
    simpa [eulerGridPoint_zero, eulerGridPoint_self a b hN] using this.symm
  have hrun : |(∑ k ∈ Finset.range N, h * L (eulerGridPoint a b N k) (y k) (w k)) -
      ∫ r in a..b, L r (x r) (piecewiseConstControl a b N w r)| ≤
      (b - a) * (L_Lt + L_Lx * (C_x + M)) * h := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, (h * L (eulerGridPoint a b N k) (y k) (w k) -
            ∫ r in eulerGridPoint a b N k..eulerGridPoint a b N (k + 1),
              L r (x r) (piecewiseConstControl a b N w r))|
        ≤ ∑ k ∈ Finset.range N, |h * L (eulerGridPoint a b N k) (y k) (w k) -
            ∫ r in eulerGridPoint a b N k..eulerGridPoint a b N (k + 1),
              L r (x r) (piecewiseConstControl a b N w r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (L_Lt + L_Lx * (C_x + M)) * h ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : k < N := Finset.mem_range.mp hk
          let tk := eulerGridPoint a b N k
          let tk1 := eulerGridPoint a b N (k + 1)
          have htk_mem : tk ∈ Icc a b := eulerGridPoint_mem_Icc (le_of_lt hab) (le_of_lt hkN)
          have htk1_mem : tk1 ∈ Icc a b := eulerGridPoint_mem_Icc (le_of_lt hab) hkN
          have hlen : tk1 - tk = h := by simp [tk, tk1, eulerGridPoint_succ, h]
          have htk_le : tk ≤ tk1 := by linarith
          have heq_sub : h * L tk (y k) (w k) -
              ∫ r in tk..tk1, L r (x r) (piecewiseConstControl a b N w r) =
              ∫ r in tk..tk1, (L tk (y k) (w k) -
                L r (x r) (piecewiseConstControl a b N w r)) := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const (hL_int k hkN),
              intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [heq_sub]
          have hae_bd : ∀ᵐ r ∂volume, r ∈ uIoc tk tk1 →
              ‖L tk (y k) (w k) - L r (x r) (piecewiseConstControl a b N w r)‖ ≤
                (L_Lt + L_Lx * (C_x + M)) * h := by
            have hne_tk1 : ∀ᵐ r ∂volume, r ≠ tk1 := by rw [ae_iff]; simp
            exact hne_tk1.mono fun r hrne hr ↦ by
              rw [uIoc_of_le htk_le] at hr
              have hlt1 : r < tk1 := lt_of_le_of_ne hr.2 hrne
              have hr_mem : r ∈ Icc a b :=
                ⟨le_trans htk_mem.1 (le_of_lt hr.1), le_trans (le_of_lt hlt1) htk1_mem.2⟩
              have hpc : piecewiseConstControl a b N w r = w k :=
                piecewiseConstControl_eq_on hab hN hkN w ⟨le_of_lt hr.1, hlt1⟩
              rw [hpc, Real.norm_eq_abs]
              have h1 := hL_lip tk htk_mem r hr_mem (y k) (x r) (w k)
              have h2 : |tk - r| ≤ h := by
                rw [abs_of_neg (by linarith [hr.1])]; linarith [hlt1, hlen]
              have h3 : ‖y k - x r‖ ≤ C_x * h + M * h := by
                calc ‖y k - x r‖ = ‖(y k - x tk) + (x tk - x r)‖ := by abel_nf
                  _ ≤ ‖y k - x tk‖ + ‖x tk - x r‖ := norm_add_le _ _
                  _ ≤ C_x * h + M * h := by
                    refine add_le_add (hstate k (le_of_lt hkN)) ?_
                    rw [norm_sub_rev]
                    exact le_trans (hx_lip tk htk_mem r hr_mem (le_of_lt hr.1))
                      (mul_le_mul_of_nonneg_left (by linarith [hlt1, hlen]) hM)
              calc |L tk (y k) (w k) - L r (x r) (w k)|
                  ≤ L_Lt * |tk - r| + L_Lx * ‖y k - x r‖ := h1
                _ ≤ L_Lt * h + L_Lx * (C_x * h + M * h) :=
                    add_le_add (mul_le_mul_of_nonneg_left h2 hLLt)
                      (mul_le_mul_of_nonneg_left h3 hLLx)
                _ = (L_Lt + L_Lx * (C_x + M)) * h := by ring
          calc |∫ r in tk..tk1, (L tk (y k) (w k) -
                  L r (x r) (piecewiseConstControl a b N w r))|
              = ‖∫ r in tk..tk1, (L tk (y k) (w k) -
                  L r (x r) (piecewiseConstControl a b N w r))‖ := (Real.norm_eq_abs _).symm
            _ ≤ ((L_Lt + L_Lx * (C_x + M)) * h) * |tk1 - tk| :=
                intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bd
            _ = (L_Lt + L_Lx * (C_x + M)) * h ^ 2 := by rw [hlen, abs_of_pos hh_pos]; ring
      _ = (N : ℝ) * ((L_Lt + L_Lx * (C_x + M)) * h ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (b - a) * (L_Lt + L_Lx * (C_x + M)) * h := by
          have hNh : (N : ℝ) * h = b - a := by
            simp only [h, eulerStep]
            exact mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr (ne_of_gt hN))
          calc (N : ℝ) * ((L_Lt + L_Lx * (C_x + M)) * h ^ 2)
              = ((N : ℝ) * h) * (L_Lt + L_Lx * (C_x + M)) * h := by ring
            _ = (b - a) * (L_Lt + L_Lx * (C_x + M)) * h := by rw [hNh]
  calc |eulerBolzaCost f L Φ x₀ a b N w -
          bolzaCost L Φ a b x (piecewiseConstControl a b N w)|
      = |(Φ (y N) - Φ (x b)) +
          ((∑ k ∈ Finset.range N, h * L (eulerGridPoint a b N k) (y k) (w k)) -
            ∫ r in a..b, L r (x r) (piecewiseConstControl a b N w r))| := by
        simp only [eulerBolzaCost, bolzaCost, y, h]; ring_nf
    _ ≤ |Φ (y N) - Φ (x b)| +
          |(∑ k ∈ Finset.range N, h * L (eulerGridPoint a b N k) (y k) (w k)) -
            ∫ r in a..b, L r (x r) (piecewiseConstControl a b N w r)| := abs_add_le _ _
    _ ≤ L_Φ * C_x * h + (b - a) * (L_Lt + L_Lx * (C_x + M)) * h := add_le_add hterm hrun
    _ = C_J * h := by simp only [C_J]; ring

/-- **Value convergence of direct piecewise-constant Euler transcription.** Given a continuous-time
optimal value `J_star` and discrete optimal values `J_N` such that every discrete control satisfies
`J_star ≤ J_cont (pc_N w) ≤ J_disc N w + C_J * h_N` and for every `ε > 0` there exists a discrete
grid approximation within `ε` of `J_star` uniformly for sufficiently large `N`, we have
`J_N → J_star` as `N → ∞` (adapted from [betts2010], Section 4.6). This differs from a concrete
NLP existence statement by taking the discrete optimality values `J_N` as inputs satisfying the
two-sided approximation bounds. -/
@[main_result, cite betts2010 "Section 4.6" (relation := adapted)]
theorem direct_transcription_value_convergence
    {a b C_J : ℝ} (hab : a < b) (hCJ : 0 ≤ C_J)
    (J_star : ℝ) (J_N : ℕ → ℝ)
    (hlower : ∀ N, 0 < N → J_star - C_J * eulerStep a b N ≤ J_N N)
    (hupper : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, 0 < N →
      J_N N ≤ J_star + ε + C_J * eulerStep a b N) :
    Tendsto J_N atTop (𝓝 J_star) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hupper (ε / 2) (by linarith)
  have hstep_tend : Tendsto (fun N : ℕ ↦ C_J * eulerStep a b N) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := hinv.const_mul (C_J * (b - a))
    simpa [eulerStep, div_eq_mul_inv, mul_assoc] using this
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hstep_tend) (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := by omega
  have hN_ge1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hlo := hlower N hNpos
  have hhi := hN₁ N hN_ge1 hNpos
  have herr := hN₂ N hN_ge2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCJ (eulerStep_nonneg (le_of_lt hab) N))]
    at herr
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Quantitative strong `L²` control accumulation for direct transcription.** If the continuous
Bolza objective obeys quadratic growth `J(u) - J* ≥ (α / 2) ‖u - u*‖²_{L²}` around an optimal
control `u*`, then any `ε_N`-optimal discrete Euler control `w_N` satisfies the explicit `L²`
convergence rate
`∫ t in Icc a b, ‖pc(w_N) t - u* t‖² ≤ (2 / α) * (J_disc N w_N - J* + C_J * h_N)`
(adapted from [betts2010], Section 4.6). This differs from weak Young-measure accumulation by
assuming coercivity/quadratic growth to obtain strong `L²` convergence with an explicit rate. -/
@[main_result, cite betts2010 "Section 4.6" (relation := adapted)]
theorem direct_transcription_strong_accumulation
    [NormedAddCommGroup U]
    {a b α C_J J_star : ℝ} (hα : 0 < α)
    (J_cont : (ℝ → U) → ℝ) (J_disc : ℕ → (ℕ → U) → ℝ)
    (u_star : ℝ → U)
    (hqg : ∀ u : ℝ → U,
      (α / 2) * ∫ t in Icc a b, ‖u t - u_star t‖ ^ 2 ≤ J_cont u - J_star)
    (herr : ∀ N (w : ℕ → U),
      J_cont (piecewiseConstControl a b N w) - J_disc N w ≤ C_J * eulerStep a b N)
    (N : ℕ) (w : ℕ → U) :
    ∫ t in Icc a b, ‖piecewiseConstControl a b N w t - u_star t‖ ^ 2 ≤
      (2 / α) * (J_disc N w - J_star + C_J * eulerStep a b N) := by
  have h1 := hqg (piecewiseConstControl a b N w)
  have h2 := herr N w
  have h3 : (α / 2) * ∫ t in Icc a b, ‖piecewiseConstControl a b N w t - u_star t‖ ^ 2 ≤
      J_disc N w - J_star + C_J * eulerStep a b N := by linarith
  have hpos : 0 < 2 / α := div_pos (by norm_num) hα
  calc ∫ t in Icc a b, ‖piecewiseConstControl a b N w t - u_star t‖ ^ 2
      = (2 / α) * ((α / 2) * ∫ t in Icc a b, ‖piecewiseConstControl a b N w t - u_star t‖ ^ 2) := by
        field_simp
    _ ≤ (2 / α) * (J_disc N w - J_star + C_J * eulerStep a b N) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hpos)

end DirectTranscription

section IndirectShooting

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Terminal transversality residual `R(p₀) = Ψ(Φ_end(x₀, p₀))` for indirect shooting. -/
def shootingResidual (Ψ : E × P → P) (Φ_end : E × P → E × P) (x₀ : E) (p₀ : P) : P :=
  Ψ (Φ_end (x₀, p₀))

/-- Exact Newton shooting iteration `p ↦ p - J⁻¹ R(p)`. -/
def newtonShootingStep (R : P → P) (J_inv : P → P →L[ℝ] P) (p : P) : P :=
  p - J_inv p (R p)

omit [CompleteSpace E] [CompleteSpace P] in
/-- **Indirect shooting sensitivity and quadratic Taylor remainder.** Given the terminal flow
sensitivity `S = D_p Φ_end(x₀, p₀)` and transversality derivative `DΨ`, the shooting residual is
Fréchet differentiable with exact Jacobian `D R(p₀) = DΨ ∘L S`. Moreover, if `D R` is
`L_R`-Lipschitz on a convex set `s`, then `‖R(p₁) - R(p₀) - D R(p₀)(p₁ - p₀)‖ ≤ L_R ‖p₁ - p₀‖²`
(adapted from [betts2010], Section 4.4). This differs from the ODE variational statement by taking
the terminal flow derivative `S` as the input sensitivity operator. -/
@[main_result, cite betts2010 "Section 4.4" (relation := adapted)]
theorem indirect_shooting_sensitivity
    (Ψ : E × P → P) (Φ_end : E × P → E × P) (x₀ : E)
    (DR : P → P →L[ℝ] P)
    {p₀ : P} {DΨ : E × P →L[ℝ] P} {S : P →L[ℝ] E × P}
    (hΦ : HasFDerivAt (fun p ↦ Φ_end (x₀, p)) S p₀)
    (hΨ : HasFDerivAt Ψ DΨ (Φ_end (x₀, p₀)))
    {s : Set P} (hs : Convex ℝ s)
    (hDR_cont : ∀ p ∈ s, HasFDerivAt (shootingResidual Ψ Φ_end x₀) (DR p) p)
    {L_R : ℝ} (hL_R : 0 ≤ L_R) (hlip : ∀ p ∈ s, ∀ q ∈ s, ‖DR p - DR q‖ ≤ L_R * ‖p - q‖) :
    HasFDerivAt (shootingResidual Ψ Φ_end x₀) (DΨ.comp S) p₀ ∧
      ∀ p ∈ s, ∀ q ∈ s,
        ‖shootingResidual Ψ Φ_end x₀ q - shootingResidual Ψ Φ_end x₀ p - DR p (q - p)‖ ≤
          L_R * ‖q - p‖ ^ 2 := by
  refine ⟨hΨ.comp p₀ hΦ, ?_⟩
  intro p hp q hq
  let R := shootingResidual Ψ Φ_end x₀
  let g : P → P := fun r ↦ R r - DR p r
  have hg_d : ∀ r ∈ s, HasFDerivAt g (DR r - DR p) r := fun r hr ↦
    (hDR_cont r hr).sub (DR p).hasFDerivAt
  have hseg : segment ℝ p q ⊆ s := hs.segment_subset hp hq
  have hbd : ∀ r ∈ segment ℝ p q, ‖DR r - DR p‖ ≤ L_R * ‖q - p‖ := by
    intro r hr
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hr
    have hdiff : (a • p + b • q) - p = b • (q - p) := by
      calc (a • p + b • q) - p = a • p + b • q - (a + b) • p := by rw [hab, one_smul]
        _ = b • (q - p) := by rw [add_smul, smul_sub]; abel
    calc ‖DR (a • p + b • q) - DR p‖
        ≤ L_R * ‖(a • p + b • q) - p‖ := hlip _ (hseg ⟨a, b, ha, hb, hab, rfl⟩) p hp
      _ = L_R * (b * ‖q - p‖) := by rw [hdiff, norm_smul, Real.norm_of_nonneg hb]
      _ ≤ L_R * (1 * ‖q - p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hL_R
      _ = L_R * ‖q - p‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fun r ↦ DR r - DR p) (s := segment ℝ p q) (C := L_R * ‖q - p‖)
    (fun r hr ↦ (hg_d r (hseg hr)).hasFDerivWithinAt) hbd (convex_segment p q)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  have heq : g q - g p = R q - R p - DR p (q - p) := by
    simp only [g, map_sub]; abel
  rw [heq] at hmvt
  calc ‖R q - R p - DR p (q - p)‖
      ≤ L_R * ‖q - p‖ * ‖q - p‖ := hmvt
    _ = L_R * ‖q - p‖ ^ 2 := by ring

omit [CompleteSpace E] [CompleteSpace P] in
/-- **Local quadratic convergence of indirect Newton shooting.** Around a root `p*` (`R p* = 0`)
where the shooting Jacobian `DR p` has uniformly bounded inverse `‖J_inv p‖ ≤ β` and satisfies
`‖R p* - R p - DR p (p* - p)‖ ≤ L_R ‖p* - p‖²` on `closedBall p* r` with `r < 1 / (β * L_R)`, the
exact Newton shooting iterates stay inside `closedBall p* r` and converge quadratically:
`‖p_{k+1} - p*‖ ≤ (β * L_R) * ‖p_k - p*‖²` (adapted from [betts2010], Section 4.4). It differs from
the Kantorovich existence theorem by assuming the root `p*` exists. -/
@[main_result, cite betts2010 "Section 4.4" (relation := adapted)]
theorem indirect_shooting_newton_convergence
    (R : P → P) (DR : P → P →L[ℝ] P) (J_inv : P → P →L[ℝ] P)
    {p_star : P} (hroot : R p_star = 0)
    {β L_R r : ℝ} (hβ : 0 < β) (hLR : 0 < L_R) (hr : 0 < r) (hr_small : β * L_R * r < 1)
    (hinv_left : ∀ p ∈ Metric.closedBall p_star r,
      (J_inv p).comp (DR p) = ContinuousLinearMap.id ℝ P)
    (hinv_bd : ∀ p ∈ Metric.closedBall p_star r, ‖J_inv p‖ ≤ β)
    (htaylor : ∀ p ∈ Metric.closedBall p_star r,
      ‖R p_star - R p - DR p (p_star - p)‖ ≤ L_R * ‖p_star - p‖ ^ 2)
    {p₀ : P} (hp₀ : p₀ ∈ Metric.closedBall p_star r) :
    let seq : ℕ → P := fun k ↦ (newtonShootingStep R J_inv)^[k] p₀
    (∀ k, seq k ∈ Metric.closedBall p_star r) ∧
      (∀ k, ‖seq (k + 1) - p_star‖ ≤ (β * L_R) * ‖seq k - p_star‖ ^ 2) ∧
      Tendsto seq atTop (𝓝 p_star) := by
  intro seq
  have hstep_quad : ∀ p ∈ Metric.closedBall p_star r,
      ‖newtonShootingStep R J_inv p - p_star‖ ≤ (β * L_R) * ‖p - p_star‖ ^ 2 := by
    intro p hp
    have hid : newtonShootingStep R J_inv p - p_star =
        J_inv p (R p_star - R p - DR p (p_star - p)) := by
      have h1 : J_inv p (DR p (p_star - p)) = p_star - p := by
        have := congr_arg (fun L ↦ L (p_star - p)) (hinv_left p hp)
        simpa [ContinuousLinearMap.comp_apply] using this
      simp only [newtonShootingStep, hroot, zero_sub, map_sub, map_neg]
      rw [← map_sub (J_inv p), ← map_sub (DR p), h1]
      abel
    rw [hid]
    calc ‖J_inv p (R p_star - R p - DR p (p_star - p))‖
        ≤ ‖J_inv p‖ * ‖R p_star - R p - DR p (p_star - p)‖ := (J_inv p).le_opNorm _
      _ ≤ β * (L_R * ‖p_star - p‖ ^ 2) :=
          mul_le_mul (hinv_bd p hp) (htaylor p hp) (norm_nonneg _) (le_of_lt hβ)
      _ = (β * L_R) * ‖p - p_star‖ ^ 2 := by rw [norm_sub_rev]; ring
  have hmem : ∀ k, seq k ∈ Metric.closedBall p_star r := by
    intro k
    induction k with
    | zero => exact hp₀
    | succ m ih =>
      have hsucc : seq (m + 1) = newtonShootingStep R J_inv (seq m) :=
        Function.iterate_succ_apply' (newtonShootingStep R J_inv) m p₀
      rw [hsucc, Metric.mem_closedBall, dist_eq_norm]
      have ihm : ‖seq m - p_star‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at ih
      calc ‖newtonShootingStep R J_inv (seq m) - p_star‖
          ≤ (β * L_R) * ‖seq m - p_star‖ ^ 2 := hstep_quad _ ih
        _ = (β * L_R * ‖seq m - p_star‖) * ‖seq m - p_star‖ := by ring
        _ ≤ (β * L_R * r) * r := mul_le_mul
            (mul_le_mul_of_nonneg_left ihm (by positivity)) ihm (norm_nonneg _) (by positivity)
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (le_of_lt hr_small) (le_of_lt hr)
        _ = r := one_mul r
  have hquad : ∀ k, ‖seq (k + 1) - p_star‖ ≤ (β * L_R) * ‖seq k - p_star‖ ^ 2 := fun k ↦ by
    rw [show seq (k + 1) = newtonShootingStep R J_inv (seq k) from
      Function.iterate_succ_apply' (newtonShootingStep R J_inv) k p₀]
    exact hstep_quad (seq k) (hmem k)
  let q := β * L_R * r
  have hq_nn : 0 ≤ q := by positivity
  have hlin : ∀ k, ‖seq k - p_star‖ ≤ q ^ k * r := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, seq, Function.iterate_zero, id_eq]
      have := Metric.mem_closedBall.mp hp₀
      rwa [dist_eq_norm] at this
    | succ m ih =>
      have hm_le : ‖seq m - p_star‖ ≤ r := by
        have := Metric.mem_closedBall.mp (hmem m)
        rwa [dist_eq_norm] at this
      calc ‖seq (m + 1) - p_star‖
          ≤ (β * L_R) * ‖seq m - p_star‖ ^ 2 := hquad m
        _ = (β * L_R * ‖seq m - p_star‖) * ‖seq m - p_star‖ := by ring
        _ ≤ q * (q ^ m * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by positivity)) ih
              (norm_nonneg _) hq_nn
        _ = q ^ (m + 1) * r := by ring
  have htend : Tendsto seq atTop (𝓝 p_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) hlin ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hr_small).mul_const r
    simpa using this
  exact ⟨hmem, hquad, htend⟩

end IndirectShooting

end OptimalControl
end OptimizationDynamics
