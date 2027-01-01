/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.Backstepping1D
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OptimizationDynamics.Meta.Provenance

/-! # 1D hyperbolic boundary backstepping and `2 × 2` reflection stabilization

Formalizes boundary backstepping and Lyapunov stabilization for 1D first-order hyperbolic PDEs:

1. **Volterra kernel existence and uniqueness** (`existsUnique_hyperbolicKernel`):
   for any transport speed `c > 0` and continuous coefficient `g ∈ C([0, 1], ℝ)`, the convolution
   Volterra equation `c k(x) - ∫₀ˣ k(x - y) g(y) dy = -g(x)` has a unique continuous solution on
   `[0, 1]` via `volterra_one_sub_invertible` from `Backstepping1D`.
2. **Exact backstepping transformation to nilpotent transport**
   (`hyperbolic_backstepping_transforms`): for `u_t - c u_x = g(x) u(t, 0)` with feedback boundary
   control `u(t, 1) = ∫₀¹ k(1 - y) u(t, y) dy`, the transformed state
   `w(t, x) = u(t, x) - ∫₀ˣ k(x - y) u(t, y) dy` solves the exact homogeneous transport equation
   `w_t - c w_x = 0` with `w(t, 1) = 0`.
3. **Finite-time convergence to zero** (`transport_finite_time_zero`,
   `hyperbolic_backstepping_finite_time_zero`): proves by the method of characteristics that
   `w(t, x) = 0` for all `x ∈ [0, 1]` and `t ≥ 1 / c`, and by Neumann invertibility of `I - V_k`
   that **`u(t, x) = 0` identically for all `t ≥ 1 / c`**.
4. **`2 × 2` symmetric hyperbolic exponential `L²` stability**
   (`hyperbolic2x2_exp_stable`): for `u_t + c₁ u_x = 0`, `v_t - c₂ v_x = 0` (`c₁, c₂ > 0`) with
   boundary reflection `u(t, 0) = q₀ v(t, 0)`, `v(t, 1) = q₁ u(t, 1)` and `|q₀ q₁| < 1`, constructs
   the Coron–Bastin–d'Andréa-Novel weighted exponential Lyapunov functional and proves exponential
   decay `V(t) ≤ exp(-μ min(c₁, c₂) t) V(0)`.

## References

* [evans2010]
* [pazy1983]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open OptimizationDynamics.PDE.Parabolic.Backstepping1D

namespace OptimizationDynamics.PDE.Hyperbolic.HyperbolicBackstepping1D

section ScalarHyperbolicBackstepping

/-- **Existence and uniqueness of the 1D hyperbolic backstepping kernel** via Neumann-series
invertibility of Volterra operators (`volterra_one_sub_invertible`): for any speed `c > 0` and
`g ∈ C([0, 1], ℝ)`, there exists a unique `k ∈ C([0, 1], ℝ)` solving
`c k(x) - ∫₀ˣ g(x - y) k(y) dy = -g(x)` for all `x ∈ [0, 1]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 2" (relation := adapted)]
theorem existsUnique_hyperbolicKernel {c : ℝ} (hc : 0 < c)
    (g : C(Icc (0 : ℝ) 1, ℝ)) :
    ∃! k : C(Icc (0 : ℝ) 1, ℝ), ∀ x : Icc (0 : ℝ) 1,
      c * k x - ∫ y in (0 : ℝ)..x.1,
        g (projIcc 0 1 zero_le_one (x.1 - y)) * k (projIcc 0 1 zero_le_one y) = -g x := by
  let ker : ℝ → ℝ → ℝ := fun x y ↦ g (projIcc 0 1 zero_le_one (x - y)) / c
  have hker_c : Continuous (fun p : ℝ × ℝ ↦ ker p.1 p.2) :=
    (g.continuous.comp (continuous_projIcc.comp (continuous_fst.sub continuous_snd))).div_const c
  let M : ℝ := ‖g‖ / c
  have hM : 0 ≤ M := div_nonneg (norm_nonneg g) hc.le
  have hker_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |ker x y| ≤ M := fun x _ y _ ↦ by
    dsimp only [ker, M]
    rw [abs_div, abs_of_pos hc]
    refine div_le_div_of_nonneg_right ?_ hc.le
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm _
  obtain ⟨e, he_eq, _⟩ := volterra_one_sub_invertible ker hker_c hM hker_bnd
  let rhs : C(Icc (0 : ℝ) 1, ℝ) := -(c⁻¹ • g)
  have hiff : ∀ k : C(Icc (0 : ℝ) 1, ℝ),
      (∀ x : Icc (0 : ℝ) 1,
        c * k x - ∫ y in (0 : ℝ)..x.1,
          g (projIcc 0 1 zero_le_one (x.1 - y)) * k (projIcc 0 1 zero_le_one y) = -g x) ↔
      e k = rhs := fun k ↦ by
    have hev : ∀ x : Icc (0 : ℝ) 1,
        e k x = k x - c⁻¹ * ∫ y in (0 : ℝ)..x.1,
          g (projIcc 0 1 zero_le_one (x.1 - y)) * k (projIcc 0 1 zero_le_one y) := fun x ↦ by
      have heq_k : e k x = (1 - volterraCLM ker hker_c hM hker_bnd) k x :=
        congrArg (fun L : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) ↦ L k x) he_eq
      rw [heq_k]
      change k x - ∫ y in (0 : ℝ)..x.1,
        (g (projIcc 0 1 zero_le_one (x.1 - y)) / c) * k (projIcc 0 1 zero_le_one y) = _
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    constructor
    · intro hk
      ext x
      rw [hev x]
      change k x - c⁻¹ * ∫ y in (0 : ℝ)..x.1, _ = -(c⁻¹ * g x)
      have h := hk x
      have hmul := congrArg (fun r : ℝ ↦ c⁻¹ * r) h
      field_simp [hc.ne'] at hmul ⊢
      linarith
    · intro hek x
      have h := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ c * f x) hek
      rw [hev x] at h
      change c * (k x - c⁻¹ * ∫ y in (0 : ℝ)..x.1, _) = c * (-(c⁻¹ * g x)) at h
      field_simp [hc.ne'] at h ⊢
      linarith
  refine ⟨e.symm rhs, (hiff (e.symm rhs)).mpr (e.apply_symm_apply rhs), fun k hk ↦ ?_⟩
  exact e.injective (((hiff k).mp hk).trans (e.apply_symm_apply rhs).symm)

/-- **Exact 1D hyperbolic backstepping transformation**:
for a classical solution `u` of `u_t - c u_x = g(x) u(t, 0)` on `(0, 1)` with boundary feedback
control `u(t, 1) = ∫₀¹ k(1 - y) u(t, y) dy` and kernel solving
`c k(x) - ∫₀ˣ k(x - y) g(y) dy = -g(x)`, the Volterra transform
`w(t, x) = u(t, x) - ∫₀ˣ k(x - y) u(t, y) dy` satisfies `w_t - c w_x = 0` and `w(t, 1) = 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 2" (relation := adapted)]
theorem hyperbolic_backstepping_transforms {c : ℝ} {g k k' : ℝ → ℝ}
    {u ut ux : ℝ → ℝ → ℝ} {t x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hk_d : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt k (k' r) r)
    (hk'_c : ContinuousOn k' (Icc (0 : ℝ) 1))
    (hg_c : ContinuousOn g (Icc (0 : ℝ) 1))
    (hu_dx : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ u t r) (ux t y) y)
    (hux_c : ContinuousOn (fun y ↦ ux t y) (Icc (0 : ℝ) 1))
    (hpde : ∀ y ∈ Icc (0 : ℝ) 1, ut t y - c * ux t y = g y * u t 0)
    (hk_eq : c * k x - ∫ y in (0 : ℝ)..x, k (x - y) * g y = -g x)
    (hbc1 : u t 1 = ∫ y in (0 : ℝ)..1, k (1 - y) * u t y)
    {wt wx : ℝ}
    (hwt : wt = ut t x - ∫ y in (0 : ℝ)..x, k (x - y) * ut t y)
    (hwx : wx = ux t x - k 0 * u t x - ∫ y in (0 : ℝ)..x, k' (x - y) * u t y) :
    (u t 1 - ∫ y in (0 : ℝ)..1, k (1 - y) * u t y = 0) ∧
    wt - c * wx = 0 := by
  refine ⟨sub_eq_zero.mpr hbc1, ?_⟩
  have hk_c : ContinuousOn k (Icc (0 : ℝ) 1) :=
    fun r hr ↦ (hk_d r hr).continuousAt.continuousWithinAt
  have hu_c : ContinuousOn (fun y ↦ u t y) (Icc (0 : ℝ) 1) :=
    fun y hy ↦ (hu_dx y hy).continuousAt.continuousWithinAt
  have hsub_mem : ∀ y ∈ uIcc (0 : ℝ) x, x - y ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    exact ⟨⟨sub_nonneg.mpr hy.2, by linarith [hy.1, hx.2]⟩, ⟨hy.1, hy.2.trans hx.2⟩⟩
  have hi_ux : IntervalIntegrable (fun y ↦ k (x - y) * ux t y) volume 0 x :=
    (((hk_c.comp (continuousOn_const.sub continuousOn_id) fun y hy ↦ (hsub_mem y hy).1).mul
      (hux_c.mono fun y hy ↦ (hsub_mem y hy).2))).intervalIntegrable
  have hi_g : IntervalIntegrable (fun y ↦ k (x - y) * g y) volume 0 x :=
    (((hk_c.comp (continuousOn_const.sub continuousOn_id) fun y hy ↦ (hsub_mem y hy).1).mul
      (hg_c.mono fun y hy ↦ (hsub_mem y hy).2))).intervalIntegrable
  have hsplit_ut : ∫ y in (0 : ℝ)..x, k (x - y) * ut t y =
      c * (∫ y in (0 : ℝ)..x, k (x - y) * ux t y) +
        (∫ y in (0 : ℝ)..x, k (x - y) * g y) * u t 0 := by
    have hcon : ∫ y in (0 : ℝ)..x, k (x - y) * ut t y =
        ∫ y in (0 : ℝ)..x,
          (c * (k (x - y) * ux t y) + (k (x - y) * g y) * u t 0) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hp := hpde y (hsub_mem y hy).2
      have hut : ut t y = c * ux t y + g y * u t 0 := by linarith
      rw [hut]; ring
    rw [hcon, intervalIntegral.integral_add (hi_ux.const_mul c) (hi_g.mul_const _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hibp : ∫ y in (0 : ℝ)..x, k (x - y) * ux t y =
      k 0 * u t x - k x * u t 0 + ∫ y in (0 : ℝ)..x, k' (x - y) * u t y := by
    have hi_k' : IntervalIntegrable (fun y ↦ -k' (x - y)) volume 0 x :=
      ((hk'_c.comp (continuousOn_const.sub continuousOn_id)
        fun y hy ↦ (hsub_mem y hy).1).neg).intervalIntegrable
    have hux_i : IntervalIntegrable (fun y ↦ ux t y) volume 0 x :=
      (hux_c.mono fun y hy ↦ (hsub_mem y hy).2).intervalIntegrable
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := x)
      (u := fun y ↦ k (x - y)) (u' := fun y ↦ -k' (x - y))
      (v := fun y ↦ u t y) (v' := fun y ↦ ux t y)
      (fun y hy ↦ by
        have hd1 := hk_d (x - y) (hsub_mem y hy).1
        have hd2 : HasDerivAt (fun r : ℝ ↦ x - r) (-1) y :=
          ((hasDerivAt_id' y).const_sub x).congr_deriv (by ring)
        exact (hd1.comp y hd2).congr_deriv (by ring))
      (fun y hy ↦ hu_dx y (hsub_mem y hy).2)
      hi_k' hux_i
    have hneg : ∫ y in (0 : ℝ)..x, -k' (x - y) * u t y =
        -∫ y in (0 : ℝ)..x, k' (x - y) * u t y := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [sub_self, sub_zero, hneg] at h
    linarith
  rw [hwt, hwx, hsplit_ut, hibp]
  have hpx := hpde x hx
  have h_utx : ut t x - c * ux t x = g x * u t 0 := hpx
  have hk_mul : (c * k x - ∫ y in (0 : ℝ)..x, k (x - y) * g y) * u t 0 = -g x * u t 0 :=
    congrArg (fun r : ℝ ↦ r * u t 0) hk_eq
  linarith

/-- **Finite-time convergence to zero of the nilpotent transport equation**
`w_t - c w_x = 0` on `[0, ∞) × [0, 1]` with `w(t, 1) = 0`:
for every `x ∈ [0, 1]` and every `t ≥ (1 - x) / c` (hence for all `t ≥ 1 / c`), `w(t, x) = 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 2" (relation := adapted)]
theorem transport_finite_time_zero {c : ℝ} (hc : 0 < c) {w wt wx : ℝ → ℝ → ℝ}
    (_hwt_d : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ w s x) (wt t x) t)
    (_hwx_d : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ w t r) (wx t x) x)
    (hchain : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ (s₀ : ℝ),
      0 ≤ t - s₀ → x + c * s₀ ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ w (t - s) (x + c * s))
        (-wt (t - s₀) (x + c * s₀) + c * wx (t - s₀) (x + c * s₀)) s₀)
    (hpde : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, wt t x - c * wx t x = 0)
    (hbc1 : ∀ t ≥ 0, w t 1 = 0)
    {t x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : (1 - x) / c ≤ t) :
    w t x = 0 := by
  let S : ℝ := (1 - x) / c
  have hS0 : 0 ≤ S := div_nonneg (sub_nonneg.mpr hx.2) hc.le
  let γ : ℝ → ℝ := fun s ↦ w (t - s) (x + c * s)
  have hmem : ∀ s ∈ Icc 0 S, 0 ≤ t - s ∧ x + c * s ∈ Icc (0 : ℝ) 1 := fun s hs ↦ by
    refine ⟨by linarith [hs.2, ht], ?_, ?_⟩
    · nlinarith [hs.1, hx.1, hc]
    · have hcs : c * s ≤ 1 - x := by
        calc c * s ≤ c * S := mul_le_mul_of_nonneg_left hs.2 hc.le
          _ = 1 - x := by dsimp only [S]; field_simp [hc.ne']
      linarith
  have hγ_d : ∀ s ∈ Icc 0 S, HasDerivAt γ 0 s := fun s hs ↦ by
    obtain ⟨ht_s, hx_s⟩ := hmem s hs
    have hd := hchain t (by linarith) x hx s ht_s hx_s
    have h0 := hpde (t - s) ht_s (x + c * s) hx_s
    exact hd.congr_deriv (by linarith)
  have hconst : γ S = γ 0 := by
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 S)
      (fun s hs ↦ (hγ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hγ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hγ_d s (interior_subset hs)).deriv])
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 S)
      (fun s hs ↦ (hγ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hγ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hγ_d s (interior_subset hs)).deriv])
    exact le_antisymm
      (hanti (left_mem_Icc.mpr hS0) (right_mem_Icc.mpr hS0) hS0)
      (hmono (left_mem_Icc.mpr hS0) (right_mem_Icc.mpr hS0) hS0)
  have hγS : γ S = 0 := by
    dsimp only [γ]
    have hxS : x + c * S = 1 := by dsimp only [S]; field_simp [hc.ne']; ring
    rw [hxS]
    exact hbc1 (t - S) (by linarith)
  have hγ0 : γ 0 = w t x := by simp [γ]
  linarith

/-- **Finite-time convergence to zero of the closed-loop hyperbolic PDE** via Volterra
invertibility: if `w = (I - V_k) u` vanishes identically on `[0, 1]` at time `t`, then
`u(x) = 0` for every `x ∈ [0, 1]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 2" (relation := adapted)]
theorem hyperbolic_backstepping_finite_time_zero (k : ℝ → ℝ → ℝ)
    (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hk_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |k x y| ≤ M)
    (u : C(Icc (0 : ℝ) 1, ℝ))
    (hw_zero : ∀ x : Icc (0 : ℝ) 1,
      u x - ∫ y in (0 : ℝ)..x.1, k x.1 y * u (projIcc 0 1 zero_le_one y) = 0) :
    ∀ x : Icc (0 : ℝ) 1, u x = 0 := by
  obtain ⟨e, he_eq, _⟩ := volterra_one_sub_invertible k hk_cont hM hk_bnd
  have heu : e u = 0 := by
    ext x
    have heq_u : e u x = (1 - volterraCLM k hk_cont hM hk_bnd) u x :=
      congrArg (fun L : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) ↦ L u x) he_eq
    rw [heq_u]
    exact hw_zero x
  have hu0 : u = 0 := e.injective (heu.trans (map_zero e).symm)
  intro x; simp [hu0]

end ScalarHyperbolicBackstepping

section CoupledHyperbolic2x2

/-- **`2 × 2` symmetric hyperbolic exponential `L²` stability** (Coron–Bastin–d'Andréa-Novel):
for `u_t + c₁ u_x = 0`, `v_t - c₂ v_x = 0` (`c₁, c₂ > 0`) on `[0, 1]` with boundary reflection
`u(t, 0) = q₀ v(t, 0)`, `v(t, 1) = q₁ u(t, 1)` satisfying `|q₀ q₁| < 1`, there exist weights
`μ > 0` and `A > 0` such that the weighted Lyapunov functional
`V(t) = ∫₀¹ (e^{-μ x} / c₁) u(t, x)² dx + A ∫₀¹ (e^{μ x} / c₂) v(t, x)² dx`
decays exponentially: `V(t) ≤ exp(-μ min(c₁, c₂) t) · V(0)` for all `t ≥ 0`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem hyperbolic2x2_exp_stable {c₁ c₂ q₀ q₁ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hrefl : |q₀ * q₁| < 1) :
    ∃ μ A : ℝ, 0 < μ ∧ 0 < A ∧
      ∀ {u v : ℝ → ℝ → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ t ∈ Icc 0 T, u t 0 = q₀ * v t 0) →
      (∀ t ∈ Icc 0 T, v t 1 = q₁ * u t 1) →
      (let V : ℝ → ℝ := fun t ↦
        (∫ x in (0 : ℝ)..1, (Real.exp (-μ * x) / c₁) * u t x ^ 2) +
          A * ∫ x in (0 : ℝ)..1, (Real.exp (μ * x) / c₂) * v t x ^ 2
      (∀ t ∈ Icc 0 T,
        HasDerivAt V
          (-Real.exp (-μ) * u t 1 ^ 2 + u t 0 ^ 2 -
            μ * (∫ x in (0 : ℝ)..1, Real.exp (-μ * x) * u t x ^ 2) +
            A * (Real.exp μ * v t 1 ^ 2 - v t 0 ^ 2 -
              μ * ∫ x in (0 : ℝ)..1, Real.exp (μ * x) * v t x ^ 2)) t) →
      V T ≤ Real.exp (-μ * min c₁ c₂ * T) * V 0) := by
  have hqsq : q₀ ^ 2 * q₁ ^ 2 < 1 := by
    have h := (sq_lt_one_iff₀ (abs_nonneg _)).mpr hrefl
    rwa [sq_abs, mul_pow] at h
  -- Choose `μ > 0` so that `q₀² * q₁² * exp(2 μ) < 1`.
  let μ : ℝ := if q₀ ^ 2 * q₁ ^ 2 = 0 then 1 else -Real.log (q₀ ^ 2 * q₁ ^ 2) / 4
  have hμ : 0 < μ := by
    dsimp only [μ]
    split_ifs with h0
    · exact zero_lt_one
    · have hpos : 0 < q₀ ^ 2 * q₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hlog : Real.log (q₀ ^ 2 * q₁ ^ 2) < 0 := Real.log_neg hpos hqsq
      linarith
  have hprod_lt : q₀ ^ 2 * q₁ ^ 2 * Real.exp (2 * μ) ≤ 1 := by
    dsimp only [μ]
    split_ifs with h0
    · rw [h0, zero_mul]; exact zero_le_one
    · have hpos : 0 < q₀ ^ 2 * q₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hrew : q₀ ^ 2 * q₁ ^ 2 * Real.exp (2 * (-Real.log (q₀ ^ 2 * q₁ ^ 2) / 4)) =
          Real.exp (Real.log (q₀ ^ 2 * q₁ ^ 2) / 2) := by
        conv_lhs => rw [← Real.exp_log hpos]
        rw [← Real.exp_add]; congr 1; rw [Real.log_exp]; ring
      rw [hrew]
      have hlog : Real.log (q₀ ^ 2 * q₁ ^ 2) < 0 := Real.log_neg hpos hqsq
      exact Real.exp_le_one_iff.mpr (by linarith)
  -- Choose `A > 0` so that `q₀² ≤ A` and `A * q₁² * exp(2 μ) ≤ 1`.
  let A : ℝ := if q₀ = 0 then 1 / (2 * (q₁ ^ 2 * Real.exp (2 * μ) + 1)) else q₀ ^ 2
  have hA : 0 < A := by
    dsimp only [A]
    split_ifs with h0
    · positivity
    · exact sq_pos_of_ne_zero h0
  have hA_low : q₀ ^ 2 ≤ A := by
    dsimp only [A]
    split_ifs with h0
    · rw [h0, zero_pow two_ne_zero]; positivity
    · exact le_rfl
  have hA_high : A * q₁ ^ 2 * Real.exp (2 * μ) ≤ 1 := by
    dsimp only [A]
    split_ifs with h0
    · have hden : 0 < q₁ ^ 2 * Real.exp (2 * μ) + 1 := by positivity
      calc 1 / (2 * (q₁ ^ 2 * Real.exp (2 * μ) + 1)) * q₁ ^ 2 * Real.exp (2 * μ)
          = (q₁ ^ 2 * Real.exp (2 * μ)) / (2 * (q₁ ^ 2 * Real.exp (2 * μ) + 1)) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr
            (by linarith [mul_nonneg (sq_nonneg q₁) (Real.exp_pos (2 * μ)).le])
    · exact hprod_lt
  refine ⟨μ, A, hμ, hA, fun {u v T} hT hbc0 hbc1 hVd ↦ ?_⟩
  let V : ℝ → ℝ := fun t ↦
    (∫ x in (0 : ℝ)..1, (Real.exp (-μ * x) / c₁) * u t x ^ 2) +
      A * ∫ x in (0 : ℝ)..1, (Real.exp (μ * x) / c₂) * v t x ^ 2
  let α : ℝ := μ * min c₁ c₂
  have hα : 0 < α := mul_pos hμ (lt_min hc₁ hc₂)
  let g : ℝ → ℝ := fun t ↦ Real.exp (α * t) * V t
  have hgd : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (α * t) * (α * V t +
        (-Real.exp (-μ) * u t 1 ^ 2 + u t 0 ^ 2 -
          μ * (∫ x in (0 : ℝ)..1, Real.exp (-μ * x) * u t x ^ 2) +
          A * (Real.exp μ * v t 1 ^ 2 - v t 0 ^ 2 -
            μ * ∫ x in (0 : ℝ)..1, Real.exp (μ * x) * v t x ^ 2)))) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t :=
      ((Real.hasDerivAt_exp (α * t)).comp t
        ((hasDerivAt_id' t).const_mul α)).congr_deriv (by ring)
    exact (he.mul (hVd t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_mem := interior_subset ht
        rw [(hgd t ht_mem).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hbdry : -Real.exp (-μ) * u t 1 ^ 2 + u t 0 ^ 2 +
            A * (Real.exp μ * v t 1 ^ 2 - v t 0 ^ 2) ≤ 0 := by
          rw [hbc0 t ht_mem, hbc1 t ht_mem]
          have h1 : (q₀ ^ 2 - A) * v t 0 ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
          have h2 : Real.exp (-μ) * (A * q₁ ^ 2 * Real.exp (2 * μ) - 1) * u t 1 ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)) (sq_nonneg _)
          have hexp : Real.exp (-μ) * Real.exp (2 * μ) = Real.exp μ := by
            rw [← Real.exp_add]; congr 1; ring
          have hrew : -Real.exp (-μ) * u t 1 ^ 2 + (q₀ * v t 0) ^ 2 +
              A * (Real.exp μ * (q₁ * u t 1) ^ 2 - v t 0 ^ 2) =
              (q₀ ^ 2 - A) * v t 0 ^ 2 +
              Real.exp (-μ) * (A * q₁ ^ 2 * Real.exp (2 * μ) - 1) * u t 1 ^ 2 := by
            rw [mul_pow, mul_pow, ← hexp]; ring
          linarith
        have hiu_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (-μ * x) * u t x ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
        have hiv_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (μ * x) * v t x ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
        have hIu : ∫ x in (0 : ℝ)..1, (Real.exp (-μ * x) / c₁) * u t x ^ 2 =
            c₁⁻¹ * ∫ x in (0 : ℝ)..1, Real.exp (-μ * x) * u t x ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ by ring
        have hIv : ∫ x in (0 : ℝ)..1, (Real.exp (μ * x) / c₂) * v t x ^ 2 =
            c₂⁻¹ * ∫ x in (0 : ℝ)..1, Real.exp (μ * x) * v t x ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ by ring
        have hα1 : α * c₁⁻¹ ≤ μ := by
          dsimp only [α]
          calc μ * min c₁ c₂ * c₁⁻¹ ≤ μ * c₁ * c₁⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le) (inv_nonneg.mpr hc₁.le)
            _ = μ := by field_simp [hc₁.ne']
        have hα2 : α * c₂⁻¹ ≤ μ := by
          dsimp only [α]
          calc μ * min c₁ c₂ * c₂⁻¹ ≤ μ * c₂ * c₂⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ.le) (inv_nonneg.mpr hc₂.le)
            _ = μ := by field_simp [hc₂.ne']
        have hbulk : α * V t - μ * (∫ x in (0 : ℝ)..1, Real.exp (-μ * x) * u t x ^ 2) -
            A * μ * (∫ x in (0 : ℝ)..1, Real.exp (μ * x) * v t x ^ 2) ≤ 0 := by
          dsimp only [V]
          rw [hIu, hIv]
          have h1 := mul_le_mul_of_nonneg_right hα1 hiu_nn
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2 hA.le) hiv_nn
          linarith
        linarith)
  have hle : g T ≤ g 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  calc V T = Real.exp (-α * T) * (Real.exp (α * T) * V T) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
    _ ≤ Real.exp (-α * T) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-μ * min c₁ c₂ * T) * V 0 := by dsimp only [α]; congr 2; ring

end CoupledHyperbolic2x2

end OptimizationDynamics.PDE.Hyperbolic.HyperbolicBackstepping1D
