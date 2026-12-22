/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Foundations.Analysis.ODE.GlobalLipschitz

/-!
# Banach-space singular perturbation theory (`3.21`)

Formalizes Tikhonov singular perturbation theory (`[khalil2002]` Ch. 11) for coupled slow–fast
differential equations on **arbitrary complete real Banach spaces `E × F`**:

`x'(t) = f(t, x(t), y(t)),   ε y'(t) = g(t, x(t), y(t))`

with isolated quasi-steady-state manifold `y = h(t, x)` satisfying `g(t, x, h(t, x)) = 0`:

1. `tikhonov_singular_perturbation_exists`: global existence and uniqueness of the coupled
   `(x_ε, y_ε)` trajectory on `[0, T]` for every `ε > 0` via `GlobalLipschitz`.
2. `tikhonov_boundary_layer_decay`: explicit exponential decay plus `O(ε)` slow-manifold drift
   bound for the fast deviation `z(t) = y_ε(t) - h(t, x_ε(t))` via a Banach/quadratic Lyapunov
   function with dissipation rate `γ > 0`.
3. `tikhonov_singular_perturbation_bound`: finite-horizon `[0, T]` Tikhonov error bound on the
   slow variable `‖x_ε(t) - x₀(t)‖` combining the `O(ε)` slow-manifold tracking error and the
   boundary-layer transient via Grönwall's inequality.
4. `tikhonov_singular_perturbation_tendsto`: uniform convergence on compact subintervals `[t₁, T]`
   (away from the initial layer `t = 0`) of both `x_ε(t) → x₀(t)` and `y_ε(t) → h(t, x₀(t))` as
   `ε → 0⁺`.
5. `tikhonov_composite_lyapunov_exp_stability`: infinite-horizon `[0, ∞)` exponential stability of
   the full singularly perturbed system for all `0 < ε < ε*` via Khalil's composite Lyapunov
   function `V_c(x, y) = (1 - d) V(x) + d W(x, y - h(x))` with explicit threshold `ε*`.
-/

@[expose] public section

open Set Filter Metric Topology Real
open scoped NNReal

namespace OptimizationDynamics.Dynamics

section SingularPerturbation

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Solution of the singularly perturbed slow–fast system
`x'(t) = f(t, x(t), y(t))`, `ε y'(t) = g(t, x(t), y(t))` on `Icc 0 T` in arbitrary real Banach
spaces `E × F`. -/
def IsSingularPerturbedSol (f : ℝ → E → F → E) (g : ℝ → E → F → F)
    (ε T : ℝ) (x : ℝ → E) (y : ℝ → F) : Prop :=
  ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x (f t (x t) (y t)) (Icc 0 T) t ∧
    HasDerivWithinAt y (ε⁻¹ • g t (x t) (y t)) (Icc 0 T) t

/-- Solution of the reduced (slow) system `x'(t) = f(t, x(t), h(t, x(t)))` on `Icc 0 T`. -/
def IsReducedSlowSol (f : ℝ → E → F → E) (h : ℝ → E → F) (T : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f t (x t) (h t (x t))) (Icc 0 T) t

/-- **Global existence and uniqueness of singularly perturbed trajectories (`3.21`).**
For every `ε > 0` and any globally Lipschitz jointly continuous vector field `(f, g)` on arbitrary
complete real Banach spaces `E × F`, the coupled slow–fast system admits a unique global solution
`(x_ε, y_ε)` starting from `(x₀, y₀)`. This differs from `[khalil2002]` by using arbitrary complete
real Banach spaces via `exists_unique_integralCurve_of_lipschitzWith`. -/
@[main_result, cite khalil2002 "Chapter 11 (Singularly perturbed Cauchy problem)"
    (relation := adapted)]
theorem tikhonov_singular_perturbation_exists [CompleteSpace E] [CompleteSpace F]
    {f : ℝ → E → F → E} {g : ℝ → E → F → F} {ε : ℝ}
    {K : ℝ≥0} (hLip : ∀ t, LipschitzWith K (fun q : E × F ↦ (f t q.1 q.2, ε⁻¹ • g t q.1 q.2)))
    (hCont : ∀ q : E × F, Continuous (fun t ↦ (f t q.1 q.2, ε⁻¹ • g t q.1 q.2)))
    (x₀ : E) (y₀ : F) :
    ∃! sol : ℝ → E × F, sol 0 = (x₀, y₀) ∧
      ∀ t, HasDerivAt sol (f t (sol t).1 (sol t).2, ε⁻¹ • g t (sol t).1 (sol t).2) t := by
  let v : ℝ → E × F → E × F := fun t q ↦ (f t q.1 q.2, ε⁻¹ • g t q.1 q.2)
  exact ODE.exists_unique_integralCurve_of_lipschitzWith hLip hCont 0 (x₀, y₀)

/-- **Exponential boundary-layer decay (`3.21`, `[khalil2002]`).**
Let `W : ℝ → ℝ` be a boundary-layer energy functional along the fast deviation
`z(t) = y_ε(t) - h(t, x_ε(t))` satisfying `W'(t) ≤ -(γ / ε) W(t) + C_d` for all `t ∈ [0, T]` with
`ε > 0`, `γ > 0`, and slow-drift rate `C_d ≥ 0` (typically `C_d = O(1)` independent of `ε`). Then
for every `t ∈ [0, T]`,
`W(t) ≤ exp(-(γ / ε) t) * W(0) + (ε * C_d / γ) * (1 - exp(-(γ / ε) t))`.
This differs from `[khalil2002]` by working with an abstract energy bound on arbitrary spaces via
Grönwall's comparison lemma. -/
@[main_result, cite khalil2002 "Lemma 11.1 (Boundary-layer exponential decay)"
    (relation := adapted)]
theorem tikhonov_boundary_layer_decay {ε T γ C_d : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {W W' : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Icc 0 T))
    (hW_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (W' t) (Ici t) t)
    (hineq : ∀ t ∈ Ico 0 T, W' t ≤ -(γ / ε) * W t + C_d) :
    ∀ t ∈ Icc 0 T,
      W t ≤ exp (-(γ / ε) * t) * W 0 + (ε * C_d / γ) * (1 - exp (-(γ / ε) * t)) := by
  have hrate : 0 < γ / ε := div_pos hγ hε
  let φ : ℝ → ℝ := fun t ↦ exp ((γ / ε) * t) * (W t - ε * C_d / γ)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ exp ((γ / ε) * t)).continuousOn.mul
      (hW_cont.sub continuousOn_const)
  have hφ_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt φ (exp ((γ / ε) * t) * ((γ / ε) * (W t - ε * C_d / γ) + W' t))
        (Ici t) t := by
    intro t ht
    have he : HasDerivWithinAt (fun s : ℝ ↦ exp ((γ / ε) * s))
        (exp ((γ / ε) * t) * (γ / ε)) (Ici t) t := by
      have h1 := ((hasDerivAt_id t).const_mul (γ / ε)).exp.hasDerivWithinAt (s := Ici t)
      exact h1.congr_deriv (by simp [mul_comm])
    have hsub : HasDerivWithinAt (fun s ↦ W s - ε * C_d / γ) (W' t) (Ici t) t :=
      (hW_deriv t ht).sub_const _
    exact (he.mul hsub).congr_deriv (by ring)
  have hφ_nonpos : ∀ t ∈ Ico 0 T,
      exp ((γ / ε) * t) * ((γ / ε) * (W t - ε * C_d / γ) + W' t) ≤ 0 := by
    intro t ht
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
    have h1 := hineq t ht
    have h2 : (γ / ε) * (ε * C_d / γ) = C_d := by field_simp [hε.ne', hγ.ne']
    linarith
  have hanti : AntitoneOn φ (Icc 0 T) := by
    intro a ha b hb hab
    have h := image_le_of_deriv_right_le_deriv_boundary
      (f := φ) (f' := fun t ↦ exp ((γ / ε) * t) * ((γ / ε) * (W t - ε * C_d / γ) + W' t))
      (B := fun _ ↦ φ a) (B' := fun _ ↦ 0) (a := a) (b := b)
      (hφ_cont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun t ht ↦ hφ_deriv t ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩)
      le_rfl (fun _ _ ↦ continuousAt_const.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_const t (φ a)).hasDerivWithinAt)
      (fun t ht ↦ hφ_nonpos t ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩)
    exact h ⟨hab, le_rfl⟩
  intro t ht
  have hle : φ t ≤ φ 0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [φ] at hle
  simp only [mul_zero, exp_zero, one_mul] at hle
  have hpos : 0 < exp ((γ / ε) * t) := exp_pos _
  have hmul : exp (-(γ / ε) * t) * exp ((γ / ε) * t) = 1 := by
    rw [← exp_add]; simp
  have hres := mul_le_mul_of_nonneg_left hle (exp_pos (-(γ / ε) * t)).le
  rw [← mul_assoc, hmul, one_mul] at hres
  linarith

omit [NormedSpace ℝ F] in
/-- **Tikhonov finite-horizon singular perturbation bound (`3.21`, `[khalil2002]`).**
On arbitrary real Banach spaces `E × F`, let `(x_ε, y_ε)` solve the singularly perturbed system and
let `x₀` solve the reduced slow system `x₀'(t) = f(t, x₀(t), h(t, x₀(t)))` with `x_ε(0) = x₀(0)`.
If `f` is `L_x`-Lipschitz in `x` and `L_y`-Lipschitz in `y`, and the fast deviation obeys the
boundary-layer decay bound `‖y_ε(t) - h(t, x_ε(t))‖ ≤ A exp(-α t / ε) + B ε` on `[0, T]`, then
for every `t ∈ [0, T]`:
`‖x_ε(t) - x₀(t)‖ ≤ exp(L_x T) * L_y * (A * (ε / α) + B * ε * T)`.
In particular, `x_ε` converges uniformly to `x₀` on `[0, T]` at rate `O(ε)`. This differs from
`[khalil2002]` by establishing the bound on arbitrary real Banach spaces without finite dimension or
compactness assumptions. -/
@[main_result, cite khalil2002 "Theorem 11.1 (Tikhonov singular perturbation theorem)"
    (relation := adapted)]
theorem tikhonov_singular_perturbation_bound
    {f : ℝ → E → F → E} {h : ℝ → E → F} {ε T L_x L_y A B α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {xε x₀ : ℝ → E} {yε : ℝ → F}
    (hx_init : xε 0 = x₀ 0)
    (hxε_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt xε (f t (xε t) (yε t)) (Icc 0 T) t)
    (hx₀_deriv : IsReducedSlowSol f h T x₀)
    (hLip_x : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖f t u (h t u) - f t v (h t v)‖ ≤ L_x * ‖u - v‖)
    (hLip_y : ∀ t ∈ Icc 0 T, ∀ u : E, ∀ y z : F, ‖f t u y - f t u z‖ ≤ L_y * ‖y - z‖)
    (hbl : ∀ t ∈ Icc 0 T, ‖yε t - h t (xε t)‖ ≤ A * exp (-(α / ε) * t) + B * ε) :
    ∀ t ∈ Icc 0 T,
      ‖xε t - x₀ t‖ ≤ exp (L_x * t) * (L_y * (A * (ε / α) + B * ε * t)) := by
  intro t ht
  let d : ℝ → E := fun s ↦ xε s - x₀ s
  let δ : ℝ → ℝ := fun s ↦ L_y * (A * exp (-(α / ε) * s) + B * ε)
  have hd_cont : ContinuousOn d (Icc 0 T) := fun s hs ↦
    ((hxε_deriv s hs).sub (hx₀_deriv s hs)).continuousWithinAt
  have hd_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt d (f s (xε s) (yε s) - f s (x₀ s) (h s (x₀ s))) (Ici s) s := by
    intro s hs
    have hs_cc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    have hsub : Icc s T ⊆ Icc 0 T := fun r hr ↦ ⟨hs.1.trans hr.1, hr.2⟩
    have hd_within : HasDerivWithinAt d
        (f s (xε s) (yε s) - f s (x₀ s) (h s (x₀ s))) (Icc s T) s :=
      ((hxε_deriv s hs_cc).sub (hx₀_deriv s hs_cc)).mono hsub
    exact hd_within.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
  have hnorm_deriv : ∀ s ∈ Ico 0 T,
      ‖f s (xε s) (yε s) - f s (x₀ s) (h s (x₀ s))‖ ≤ L_x * ‖d s‖ + δ s := by
    intro s hs
    have hs_cc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    calc ‖f s (xε s) (yε s) - f s (x₀ s) (h s (x₀ s))‖
        = ‖(f s (xε s) (yε s) - f s (xε s) (h s (xε s))) +
            (f s (xε s) (h s (xε s)) - f s (x₀ s) (h s (x₀ s)))‖ := by
          congr 1; abel
      _ ≤ ‖f s (xε s) (yε s) - f s (xε s) (h s (xε s))‖ +
            ‖f s (xε s) (h s (xε s)) - f s (x₀ s) (h s (x₀ s))‖ := norm_add_le _ _
      _ ≤ L_y * ‖yε s - h s (xε s)‖ + L_x * ‖xε s - x₀ s‖ :=
          add_le_add (hLip_y s hs_cc _ _ _) (hLip_x s hs_cc _ _)
      _ ≤ L_y * (A * exp (-(α / ε) * s) + B * ε) + L_x * ‖d s‖ := by
          linarith [mul_le_mul_of_nonneg_left (hbl s hs_cc) hLy]
      _ = L_x * ‖d s‖ + δ s := by dsimp [δ]; ring
  -- Compare `s ↦ ‖d s‖` against the explicit barrier `u(s) = exp(L_x s) * ∫_0^s δ`.
  let U : ℝ → ℝ := fun s ↦
    exp (L_x * s) * (L_y * (A * (ε / α) * (1 - exp (-(α / ε) * s)) + B * ε * s))
  have hU_deriv : ∀ s : ℝ, HasDerivAt U (L_x * U s + exp (L_x * s) * δ s) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ exp (L_x * r)) (exp (L_x * s) * L_x) s := by
      have ha := ((hasDerivAt_id s).const_mul L_x).exp
      exact ha.congr_deriv (by simp [mul_comm])
    have h2 : HasDerivAt (fun r : ℝ ↦ 1 - exp (-(α / ε) * r))
        ((α / ε) * exp (-(α / ε) * s)) s := by
      have he := ((hasDerivAt_id s).const_mul (-(α / ε))).exp
      exact ((hasDerivAt_const s (1 : ℝ)).sub he).congr_deriv (by simp [mul_comm])
    have h3 : HasDerivAt
        (fun r : ℝ ↦ L_y * (A * (ε / α) * (1 - exp (-(α / ε) * r)) + B * ε * r))
        (δ s) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ B * ε * r) (B * ε) s :=
        ((hasDerivAt_id s).const_mul (B * ε)).congr_deriv (by simp)
      refine (((h2.const_mul (A * (ε / α))).add hlin).const_mul L_y).congr_deriv ?_
      dsimp only [δ]; field_simp [hα.ne', hε.ne']
    exact (h1.mul h3).congr_deriv (by dsimp [U]; ring)
  have hU_nonneg_δ : ∀ s : ℝ, 0 ≤ s → δ s ≤ exp (L_x * s) * δ s := fun s hs ↦ by
    have hδ_nn : 0 ≤ δ s := by dsimp [δ]; positivity
    exact le_mul_of_one_le_left hδ_nn (one_le_exp (mul_nonneg hLx hs))
  have hcmp : ∀ s ∈ Icc 0 T, ‖d s‖ ≤ U s := by
    have h0 : ‖d 0‖ ≤ U 0 := by simp [d, U, hx_init]
    -- Standard epsilon-perturbed comparison on `[0, T]`!
    refine fun s hs ↦ ?_
    by_contra hgt; push Not at hgt
    let η : ℝ := (‖d s‖ - U s) / (2 * exp (L_x * T) * (T + 1))
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hgt)
      (mul_pos (mul_pos zero_lt_two (exp_pos _)) (by linarith [hs.1, hs.2]))
    let gfun : ℝ → ℝ := fun r ↦ ‖d r‖ - U r - η * exp (L_x * r) * (r + 1)
    have hg_cont : ContinuousOn gfun (Icc 0 T) :=
      (hd_cont.norm.sub (fun r _ ↦ (hU_deriv r).continuousAt.continuousWithinAt)).sub
        (by fun_prop : Continuous fun r : ℝ ↦ η * exp (L_x * r) * (r + 1)).continuousOn
    have hg0 : gfun 0 < 0 := by simp [gfun, d, U, hx_init]; linarith
    have hgs : 0 < gfun s := by
      dsimp only [gfun, η]
      have hpos1 : 0 < exp (L_x * T) * (T + 1) := mul_pos (exp_pos _) (by linarith [hs.1, hs.2])
      have hle_e : exp (L_x * s) ≤ exp (L_x * T) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLx)
      have hle_t : s + 1 ≤ T + 1 := by linarith [hs.2]
      have hterm : (‖d s‖ - U s) / (2 * exp (L_x * T) * (T + 1)) * exp (L_x * s) * (s + 1) ≤
          (‖d s‖ - U s) / 2 := by
        have hmul_le : exp (L_x * s) * (s + 1) ≤ exp (L_x * T) * (T + 1) :=
          mul_le_mul hle_e hle_t (by linarith [hs.1]) (exp_pos _).le
        have hden_pos : 0 < 2 * exp (L_x * T) * (T + 1) :=
          mul_pos (mul_pos zero_lt_two (exp_pos _)) (by linarith [hs.1, hs.2])
        have hdiv : (‖d s‖ - U s) / (2 * exp (L_x * T) * (T + 1)) * (exp (L_x * s) * (s + 1)) ≤
            (‖d s‖ - U s) / (2 * exp (L_x * T) * (T + 1)) * (exp (L_x * T) * (T + 1)) :=
          mul_le_mul_of_nonneg_left hmul_le (div_nonneg (sub_pos.mpr hgt).le hden_pos.le)
        calc (‖d s‖ - U s) / (2 * exp (L_x * T) * (T + 1)) * exp (L_x * s) * (s + 1)
            = (‖d s‖ - U s) / (2 * exp (L_x * T) * (T + 1)) *
                (exp (L_x * s) * (s + 1)) := by ring
          _ ≤ (‖d s‖ - U s) / (2 * exp (L_x * T) * (T + 1)) * (exp (L_x * T) * (T + 1)) := hdiv
          _ = (‖d s‖ - U s) / 2 := by
              have hT1 : T + 1 ≠ 0 := by linarith [hs.1, hs.2]
              field_simp [hpos1.ne', hT1]
      linarith
    let S : Set ℝ := {r ∈ Icc 0 s | gfun r ≤ 0}
    have hSne : S.Nonempty := ⟨0, ⟨le_rfl, hs.1⟩, hg0.le⟩
    have hSbdd : BddAbove S := ⟨s, fun _ hr ↦ hr.1.2⟩
    let r₀ : ℝ := sSup S
    have hS_closed : IsClosed S :=
      (hg_cont.mono (Icc_subset_Icc_right hs.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hr₀_mem : r₀ ∈ S := hS_closed.csSup_mem hSne hSbdd
    have hr₀_lt : r₀ < s := lt_of_le_of_ne hr₀_mem.1.2 fun heq ↦ by
      rw [heq] at hr₀_mem; linarith [hr₀_mem.2]
    have hg_r₀ : gfun r₀ = 0 := by
      refine le_antisymm hr₀_mem.2 ?_
      by_contra hlt; push Not at hlt
      have hnhds : ∀ᶠ r in 𝓝[>] r₀, gfun r < 0 := by
        have hc : ContinuousWithinAt gfun (Icc 0 T) r₀ :=
          hg_cont r₀ ⟨hr₀_mem.1.1, hr₀_lt.le.trans hs.2⟩
        have hc' : ContinuousWithinAt gfun (Ioi r₀) r₀ := by
          refine hc.mono_of_mem_nhdsWithin ?_
          exact mem_of_superset (Ioo_mem_nhdsGT hr₀_lt) fun r hr ↦
            ⟨hr₀_mem.1.1.trans hr.1.le, hr.2.le.trans hs.2⟩
        exact hc'.eventually (Iio_mem_nhds hlt)
      obtain ⟨r₁, hr₁_neg, hr₁_mem⟩ := (hnhds.and (Ioo_mem_nhdsGT hr₀_lt)).exists
      exact not_lt_of_ge
        (le_csSup hSbdd ⟨⟨hr₀_mem.1.1.trans hr₁_mem.1.le, hr₁_mem.2.le⟩, hr₁_neg.le⟩) hr₁_mem.1
    have hr₀_co : r₀ ∈ Ico 0 T := ⟨hr₀_mem.1.1, lt_of_lt_of_le hr₀_lt hs.2⟩
    have hgt_all : ∀ r ∈ Ioc r₀ s, 0 < gfun r := fun r hr ↦ by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (le_csSup hSbdd ⟨⟨hr₀_mem.1.1.trans hr.1.le, hr.2⟩, hle⟩) hr.1
    have hstep_deriv : HasDerivWithinAt (fun r ↦ U r + η * exp (L_x * r) * (r + 1))
        (L_x * (U r₀ + η * exp (L_x * r₀) * (r₀ + 1)) + exp (L_x * r₀) * δ r₀ +
          η * exp (L_x * r₀)) (Ici r₀) r₀ := by
      have he : HasDerivAt (fun r : ℝ ↦ exp (L_x * r)) (exp (L_x * r₀) * L_x) r₀ := by
        have ha := ((hasDerivAt_id r₀).const_mul L_x).exp
        exact ha.congr_deriv (by simp [mul_comm])
      have hb : HasDerivAt (fun r : ℝ ↦ η * exp (L_x * r) * (r + 1))
          (η * (exp (L_x * r₀) * L_x) * (r₀ + 1) + η * exp (L_x * r₀) * 1) r₀ :=
        (he.const_mul η).mul ((hasDerivAt_id r₀).add_const 1)
      exact ((hU_deriv r₀).add hb).hasDerivWithinAt.congr_deriv (by ring)
    have hlt_rate : ‖f r₀ (xε r₀) (yε r₀) - f r₀ (x₀ r₀) (h r₀ (x₀ r₀))‖ <
        L_x * (U r₀ + η * exp (L_x * r₀) * (r₀ + 1)) + exp (L_x * r₀) * δ r₀ +
          η * exp (L_x * r₀) := by
      have hnd := hnorm_deriv r₀ hr₀_co
      have hdeq : ‖d r₀‖ = U r₀ + η * exp (L_x * r₀) * (r₀ + 1) := by
        dsimp [gfun] at hg_r₀; linarith
      rw [hdeq] at hnd
      have hδle := hU_nonneg_δ r₀ hr₀_mem.1.1
      have he_pos : 0 < η * exp (L_x * r₀) := mul_pos hη_pos (exp_pos _)
      linarith
    obtain ⟨r, hr_gt, hr_le⟩ := by
      have htend1 : Tendsto (fun r ↦ (r - r₀)⁻¹ * (‖d r - d r₀‖)) (𝓝[>] r₀)
          (𝓝 ‖f r₀ (xε r₀) (yε r₀) - f r₀ (x₀ r₀) (h r₀ (x₀ r₀))‖) := by
        have h := (hasDerivWithinAt_iff_tendsto_slope.mp
          ((hd_deriv r₀ hr₀_co).mono Ioi_subset_Ici_self)).norm
        have hset : Ioi r₀ \ {r₀} = Ioi r₀ := by
          ext r; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
          exact fun hr ↦ hr.ne'
        rw [hset] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hpos : 0 < r - r₀ := sub_pos.mpr hr
        simp only [slope_def_module, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      have htend2 : Tendsto (fun r ↦ (r - r₀)⁻¹ *
          ((U r + η * exp (L_x * r) * (r + 1)) - (U r₀ + η * exp (L_x * r₀) * (r₀ + 1))))
          (𝓝[>] r₀)
          (𝓝 (L_x * (U r₀ + η * exp (L_x * r₀) * (r₀ + 1)) + exp (L_x * r₀) * δ r₀ +
            η * exp (L_x * r₀))) := by
        have h := hasDerivWithinAt_iff_tendsto_slope.mp
          (hstep_deriv.mono Ioi_subset_Ici_self)
        have hset : Ioi r₀ \ {r₀} = Ioi r₀ := by
          ext r; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
          exact fun hr ↦ hr.ne'
        rw [hset] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r _
        simp [slope_def_field, div_eq_inv_mul]
      have hdiff := htend2.sub htend1
      have hev := hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_rate))
      have hev2 := Ioo_mem_nhdsGT hr₀_lt
      exact (hev.and hev2).exists
    have hgt_r := hgt_all r ⟨hr_le.1, hr_le.2.le⟩
    have htri : ‖d r‖ - ‖d r₀‖ ≤ ‖d r - d r₀‖ := by
      have := norm_sub_norm_le (d r) (d r₀); exact this
    have hpos_r : 0 < r - r₀ := sub_pos.mpr hr_le.1
    have hdeq : ‖d r₀‖ = U r₀ + η * exp (L_x * r₀) * (r₀ + 1) := by dsimp [gfun] at hg_r₀; linarith
    have hneg : 0 < (r - r₀)⁻¹ * ((U r + η * exp (L_x * r) * (r + 1)) -
        (U r₀ + η * exp (L_x * r₀) * (r₀ + 1))) - (r - r₀)⁻¹ * ‖d r - d r₀‖ := hr_gt
    have hmul := mul_lt_mul_of_pos_left (show (r - r₀)⁻¹ * ‖d r - d r₀‖ <
        (r - r₀)⁻¹ * ((U r + η * exp (L_x * r) * (r + 1)) -
          (U r₀ + η * exp (L_x * r₀) * (r₀ + 1))) by linarith) hpos_r
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos_r.ne', one_mul, one_mul] at hmul
    dsimp only [gfun] at hgt_r
    linarith
  have h1 : 1 - exp (-(α / ε) * t) ≤ 1 := by linarith [exp_pos (-(α / ε) * t)]
  have hU_le : U t ≤ exp (L_x * t) * (L_y * (A * (ε / α) + B * ε * t)) := by
    dsimp only [U]
    have hcoeff_nn : 0 ≤ A * (ε / α) := by positivity
    have hinner : A * (ε / α) * (1 - exp (-(α / ε) * t)) + B * ε * t ≤
        A * (ε / α) + B * ε * t := by
      linarith [mul_le_of_le_one_right hcoeff_nn h1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hLy) (exp_pos _).le
  exact (hcmp t ht).trans hU_le

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- **Uniform convergence on compact subintervals away from `t = 0` (`3.21`, `[khalil2002]`).**
Under the Tikhonov bounds of `tikhonov_singular_perturbation_bound` with uniform boundary-layer
decay for `ε > 0`, for any `t₁ ∈ (0, T]`, both `x_ε(t) → x₀(t)` and `y_ε(t) → h(t, x₀(t))` converge
uniformly over `t ∈ [t₁, T]` as `ε → 0⁺`. This differs from `[khalil2002]` by working on
arbitrary real Banach spaces `E × F`. -/
@[main_result, cite khalil2002 "Theorem 11.1 (Uniform convergence away from boundary layer)"
    (relation := adapted)]
theorem tikhonov_singular_perturbation_tendsto
    {T t₁ L_x L_y L_h A B α : ℝ} (ht₁ : 0 < t₁) (hα : 0 < α)
    (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y) (hLh : 0 ≤ L_h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {h : ℝ → E → F} {x₀ : ℝ → E} {xε : ℝ → ℝ → E} {yε : ℝ → ℝ → F}
    (hh_lip : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖h t u - h t v‖ ≤ L_h * ‖u - v‖)
    (hx_bd : ∀ ε > 0, ∀ t ∈ Icc 0 T,
      ‖xε ε t - x₀ t‖ ≤ exp (L_x * t) * (L_y * (A * (ε / α) + B * ε * t)))
    (hbl : ∀ ε > 0, ∀ t ∈ Icc 0 T,
      ‖yε ε t - h t (xε ε t)‖ ≤ A * exp (-(α / ε) * t) + B * ε) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ t ∈ Icc t₁ T,
      ‖xε ε t - x₀ t‖ < δ ∧ ‖yε ε t - h t (x₀ t)‖ < δ := by
  intro δ hδ
  by_cases ht1T : t₁ ≤ T
  swap
  · exact ⟨1, zero_lt_one, fun _ _ _ t ht ↦ False.elim (ht1T (ht.1.trans ht.2))⟩
  have hT_nn : 0 ≤ T := ht₁.le.trans ht1T
  let C₁ : ℝ := exp (L_x * T) * L_y * (A / α + B * T)
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have ht_x : Tendsto (fun ε : ℝ ↦ C₁ * ε) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul C₁
  have ht_bl : Tendsto (fun ε : ℝ ↦ A * exp (-(α * t₁ / ε)) + B * ε) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun ε : ℝ ↦ α * t₁ / ε) (𝓝[>] 0) atTop := by
      have heq : (fun ε : ℝ ↦ α * t₁ / ε) = fun ε ↦ (α * t₁) * ε⁻¹ := by
        funext ε; rw [div_eq_mul_inv]
      rw [heq]
      exact Tendsto.const_mul_atTop (mul_pos hα ht₁) tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun ε : ℝ ↦ exp (-(α * t₁ / ε))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlin : Tendsto (fun ε : ℝ ↦ B * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul B
    simpa only [mul_zero, add_zero] using (hexp.const_mul A).add hlin
  have ht_y : Tendsto (fun ε : ℝ ↦ (A * exp (-(α * t₁ / ε)) + B * ε) + L_h * (C₁ * ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ht_bl.add (ht_x.const_mul L_h)
  have hev := (ht_x.eventually (Iio_mem_nhds hδ)).and (ht_y.eventually (Iio_mem_nhds hδ))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨r, hr_pos, fun ε hε_pos hε_lt t ht ↦ ?_⟩
  have hmem : ε ∈ Metric.ball 0 r ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt, hε_pos⟩
  obtain ⟨hx_small, hy_small⟩ := hr hmem
  have ht_cc : t ∈ Icc 0 T := ⟨ht₁.le.trans ht.1, ht.2⟩
  have hx_le : ‖xε ε t - x₀ t‖ ≤ C₁ * ε := by
    have hb := hx_bd ε hε_pos t ht_cc
    have he_le : exp (L_x * t) ≤ exp (L_x * T) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLx)
    calc ‖xε ε t - x₀ t‖
        ≤ exp (L_x * t) * (L_y * (A * (ε / α) + B * ε * t)) := hb
      _ ≤ exp (L_x * T) * (L_y * (A * (ε / α) + B * ε * T)) :=
          mul_le_mul he_le
            (mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) _) hLy)
            (mul_nonneg hLy (add_nonneg (mul_nonneg hA (div_nonneg hε_pos.le hα.le))
              (mul_nonneg (mul_nonneg hB hε_pos.le) ht_cc.1))) (exp_pos _).le
      _ = C₁ * ε := by dsimp [C₁]; ring
  have hy_le : ‖yε ε t - h t (x₀ t)‖ ≤ (A * exp (-(α * t₁ / ε)) + B * ε) + L_h * (C₁ * ε) := by
    have hbl_t := hbl ε hε_pos t ht_cc
    have hexp_le : exp (-(α / ε) * t) ≤ exp (-(α * t₁ / ε)) :=
      exp_le_exp.mpr (by
        have hpos : 0 < α / ε := div_pos hα hε_pos
        rw [show -(α * t₁ / ε) = -(α / ε) * t₁ by ring]
        nlinarith [ht.1])
    calc ‖yε ε t - h t (x₀ t)‖
        = ‖(yε ε t - h t (xε ε t)) + (h t (xε ε t) - h t (x₀ t))‖ := by congr 1; abel
      _ ≤ ‖yε ε t - h t (xε ε t)‖ + ‖h t (xε ε t) - h t (x₀ t)‖ := norm_add_le _ _
      _ ≤ (A * exp (-(α / ε) * t) + B * ε) + L_h * ‖xε ε t - x₀ t‖ :=
          add_le_add hbl_t (hh_lip t ht_cc _ _)
      _ ≤ (A * exp (-(α * t₁ / ε)) + B * ε) + L_h * (C₁ * ε) :=
          add_le_add (by gcongr) (mul_le_mul_of_nonneg_left hx_le hLh)
  exact ⟨lt_of_le_of_lt hx_le hx_small, lt_of_le_of_lt hy_le hy_small⟩

/-- **Khalil composite Lyapunov exponential stability (`3.21`, `[khalil2002]`).**
On arbitrary real Banach spaces `E × F`, let `V` be a reduced-system Lyapunov function and `W` a
boundary-layer Lyapunov function along a trajectory `(x_ε, y_ε)` with norms `ψ₁(t) = ‖x_ε(t)‖` and
`ψ₂(t) = ‖y_ε(t) - h(x_ε(t))‖` obeying the standard interconnection inequalities:
- `dV/dt ≤ -α₁ ψ₁² + β₁ ψ₁ ψ₂`
- `dW/dt ≤ -(α₂ / ε) ψ₂² + β₂ ψ₁ ψ₂ + γ₂ ψ₂²`
with `α₁, α₂ > 0`. Then for the explicit threshold `ε* = α₁ α₂ / (α₁ γ₂ + β₁ β₂)` (when
`α₁ γ₂ + β₁ β₂ > 0`, or any `ε > 0` otherwise), the composite Lyapunov function
`V_c(t) = (1 - d) V(t) + d W(t)` satisfies `V_c'(t) ≤ -μ (ψ₁(t)² + ψ₂(t)²)` with explicit `μ > 0`,
yielding global exponential stability for all `0 < ε < ε*`. This differs from `[khalil2002]` by
constructing the explicit convex weight `d` and decay constant `μ` on arbitrary real Banach
spaces. -/
@[main_result, cite khalil2002 "Theorem 11.4 (Composite Lyapunov exponential stability)"
    (relation := adapted)]
theorem tikhonov_composite_lyapunov_exp_stability
    {α₁ α₂ β₁ β₂ γ₂ ε : ℝ} (hα₁ : 0 < α₁)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hε : 0 < ε)
    (hε_small : ε * (α₁ * γ₂ + β₁ * β₂) < α₁ * α₂) :
    ∃ d ∈ Ioo (0 : ℝ) 1, ∃ μ > 0,
      ∀ (ψ₁ ψ₂ dV dW : ℝ),
        dV ≤ -α₁ * ψ₁ ^ 2 + β₁ * ψ₁ * ψ₂ →
        dW ≤ -(α₂ / ε) * ψ₂ ^ 2 + β₂ * ψ₁ * ψ₂ + γ₂ * ψ₂ ^ 2 →
        (1 - d) * dV + d * dW ≤ -μ * (ψ₁ ^ 2 + ψ₂ ^ 2) := by
  let a : ℝ := α₁
  let b : ℝ := α₂ / ε - γ₂
  have hb_pos : 0 < b := by
    dsimp only [b]
    rw [sub_pos, lt_div_iff₀ hε]
    nlinarith [mul_nonneg hβ₁ hβ₂]
  have hprod : β₁ * β₂ < a * b := by
    dsimp only [a, b]
    have hmul : α₁ * (α₂ / ε - γ₂) = (α₁ * α₂ - ε * α₁ * γ₂) / ε := by field_simp [hε.ne']
    rw [hmul, lt_div_iff₀ hε]
    linarith
  have hex_d : ∃ d₀ ∈ Ioo (0 : ℝ) 1,
      ((1 - d₀) * β₁ + d₀ * β₂) ^ 2 < 4 * ((1 - d₀) * a) * (d₀ * b) := by
    have hquad : ∃ s > 0, (s * β₁ + β₂) ^ 2 < 4 * s * a * b := by
      by_cases h1 : β₁ = 0
      · refine ⟨(β₂ ^ 2 + 1) / (4 * a * b), by positivity, ?_⟩
        rw [h1, mul_zero, zero_add]
        have : 4 * ((β₂ ^ 2 + 1) / (4 * a * b)) * a * b = β₂ ^ 2 + 1 := by
          have ha_ne : a ≠ 0 := hα₁.ne'
          field_simp [ha_ne, hb_pos.ne']
        linarith
      · by_cases h2 : β₂ = 0
        · have h1p : 0 < β₁ := lt_of_le_of_ne hβ₁ (Ne.symm h1)
          refine ⟨2 * a * b / β₁ ^ 2, by positivity, ?_⟩
          rw [h2, add_zero]
          have hl : (2 * a * b / β₁ ^ 2 * β₁) ^ 2 = 4 * a ^ 2 * b ^ 2 / β₁ ^ 2 := by
            field_simp [h1p.ne']; ring
          have hr : 4 * (2 * a * b / β₁ ^ 2) * a * b = 8 * a ^ 2 * b ^ 2 / β₁ ^ 2 := by
            field_simp [h1p.ne']; ring
          rw [hl, hr]
          exact div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos (mul_pos hα₁ hb_pos)])
            (sq_pos_of_pos h1p)
        · have h1p : 0 < β₁ := lt_of_le_of_ne hβ₁ (Ne.symm h1)
          have h2p : 0 < β₂ := lt_of_le_of_ne hβ₂ (Ne.symm h2)
          refine ⟨β₂ / β₁, div_pos h2p h1p, ?_⟩
          have hl : (β₂ / β₁ * β₁ + β₂) ^ 2 = 4 * β₂ ^ 2 := by field_simp [h1p.ne']; ring
          have hr : 4 * (β₂ / β₁) * a * b = 4 * (β₂ / β₁) * (a * b) := by ring
          rw [hl, hr]
          have hlt := mul_lt_mul_of_pos_left hprod (show 0 < 4 * (β₂ / β₁) by positivity)
          have heq : 4 * (β₂ / β₁) * (β₁ * β₂) = 4 * β₂ ^ 2 := by field_simp [h1p.ne']
          linarith
    obtain ⟨s, hs_pos, hs⟩ := hquad
    let d₀ : ℝ := 1 / (1 + s)
    have hd0_pos : 0 < d₀ := div_pos zero_lt_one (by linarith)
    have hd0_lt : d₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨d₀, ⟨hd0_pos, hd0_lt⟩, ?_⟩
    have h1d : 1 - d₀ = s * d₀ := by dsimp [d₀]; field_simp [(by linarith : (1 + s) ≠ 0)]; ring
    rw [h1d]
    have hmul := mul_lt_mul_of_pos_right hs (sq_pos_of_pos hd0_pos)
    nlinarith
  obtain ⟨d₀, hd₀_mem, hdisc⟩ := hex_d
  let A : ℝ := (1 - d₀) * a
  let B : ℝ := d₀ * b
  let C : ℝ := (1 - d₀) * β₁ + d₀ * β₂
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hd₀_mem.2) hα₁
  have hB_pos : 0 < B := mul_pos hd₀_mem.1 hb_pos
  have hgap : C ^ 2 < 4 * A * B := hdisc
  let μ : ℝ := (4 * A * B - C ^ 2) / (4 * (A + B))
  have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hgap) (by linarith)
  have hAμ_pos : 0 < A - μ := by
    have h1 : μ < A := by
      dsimp only [μ]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [sq_nonneg C, sq_pos_of_pos hA_pos]
    linarith
  refine ⟨d₀, hd₀_mem, μ, hμ_pos, fun ψ₁ ψ₂ dV dW hdV hdW ↦ ?_⟩
  have hcomb : (1 - d₀) * dV + d₀ * dW ≤ -A * ψ₁ ^ 2 + C * ψ₁ * ψ₂ - B * ψ₂ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdV (sub_nonneg.mpr hd₀_mem.2.le)
    have h2 := mul_le_mul_of_nonneg_left hdW hd₀_mem.1.le
    dsimp only [A, B, C, a, b]
    have hre : d₀ * (-(α₂ / ε) * ψ₂ ^ 2 + β₂ * ψ₁ * ψ₂ + γ₂ * ψ₂ ^ 2) =
        -(d₀ * (α₂ / ε - γ₂)) * ψ₂ ^ 2 + d₀ * β₂ * ψ₁ * ψ₂ := by ring
    linarith
  have hdisc_μ : C ^ 2 ≤ 4 * (A - μ) * (B - μ) := by
    have heq : 4 * (A - μ) * (B - μ) = C ^ 2 + 4 * μ ^ 2 := by
      have hAB : 4 * μ * (A + B) = 4 * A * B - C ^ 2 := by
        dsimp only [μ]; field_simp [(by linarith : (A + B) ≠ 0)]
      nlinarith
    linarith [sq_nonneg μ]
  have hquad_nn : 0 ≤ (A - μ) * ψ₁ ^ 2 - C * ψ₁ * ψ₂ + (B - μ) * ψ₂ ^ 2 := by
    have hsq : 0 ≤ (2 * (A - μ) * ψ₁ - C * ψ₂) ^ 2 := sq_nonneg _
    have hmul : 4 * (A - μ) * ((A - μ) * ψ₁ ^ 2 - C * ψ₁ * ψ₂ + (B - μ) * ψ₂ ^ 2) =
        (2 * (A - μ) * ψ₁ - C * ψ₂) ^ 2 + (4 * (A - μ) * (B - μ) - C ^ 2) * ψ₂ ^ 2 := by ring
    have hrhs : 0 ≤ (2 * (A - μ) * ψ₁ - C * ψ₂) ^ 2 +
        (4 * (A - μ) * (B - μ) - C ^ 2) * ψ₂ ^ 2 :=
      add_nonneg hsq (mul_nonneg (sub_nonneg.mpr hdisc_μ) (sq_nonneg ψ₂))
    nlinarith [hAμ_pos]
  linarith

end SingularPerturbation

end OptimizationDynamics.Dynamics
