/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Lyapunov.StabilityHierarchy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance

/-!
# Nonlinear Contraction Analysis and the Demidovich Criterion

Formalizes nonlinear incremental exponential stability (contraction analysis) on arbitrary
complete real Hilbert spaces `H`:

1. **`demidovich_contraction_hilbert`**: the Demidovich / Jacobian symmetric-part criterion
   `⟪v, Df t x v⟫ ≤ -c ‖v‖²` implies exponential convergence of arbitrary pairs of trajectories:
   `‖x t - y t‖ ≤ exp(-c (t - t₀)) ‖x t₀ - y t₀‖`.
2. **`contraction_incremental_iss`**: bounded additive disturbance `‖d s‖ ≤ D` yields the exact
   incremental ISS estimate `‖x t - y t‖ ≤ exp(-c (t - t₀)) ‖x t₀ - y t₀‖ + D / c`.
3. **`contraction_unique_equilibrium`**: an autonomous contracting system has at most one
   equilibrium, and every trajectory converges exponentially to it.
4. **`lohmiller_slotine_time_metric_contraction`**: time-varying positive-definite metric
   `m₁ I ⪯ M(t) ⪯ m₂ I` satisfying `Ṁ + M Df + Df† M ⪯ -2 c M` implies incremental exponential
   stability with overshoot factor `√(m₂ / m₁)`.
5. **`lohmiller_slotine_metric_contraction`**: full state-dependent Riemannian metric `M(t, x)`
   via the variational homotopy `δ(θ, s) = ∂_θ γ(θ, s)` and fundamental theorem of calculus.
6. **`discrete_demidovich_contraction`**: discrete-time Jacobian contraction and incremental ISS.

## References
* `[khalil2002]`, `[sontag1998]`
* Missing keys for integrator (not yet in `docs/references.bib`): `lohmiller1998`,
  `demidovich1961`, `pavlov2004`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

section HilbertContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Mean-value inner-product bound** from the Demidovich criterion:
if `⟪v, Df x v⟫ ≤ -c ‖v‖²` for all `x, v`, then `⟪x - y, f x - f y⟫ ≤ -c ‖x - y‖²`. -/
lemma inner_sub_le_of_demidovich
    {f : H → H} {Df : H → (H →L[ℝ] H)} {c : ℝ}
    (hderiv : ∀ x, HasFDerivAt f (Df x) x)
    (hdem : ∀ x v, ⟪v, Df x v⟫_ℝ ≤ -c * ‖v‖ ^ 2)
    (x y : H) :
    ⟪x - y, f x - f y⟫_ℝ ≤ -c * ‖x - y‖ ^ 2 := by
  let e : H := x - y
  let γ : ℝ → H := fun θ ↦ y + θ • e
  let φ : ℝ → ℝ := fun θ ↦ ⟪e, f (γ θ)⟫_ℝ
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ ⟪e, Df (γ θ) e⟫_ℝ θ := by
    intro θ
    have hγ : HasDerivAt γ e θ := by
      simpa [γ] using ((hasDerivAt_id θ).smul_const e).const_add y
    have hfγ : HasDerivAt (fun r ↦ f (γ r)) (Df (γ θ) e) θ :=
      (hderiv (γ θ)).comp_hasDerivAt θ hγ
    simpa [φ] using (hasDerivAt_const θ e).inner ℝ hfγ
  obtain ⟨θ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun r ↦ ⟪e, Df (γ r) e⟫_ℝ)
    (show (0 : ℝ) < 1 by norm_num)
    (fun r _ ↦ (hφ_deriv r).continuousAt.continuousWithinAt)
    (fun r _ ↦ hφ_deriv r)
  have h1 : φ 1 - φ 0 = ⟪e, f x - f y⟫_ℝ := by
    simp [φ, γ, e, inner_sub_right]
  have h2 : (φ 1 - φ 0) / (1 - 0) = φ 1 - φ 0 := by ring
  rw [h2, h1] at hslope
  linarith [hdem (γ θ) e]

/-- **Demidovich contraction theorem on real Hilbert spaces.**
If `f(t, ·)` is Fréchet differentiable with `⟪v, Df(t, x) v⟫ ≤ -c ‖v‖²` (`c > 0`), then any two
trajectories `x, y` on `[t₀, t]` contract exponentially at rate `c`:
`‖x t - y t‖ ≤ exp(-c * (t - t₀)) * ‖x t₀ - y t₀‖`. -/
@[main_result, folklore]
theorem demidovich_contraction_hilbert
    {f : ℝ → H → H} {Df : ℝ → H → (H →L[ℝ] H)} {c : ℝ} (_hc : 0 < c)
    (hderiv : ∀ t x, HasFDerivAt (f t) (Df t x) x)
    (hdem : ∀ t x v, ⟪v, Df t x v⟫_ℝ ≤ -c * ‖v‖ ^ 2)
    {x y : ℝ → H} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Icc t₀ t, HasDerivAt x (f s (x s)) s)
    (hy : ∀ s ∈ Icc t₀ t, HasDerivAt y (f s (y s)) s) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  let e : ℝ → H := fun s ↦ x s - y s
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * c * (s - t₀)) * ‖e s‖ ^ 2
  have hg_deriv : ∀ s ∈ Icc t₀ t,
      HasDerivAt g
        (Real.exp (2 * c * (s - t₀)) *
          (2 * c * ‖e s‖ ^ 2 + 2 * ⟪e s, f s (x s) - f s (y s)⟫_ℝ)) s := by
    intro s hs
    have he : HasDerivAt e (f s (x s) - f s (y s)) s := (hx s hs).sub (hy s hs)
    have hnsq : HasDerivAt (fun r ↦ ‖e r‖ ^ 2) (2 * ⟪e s, f s (x s) - f s (y s)⟫_ℝ) s := by
      have h := he.inner ℝ he
      simpa only [real_inner_self_eq_norm_sq, real_inner_comm (f s (x s) - f s (y s)) (e s),
        two_mul] using h
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * c * (r - t₀)))
        (Real.exp (2 * c * (s - t₀)) * (2 * c)) s := by
      have hlin : HasDerivAt (fun r ↦ 2 * c * (r - t₀)) (2 * c) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (2 * c)
      exact hlin.exp
    convert hexp.mul hnsq using 1
    ring
  have hg_anti : AntitoneOn g (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) ?_ ?_ ?_
    · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_deriv s (interior_subset hs)).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [inner_sub_le_of_demidovich (hderiv s) (hdem s) (x s) (y s)]
  have hle : g t ≤ g t₀ := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hsq : ‖e t‖ ^ 2 ≤ (Real.exp (-c * (t - t₀)) * ‖e t₀‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp_eq : Real.exp ((2 : ℕ) * (-c * (t - t₀))) = Real.exp (-(2 * c * (t - t₀))) := by
      push_cast; ring_nf
    rw [hexp_eq, Real.exp_neg]
    calc ‖e t‖ ^ 2
        = (Real.exp (2 * c * (t - t₀)))⁻¹ * (Real.exp (2 * c * (t - t₀)) * ‖e t‖ ^ 2) := by
            field_simp [(Real.exp_pos _).ne']
      _ ≤ (Real.exp (2 * c * (t - t₀)))⁻¹ * ‖e t₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.exp_pos _).le)
  have hnn : 0 ≤ Real.exp (-c * (t - t₀)) * ‖e t₀‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have := (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq
  exact this

/-- **Incremental input-to-state stability (ISS) for contracting systems.**
Under the Demidovich criterion `⟪v, Df(t, x) v⟫ ≤ -c ‖v‖²` (`c > 0`), any trajectory `x` perturbed
by an additive disturbance `d` with `‖d s‖ ≤ D` stays within
`exp(-c * (t - t₀)) * ‖x t₀ - y t₀‖ + D / c` of an unperturbed trajectory `y`. -/
@[main_result, folklore]
theorem contraction_incremental_iss
    {f : ℝ → H → H} {Df : ℝ → H → (H →L[ℝ] H)} {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hderiv : ∀ t x, HasFDerivAt (f t) (Df t x) x)
    (hdem : ∀ t x v, ⟪v, Df t x v⟫_ℝ ≤ -c * ‖v‖ ^ 2)
    {x y d : ℝ → H} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hd_le : ∀ s ∈ Icc t₀ t, ‖d s‖ ≤ D)
    (hx : ∀ s ∈ Icc t₀ t, HasDerivAt x (f s (x s) + d s) s)
    (hy : ∀ s ∈ Icc t₀ t, HasDerivAt y (f s (y s)) s) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ + D / c := by
  let e : ℝ → H := fun s ↦ x s - y s
  suffices hε : ∀ ε > 0,
      Real.sqrt (‖e t‖ ^ 2 + ε ^ 2) ≤
        Real.exp (-c * (t - t₀)) * Real.sqrt (‖e t₀‖ ^ 2 + ε ^ 2) + D / c + ε by
    have hlim : Tendsto (fun ε : ℝ ↦
        Real.exp (-c * (t - t₀)) * Real.sqrt (‖e t₀‖ ^ 2 + ε ^ 2) + D / c + ε)
        (𝓝[>] 0) (𝓝 (Real.exp (-c * (t - t₀)) * ‖e t₀‖ + D / c)) := by
      have hc1 : Continuous (fun ε : ℝ ↦
          Real.exp (-c * (t - t₀)) * Real.sqrt (‖e t₀‖ ^ 2 + ε ^ 2) + D / c + ε) := by
        fun_prop
      simpa [Real.sqrt_sq (norm_nonneg _)] using
        (hc1.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_l : Tendsto (fun ε : ℝ ↦ Real.sqrt (‖e t‖ ^ 2 + ε ^ 2))
        (𝓝[>] 0) (𝓝 ‖e t‖) := by
      have hc1 : Continuous (fun ε : ℝ ↦ Real.sqrt (‖e t‖ ^ 2 + ε ^ 2)) := by fun_prop
      simpa [Real.sqrt_sq (norm_nonneg _)] using
        (hc1.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlim_l hlim (eventually_of_mem self_mem_nhdsWithin hε)
  intro ε hε
  let h : ℝ → ℝ := fun s ↦ Real.sqrt (‖e s‖ ^ 2 + ε ^ 2)
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * (s - t₀)) * (h s - (D + c * ε) / c)
  have hh_pos : ∀ s, 0 < h s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
  have hh_deriv : ∀ s ∈ Icc t₀ t,
      HasDerivAt h (⟪e s, f s (x s) - f s (y s) + d s⟫_ℝ / h s) s := by
    intro s hs
    have he : HasDerivAt e (f s (x s) - f s (y s) + d s) s := by
      convert (hx s hs).sub (hy s hs) using 1; abel
    have hnsq : HasDerivAt (fun r ↦ ‖e r‖ ^ 2 + ε ^ 2)
        (2 * ⟪e s, f s (x s) - f s (y s) + d s⟫_ℝ) s := by
      have hi := he.inner ℝ he
      have h1 : HasDerivAt (fun r ↦ ‖e r‖ ^ 2)
          (2 * ⟪e s, f s (x s) - f s (y s) + d s⟫_ℝ) s := by
        simpa only [real_inner_self_eq_norm_sq,
          real_inner_comm (f s (x s) - f s (y s) + d s) (e s), two_mul] using hi
      simpa using h1.add_const (ε ^ 2)
    have hne : ‖e s‖ ^ 2 + ε ^ 2 ≠ 0 := (by positivity : 0 < ‖e s‖ ^ 2 + ε ^ 2).ne'
    have hsq := hnsq.sqrt hne
    convert hsq using 1
    dsimp [h]; ring
  have hg_deriv : ∀ s ∈ Icc t₀ t,
      HasDerivAt g
        (Real.exp (c * (s - t₀)) *
          (c * (h s - (D + c * ε) / c) + ⟪e s, f s (x s) - f s (y s) + d s⟫_ℝ / h s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (c * (r - t₀)))
        (Real.exp (c * (s - t₀)) * c) s := by
      have hlin : HasDerivAt (fun r ↦ c * (r - t₀)) c s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul c
      exact hlin.exp
    convert hexp.mul ((hh_deriv s hs).sub_const ((D + c * ε) / c)) using 1
    ring
  have hg_anti : AntitoneOn g (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) ?_ ?_ ?_
    · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem := interior_subset hs
      rw [(hg_deriv s hmem).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hdem_s := inner_sub_le_of_demidovich (hderiv s) (hdem s) (x s) (y s)
      have hcs : ⟪e s, d s⟫_ℝ ≤ D * ‖e s‖ :=
        (real_inner_le_norm (e s) (d s)).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd_le s hmem) (norm_nonneg _))
      have hnum : ⟪e s, f s (x s) - f s (y s) + d s⟫_ℝ ≤ -c * ‖e s‖ ^ 2 + D * ‖e s‖ := by
        rw [inner_add_right]; linarith
      have he_le_h : ‖e s‖ ≤ h s := by
        rw [show ‖e s‖ = Real.sqrt (‖e s‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hsq_eq : h s ^ 2 = ‖e s‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hε_le_h : ε ≤ h s := by
        rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε.le).symm]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖e s‖])
      have hdiv : ⟪e s, f s (x s) - f s (y s) + d s⟫_ℝ / h s ≤ -c * h s + c * ε + D := by
        rw [div_le_iff₀ (hh_pos s)]
        have h1 : -c * ‖e s‖ ^ 2 = -c * h s ^ 2 + c * ε ^ 2 := by rw [hsq_eq]; ring
        have h2 : c * ε ^ 2 ≤ c * ε * h s := by
          have : c * ε * ε ≤ c * ε * h s := mul_le_mul_of_nonneg_left hε_le_h (by positivity)
          linarith [show c * ε * ε = c * ε ^ 2 by ring]
        have h3 : D * ‖e s‖ ≤ D * h s := mul_le_mul_of_nonneg_left he_le_h hD
        nlinarith
      have hcancel : c * ((D + c * ε) / c) = D + c * ε := mul_div_cancel₀ _ hc.ne'
      linarith
  have hle : g t ≤ g t₀ := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hdiv_eq : (D + c * ε) / c = D / c + ε := by field_simp [hc.ne']
  have hstep : h t - (D / c + ε) ≤ Real.exp (-c * (t - t₀)) * (h t₀ - (D / c + ε)) := by
    rw [hdiv_eq] at hle
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * (t - t₀))).le
    have hmul : Real.exp (-c * (t - t₀)) * Real.exp (c * (t - t₀)) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [show Real.exp (-c * (t - t₀)) * (Real.exp (c * (t - t₀)) * (h t - (D / c + ε))) =
      h t - (D / c + ε) by rw [← mul_assoc, hmul, one_mul]]
  have hdrop : 0 ≤ Real.exp (-c * (t - t₀)) * (D / c + ε) := by positivity
  linarith

/-- An autonomous contracting vector field has at most one equilibrium. -/
theorem contraction_unique_equilibrium
    {f : H → H} {Df : H → (H →L[ℝ] H)} {c : ℝ} (hc : 0 < c)
    (hderiv : ∀ x, HasFDerivAt f (Df x) x)
    (hdem : ∀ x v, ⟪v, Df x v⟫_ℝ ≤ -c * ‖v‖ ^ 2)
    {xStar yStar : H} (hx : f xStar = 0) (hy : f yStar = 0) :
    xStar = yStar := by
  have h := inner_sub_le_of_demidovich hderiv hdem xStar yStar
  rw [hx, hy, sub_self, inner_zero_right] at h
  have hsq : ‖xStar - yStar‖ ^ 2 ≤ 0 := by nlinarith
  have hz : ‖xStar - yStar‖ = 0 := by nlinarith [norm_nonneg (xStar - yStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- **Time-varying metric Lohmiller–Slotine contraction.**
If a uniformly positive-definite self-adjoint metric `M(t)` satisfies
`m₁ ‖v‖² ≤ ⟪v, M(t) v⟫ ≤ m₂ ‖v‖²` and `⟪v, Ṁ(t) v⟫ + 2 ⟪v, M(t) Df(t, x) v⟫ ≤ -2 c ⟪v, M(t) v⟫`,
then any two trajectories satisfy
`‖x t - y t‖ ≤ √(m₂ / m₁) * exp(-c * (t - t₀)) * ‖x t₀ - y t₀‖`. -/
@[main_result, folklore]
theorem lohmiller_slotine_time_metric_contraction [CompleteSpace H]
    {f : ℝ → H → H} {Df : ℝ → H → (H →L[ℝ] H)}
    {M Mdot : ℝ → (H →L[ℝ] H)} {m₁ m₂ c : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (_hc : 0 < c)
    (hM_sym : ∀ s, IsSelfAdjoint (M s))
    (hM_bounds : ∀ s v, m₁ * ‖v‖ ^ 2 ≤ ⟪v, M s v⟫_ℝ ∧ ⟪v, M s v⟫_ℝ ≤ m₂ * ‖v‖ ^ 2)
    {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hM_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt M (Mdot s) s)
    (hderiv : ∀ s x, HasFDerivAt (f s) (Df s x) x)
    (hRic : ∀ s x v,
      ⟪v, Mdot s v⟫_ℝ + 2 * ⟪v, M s (Df s x v)⟫_ℝ ≤ -2 * c * ⟪v, M s v⟫_ℝ)
    {x y : ℝ → H}
    (hx : ∀ s ∈ Icc t₀ t, HasDerivAt x (f s (x s)) s)
    (hy : ∀ s ∈ Icc t₀ t, HasDerivAt y (f s (y s)) s) :
    ‖x t - y t‖ ≤ Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  let e : ℝ → H := fun s ↦ x s - y s
  let V : ℝ → ℝ := fun s ↦ ⟪e s, M s (e s)⟫_ℝ
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * c * (s - t₀)) * V s
  have hV_deriv : ∀ s ∈ Icc t₀ t,
      HasDerivAt V (⟪e s, Mdot s (e s)⟫_ℝ + 2 * ⟪e s, M s (f s (x s) - f s (y s))⟫_ℝ) s := by
    intro s hs
    have he : HasDerivAt e (f s (x s) - f s (y s)) s := (hx s hs).sub (hy s hs)
    have hMe : HasDerivAt (fun r ↦ M r (e r))
        (Mdot s (e s) + M s (f s (x s) - f s (y s))) s := by
      have h := (hM_deriv s hs).clm_apply he
      convert h using 1
    have hsym_eq : ⟪f s (x s) - f s (y s), M s (e s)⟫_ℝ =
        ⟪e s, M s (f s (x s) - f s (y s))⟫_ℝ := by
      have hsym : (M s).toLinearMap.IsSymmetric :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hM_sym s)
      calc ⟪f s (x s) - f s (y s), M s (e s)⟫_ℝ
          = ⟪M s (f s (x s) - f s (y s)), e s⟫_ℝ := (hsym _ _).symm
        _ = ⟪e s, M s (f s (x s) - f s (y s))⟫_ℝ := real_inner_comm _ _
    have hi := he.inner ℝ hMe
    convert hi using 1
    rw [inner_add_right, hsym_eq]; ring
  have hMV_bound : ∀ s, ⟪e s, M s (f s (x s) - f s (y s))⟫_ℝ ≤
      -(1 / 2 : ℝ) * ⟪e s, Mdot s (e s)⟫_ℝ - c * ⟪e s, M s (e s)⟫_ℝ := by
    intro s
    let γ : ℝ → H := fun θ ↦ y s + θ • e s
    let φ : ℝ → ℝ := fun θ ↦ ⟪e s, M s (f s (γ θ))⟫_ℝ
    have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ ⟪e s, M s (Df s (γ θ) (e s))⟫_ℝ θ := by
      intro θ
      have hγ : HasDerivAt γ (e s) θ := by
        simpa [γ] using ((hasDerivAt_id θ).smul_const (e s)).const_add (y s)
      have hfγ : HasDerivAt (fun r ↦ M s (f s (γ r))) (M s (Df s (γ θ) (e s))) θ :=
        (M s).hasFDerivAt.comp_hasDerivAt θ ((hderiv s (γ θ)).comp_hasDerivAt θ hγ)
      simpa [φ] using (hasDerivAt_const θ (e s)).inner ℝ hfγ
    obtain ⟨θ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun r ↦ ⟪e s, M s (Df s (γ r) (e s))⟫_ℝ) (show (0 : ℝ) < 1 by norm_num)
      (fun r _ ↦ (hφ_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hφ_deriv r)
    have h1 : φ 1 - φ 0 = ⟪e s, M s (f s (x s) - f s (y s))⟫_ℝ := by
      simp [φ, γ, e, map_sub, inner_sub_right]
    have h2 : (φ 1 - φ 0) / (1 - 0) = φ 1 - φ 0 := by ring
    rw [h2, h1] at hslope
    linarith [hRic s (γ θ) (e s)]
  have hg_deriv : ∀ s ∈ Icc t₀ t,
      HasDerivAt g (Real.exp (2 * c * (s - t₀)) *
        (2 * c * V s + ⟪e s, Mdot s (e s)⟫_ℝ + 2 * ⟪e s, M s (f s (x s) - f s (y s))⟫_ℝ)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * c * (r - t₀)))
        (Real.exp (2 * c * (s - t₀)) * (2 * c)) s := by
      have hlin : HasDerivAt (fun r ↦ 2 * c * (r - t₀)) (2 * c) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (2 * c)
      exact hlin.exp
    convert hexp.mul (hV_deriv s hs) using 1
    ring
  have hg_anti : AntitoneOn g (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) ?_ ?_ ?_
    · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_deriv s (interior_subset hs)).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [hMV_bound s]
  have hV_le : V t ≤ Real.exp (-2 * c * (t - t₀)) * V t₀ := by
    have h := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul] at h
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-2 * c * (t - t₀))).le
    have hcancel : Real.exp (-2 * c * (t - t₀)) * Real.exp (2 * c * (t - t₀)) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [show Real.exp (-2 * c * (t - t₀)) * (Real.exp (2 * c * (t - t₀)) * V t) = V t by
      rw [← mul_assoc, hcancel, one_mul]]
  have hsq : ‖e t‖ ^ 2 ≤ (Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖e t₀‖) ^ 2 := by
    have hlo : m₁ * ‖e t‖ ^ 2 ≤ V t := (hM_bounds t (e t)).1
    have hhi : V t₀ ≤ m₂ * ‖e t₀‖ ^ 2 := (hM_bounds t₀ (e t₀)).2
    have hrhs : (Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖e t₀‖) ^ 2 =
        (m₂ / m₁) * Real.exp (-2 * c * (t - t₀)) * ‖e t₀‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hm₂.le hm₁.le), ← Real.exp_nat_mul]
      congr 2; ring_nf
    rw [hrhs]
    have hstep : m₁ * ‖e t‖ ^ 2 ≤ Real.exp (-2 * c * (t - t₀)) * (m₂ * ‖e t₀‖ ^ 2) :=
      hlo.trans (hV_le.trans (mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le))
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hm₁.le)
    field_simp [hm₁.ne'] at hdiv ⊢
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Lohmiller–Slotine Riemannian metric contraction (state-dependent `M(t, x)`).**
For a smooth one-parameter family of trajectories `γ(θ, s)` connecting `y(s) = γ(0, s)` and
`x(s) = γ(1, s)` with variational vectors `δ(θ, s) = ∂_θ γ(θ, s)` solving
`∂_s δ(θ, s) = Df(s, γ(θ, s)) δ(θ, s)`, the generalized Jacobian inequality
`⟪v, Mdot v⟫ + 2 ⟪v, M Df v⟫ ≤ -2 c ⟪v, M v⟫` implies exponential incremental stability
`‖x t - y t‖ ≤ √(m₂ / m₁) * exp(-c * (t - t₀)) * ‖x t₀ - y t₀‖`. -/
@[main_result, folklore]
theorem lohmiller_slotine_metric_contraction [CompleteSpace H]
    {Df : ℝ → H → (H →L[ℝ] H)}
    {M : ℝ → H → (H →L[ℝ] H)} {Mdot : ℝ → H → (H →L[ℝ] H)}
    {m₁ m₂ c : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (_hc : 0 < c)
    (hM_sym : ∀ s z, IsSelfAdjoint (M s z))
    (hM_bounds : ∀ s z v, m₁ * ‖v‖ ^ 2 ≤ ⟪v, M s z v⟫_ℝ ∧ ⟪v, M s z v⟫_ℝ ≤ m₂ * ‖v‖ ^ 2)
    (hRic : ∀ s z v,
      ⟪v, Mdot s z v⟫_ℝ + 2 * ⟪v, M s z (Df s z v)⟫_ℝ ≤ -2 * c * ⟪v, M s z v⟫_ℝ)
    {γ δ : ℝ → ℝ → H} {x₀ y₀ : H} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hγ_deriv_θ : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ γ r t) (δ θ t) θ)
    (hδ_cont_t : ContinuousOn (fun θ ↦ δ θ t) (Icc 0 1))
    (hγ_init : ∀ θ ∈ Icc (0 : ℝ) 1, δ θ t₀ = x₀ - y₀)
    (hM_along : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc t₀ t,
      HasDerivAt (fun r ↦ M r (γ θ r)) (Mdot s (γ θ s)) s)
    (hδ_ode : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc t₀ t,
      HasDerivAt (fun r ↦ δ θ r) (Df s (γ θ s) (δ θ s)) s) :
    ‖γ 1 t - γ 0 t‖ ≤ Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖x₀ - y₀‖ := by
  have hδ_bound : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖δ θ t‖ ≤ Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖x₀ - y₀‖ := by
    intro θ hθ
    let V : ℝ → ℝ := fun s ↦ ⟪δ θ s, M s (γ θ s) (δ θ s)⟫_ℝ
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * c * (s - t₀)) * V s
    have hV_deriv : ∀ s ∈ Icc t₀ t,
        HasDerivAt V
          (⟪δ θ s, Mdot s (γ θ s) (δ θ s)⟫_ℝ +
            2 * ⟪δ θ s, M s (γ θ s) (Df s (γ θ s) (δ θ s))⟫_ℝ) s := by
      intro s hs
      have hMδ := (hM_along θ hθ s hs).clm_apply (hδ_ode θ hθ s hs)
      have hsym_eq : ⟪Df s (γ θ s) (δ θ s), M s (γ θ s) (δ θ s)⟫_ℝ =
          ⟪δ θ s, M s (γ θ s) (Df s (γ θ s) (δ θ s))⟫_ℝ := by
        have hsym : (M s (γ θ s)).toLinearMap.IsSymmetric :=
          ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hM_sym s (γ θ s))
        calc ⟪Df s (γ θ s) (δ θ s), M s (γ θ s) (δ θ s)⟫_ℝ
            = ⟪M s (γ θ s) (Df s (γ θ s) (δ θ s)), δ θ s⟫_ℝ := (hsym _ _).symm
          _ = ⟪δ θ s, M s (γ θ s) (Df s (γ θ s) (δ θ s))⟫_ℝ := real_inner_comm _ _
      have hi := (hδ_ode θ hθ s hs).inner ℝ hMδ
      convert hi using 1
      rw [inner_add_right, hsym_eq]; ring
    have hg_deriv : ∀ s ∈ Icc t₀ t,
        HasDerivAt g (Real.exp (2 * c * (s - t₀)) *
          (2 * c * V s + ⟪δ θ s, Mdot s (γ θ s) (δ θ s)⟫_ℝ +
            2 * ⟪δ θ s, M s (γ θ s) (Df s (γ θ s) (δ θ s))⟫_ℝ)) s := by
      intro s hs
      have hexp : HasDerivAt (fun r ↦ Real.exp (2 * c * (r - t₀)))
          (Real.exp (2 * c * (s - t₀)) * (2 * c)) s := by
        have hlin : HasDerivAt (fun r ↦ 2 * c * (r - t₀)) (2 * c) s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (2 * c)
        exact hlin.exp
      convert hexp.mul (hV_deriv s hs) using 1
      ring
    have hg_anti : AntitoneOn g (Icc t₀ t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) ?_ ?_ ?_
      · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs
        exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_deriv s (interior_subset hs)).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        linarith [hRic s (γ θ s) (δ θ s)]
    have hV_le : V t ≤ Real.exp (-2 * c * (t - t₀)) * V t₀ := by
      have h := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul] at h
      have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-2 * c * (t - t₀))).le
      have hcancel : Real.exp (-2 * c * (t - t₀)) * Real.exp (2 * c * (t - t₀)) = 1 := by
        rw [← Real.exp_add]; simp
      linarith [show Real.exp (-2 * c * (t - t₀)) * (Real.exp (2 * c * (t - t₀)) * V t) = V t by
        rw [← mul_assoc, hcancel, one_mul]]
    have hlo : m₁ * ‖δ θ t‖ ^ 2 ≤ V t := (hM_bounds t (γ θ t) (δ θ t)).1
    have hhi : V t₀ ≤ m₂ * ‖x₀ - y₀‖ ^ 2 := by
      rw [← hγ_init θ hθ]; exact (hM_bounds t₀ (γ θ t₀) (δ θ t₀)).2
    have hsq : ‖δ θ t‖ ^ 2 ≤ (Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖x₀ - y₀‖) ^ 2 := by
      have hrhs : (Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖x₀ - y₀‖) ^ 2 =
          (m₂ / m₁) * Real.exp (-2 * c * (t - t₀)) * ‖x₀ - y₀‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hm₂.le hm₁.le), ← Real.exp_nat_mul]
        congr 2; ring_nf
      rw [hrhs]
      have hstep : m₁ * ‖δ θ t‖ ^ 2 ≤ Real.exp (-2 * c * (t - t₀)) * (m₂ * ‖x₀ - y₀‖ ^ 2) :=
        hlo.trans (hV_le.trans (mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le))
      have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hm₁.le)
      field_simp [hm₁.ne'] at hdiv ⊢
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hftc : ∫ θ in (0 : ℝ)..1, δ θ t = γ 1 t - γ 0 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hγ_deriv_θ θ (by rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ))
      (hδ_cont_t.intervalIntegrable_of_Icc (by norm_num))
  rw [← hftc]
  calc ‖∫ θ in (0 : ℝ)..1, δ θ t‖
      ≤ ∫ θ in (0 : ℝ)..1, ‖δ θ t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _θ in (0 : ℝ)..1, (Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖x₀ - y₀‖) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hδ_cont_t.norm.intervalIntegrable_of_Icc (by norm_num))
          intervalIntegrable_const hδ_bound
    _ = Real.sqrt (m₂ / m₁) * Real.exp (-c * (t - t₀)) * ‖x₀ - y₀‖ := by simp

end HilbertContraction

section DiscreteContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Discrete-time Jacobian contraction and incremental ISS.**
If `‖Df k x‖ ≤ α` (`0 ≤ α < 1`), then two trajectories `x_{k+1} = f k (x_k) + d_k` and
`y_{k+1} = f k (y_k)` with `‖d_k‖ ≤ D` satisfy
`‖x_n - y_n‖ ≤ α ^ n * ‖x_0 - y_0‖ + D * (1 - α ^ n) / (1 - α)`. -/
@[main_result, folklore]
theorem discrete_demidovich_contraction
    {f : ℕ → E → E} {Df : ℕ → E → (E →L[ℝ] E)} {α D : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (_hD : 0 ≤ D)
    (hderiv : ∀ k x, HasFDerivAt (f k) (Df k x) x)
    (hbound : ∀ k x, ‖Df k x‖ ≤ α)
    {x y d : ℕ → E}
    (hx : ∀ k, x (k + 1) = f k (x k) + d k)
    (hy : ∀ k, y (k + 1) = f k (y k))
    (hd : ∀ k, ‖d k‖ ≤ D) (n : ℕ) :
    ‖x n - y n‖ ≤ α ^ n * ‖x 0 - y 0‖ + D * (1 - α ^ n) / (1 - α) := by
  have hlip : ∀ k u v, ‖f k u - f k v‖ ≤ α * ‖u - v‖ := fun k u v ↦
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hderiv k z).hasFDerivWithinAt) (fun z _ ↦ hbound k z) (mem_univ v) (mem_univ u)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ‖x (n + 1) - y (n + 1)‖ ≤ α * ‖x n - y n‖ + D := by
      rw [hx n, hy n]
      calc ‖(f n (x n) + d n) - f n (y n)‖
          = ‖(f n (x n) - f n (y n)) + d n‖ := by abel_nf
        _ ≤ ‖f n (x n) - f n (y n)‖ + ‖d n‖ := norm_add_le _ _
        _ ≤ α * ‖x n - y n‖ + D := add_le_add (hlip n (x n) (y n)) (hd n)
    have h1mα : 0 < 1 - α := sub_pos.mpr hα1
    calc ‖x (n + 1) - y (n + 1)‖
        ≤ α * (α ^ n * ‖x 0 - y 0‖ + D * (1 - α ^ n) / (1 - α)) + D :=
          hstep.trans (add_le_add (mul_le_mul_of_nonneg_left ih hα0) le_rfl)
      _ = α ^ (n + 1) * ‖x 0 - y 0‖ + D * (1 - α ^ (n + 1)) / (1 - α) := by
          rw [pow_succ']; field_simp [h1mα.ne']; ring

end DiscreteContraction

end OptimizationDynamics.Systems
