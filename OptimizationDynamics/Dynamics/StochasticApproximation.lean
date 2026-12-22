/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted
public import OptimizationDynamics.Dynamics.FixedPoint.Iteration
import OptimizationDynamics.Foundations.Probability.Martingale.RobbinsSiegmund
import OptimizationDynamics.Probability.RobbinsSiegmund
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Stochastic approximation: one-step estimates

The *stochastic approximation* (Robbins–Monro) iteration for a zero `x⋆` of a vector field
`g : E → E` on a real Hilbert space is

`x (n + 1) = x n - γ n • (g (x n) + ξ n)`,

with step sizes `γ n ≥ 0` and noise `ξ n` that is centered given the past, `μ[ξ n | ℱ n] = 0`.
If `g` is coercive at `x⋆`, `κ ‖v - x⋆‖² ≤ ⟪g v, v - x⋆⟫`, and has linear growth at `x⋆`,
`‖g v‖ ≤ L ‖v - x⋆‖`, and the conditional second moments of the noise grow at most quadratically,
`μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - x⋆‖²`, then `V n = ‖x n - x⋆‖²` is an almost supermartingale:

`μ[V (n + 1) | ℱ n] ≤ (1 + 2 (L² + B) γ n²) V n + 2 A γ n² - 2 κ γ n V n`.

The Robbins–Siegmund theorem then gives almost-sure convergence of `x n` to `x⋆` under
`∑ γ n = ∞`, `∑ γ n² < ∞` (`OptimizationDynamics.robbinsMonro_almost_sure_convergence`).

## Main results

* `OptimizationDynamics.norm_sub_smul_add_sub_sq_le`: the deterministic one-step expansion.
* `OptimizationDynamics.memLp_two_of_eq_sub_smul`: square integrability propagates along the
  iteration.
* `OptimizationDynamics.condExp_norm_sub_sq_le_of_eq_sub_smul`: the conditional drift inequality.
* `OptimizationDynamics.ae_tendsto_zero_of_condExp_le`: an almost supermartingale whose decrease is
  `γ n V n` with `∑ γ n = ∞` and summable perturbations tends to `0` almost surely;
  `OptimizationDynamics.ae_tendsto_of_condExp_norm_sub_sq_le` is its form for `V n = ‖x n - x⋆‖²`.

## References

* [robbins1951], [robbins1971]
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section Recursion

variable {Ω E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One Robbins–Monro step with drift `g`, step size `γ`, and noise observation `ξ`. -/
@[expose]
def robbinsMonroStep (g : E → E) (γ : ℝ) (ξ x : E) : E := x - γ • (g x + ξ)

/-- The Robbins–Monro recursion with drift `g`, deterministic step sizes `γ`, and additive
noise `ξ`. The update at time `n` uses the noise revealed between times `n` and `n + 1`. -/
@[expose]
def robbinsMonro (g : E → E) (γ : ℕ → ℝ) (ξ : ℕ → Ω → E) (x₀ : Ω → E) : ℕ → Ω → E
  | 0 => x₀
  | n + 1 => fun ω ↦ robbinsMonroStep g (γ n) (ξ n ω) (robbinsMonro g γ ξ x₀ n ω)

/-- The Robbins–Monro iterates, evaluated on the supplied noise path. -/
abbrev robbinsMonroIterate (g : E → E) (γ : ℕ → ℝ) (ξ : ℕ → Ω → E) (x₀ : Ω → E) : ℕ → Ω → E :=
  robbinsMonro g γ ξ x₀

@[simp]
theorem robbinsMonro_zero (g : E → E) (γ : ℕ → ℝ) (ξ : ℕ → Ω → E) (x₀ : Ω → E) :
    robbinsMonro g γ ξ x₀ 0 = x₀ := rfl

theorem robbinsMonro_succ (g : E → E) (γ : ℕ → ℝ) (ξ : ℕ → Ω → E) (x₀ : Ω → E)
    (n : ℕ) (ω : Ω) :
    robbinsMonro g γ ξ x₀ (n + 1) ω =
      robbinsMonro g γ ξ x₀ n ω - γ n • (g (robbinsMonro g γ ξ x₀ n ω) + ξ n ω) := rfl

/-- With the observations fixed, Robbins–Monro satisfies the scheduled update predicate. -/
theorem isIteration_robbinsMonroIterate (g : E → E) (γ : ℕ → ℝ)
    (ξ : ℕ → Ω → E) (x₀ : Ω → E) :
    IsIteration (fun n x ω ↦ robbinsMonroStep g (γ n) (ξ n ω) (x ω)) x₀
      (robbinsMonroIterate g γ ξ x₀) := ⟨rfl, fun _ ↦ rfl⟩

end Recursion

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → E} {xStar v w : E}
  {γ κ L : ℝ}

/-- **One noisy step.** If `g` is `κ`-coercive at `x⋆` at the point `v`,
`κ ‖v - x⋆‖² ≤ ⟪g v, v - x⋆⟫`, and `‖g v‖ ≤ L ‖v - x⋆‖`, then for `γ ≥ 0` and any perturbation
`w`,
`‖v - γ (g v + w) - x⋆‖² ≤ (1 - 2κγ + 2L²γ²) ‖v - x⋆‖² - 2γ ⟪v - x⋆, w⟫ + 2γ² ‖w‖²`. -/
theorem norm_sub_smul_add_sub_sq_le (hγ : 0 ≤ γ)
    (hmono : κ * ‖v - xStar‖ ^ 2 ≤ ⟪g v, v - xStar⟫_ℝ) (hlip : ‖g v‖ ≤ L * ‖v - xStar‖) :
    ‖v - γ • (g v + w) - xStar‖ ^ 2 ≤
      (1 - 2 * κ * γ + 2 * L ^ 2 * γ ^ 2) * ‖v - xStar‖ ^ 2 - 2 * γ * ⟪v - xStar, w⟫_ℝ +
        2 * γ ^ 2 * ‖w‖ ^ 2 := by
  have h : v - γ • (g v + w) - xStar = (v - xStar) - γ • (g v + w) := by abel
  rw [h, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_add_right, real_inner_comm (g v)]
  have hgsq : ‖g v‖ ^ 2 ≤ L ^ 2 * ‖v - xStar‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hsum : ‖g v + w‖ ^ 2 ≤ 2 * L ^ 2 * ‖v - xStar‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g v) w) 2,
      sq_nonneg (‖g v‖ - ‖w‖)]
  nlinarith [mul_le_mul_of_nonneg_left hmono hγ, mul_le_mul_of_nonneg_left hsum (sq_nonneg γ)]

end Deterministic

section Conditional

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → E} {xStar : E}
  {γ κ L A B : ℝ} {v w y : Ω → E}

/-- **Square integrability along the iteration.** If `y = v - γ (g ∘ v + w)` is a.e. strongly
measurable, `‖g u‖ ≤ L ‖u - x⋆‖` and `v`, `w` are square integrable, then so is `y` (on a finite
measure space). -/
theorem memLp_two_of_eq_sub_smul [IsFiniteMeasure μ] (hlip : ∀ u, ‖g u‖ ≤ L * ‖u - xStar‖)
    (hy : AEStronglyMeasurable y μ) (hupdate : ∀ ω, y ω = v ω - γ • (g (v ω) + w ω))
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) : MemLp y 2 μ := by
  have hG : MemLp (fun ω ↦ ‖v ω‖ + |γ| * (|L| * (‖v ω‖ + ‖xStar‖) + ‖w ω‖)) 2 μ :=
    hv.norm.add (((hv.norm.add (memLp_const _)).const_mul |L|).add hw.norm |>.const_mul |γ|)
  refine hG.of_le hy (ae_of_all _ fun ω ↦ ?_)
  have hg : ‖g (v ω)‖ ≤ |L| * (‖v ω‖ + ‖xStar‖) :=
    (hlip _).trans (mul_le_mul (le_abs_self L) (norm_sub_le _ _) (norm_nonneg _) (abs_nonneg L))
  have hGnn : 0 ≤ ‖v ω‖ + |γ| * (|L| * (‖v ω‖ + ‖xStar‖) + ‖w ω‖) := by positivity
  rw [Real.norm_of_nonneg hGnn, hupdate ω]
  calc ‖v ω - γ • (g (v ω) + w ω)‖ ≤ ‖v ω‖ + |γ| * (‖g (v ω)‖ + ‖w ω‖) := by
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg γ)
    _ ≤ ‖v ω‖ + |γ| * (|L| * (‖v ω‖ + ‖xStar‖) + ‖w ω‖) := by gcongr

/-- `⟪v - x⋆, w⟫` is integrable when `v` and `w` are square integrable. -/
private theorem integrable_inner_sub [IsFiniteMeasure μ] (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun ω ↦ ⟪v ω - xStar, w ω⟫_ℝ) μ := by
  have hd : MemLp (fun ω ↦ v ω - xStar) 2 μ := hv.sub (memLp_const xStar)
  refine (hd.norm.integrable_sq.add hw.norm.integrable_sq).mono'
    (hd.aestronglyMeasurable.inner hw.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  change ‖v ω - xStar‖ * ‖w ω‖ ≤ ‖v ω - xStar‖ ^ 2 + ‖w ω‖ ^ 2
  nlinarith [sq_nonneg (‖v ω - xStar‖ - ‖w ω‖), norm_nonneg (v ω - xStar), norm_nonneg (w ω)]

/-- **The conditional drift inequality of stochastic approximation.** Let `m ≤ m0`, let `v` be
`m`-strongly measurable and square integrable, let the noise `w` be square integrable, centered
given `m` (`μ[w | m] = 0`), with conditional second moment `μ[‖w‖² | m] ≤ A + B ‖v - x⋆‖²`, and
let `y = v - γ (g ∘ v + w)` with `‖y - x⋆‖²` integrable, where `γ ≥ 0` and `g` is `κ`-coercive
at `x⋆` with `‖g u‖ ≤ L ‖u - x⋆‖`. Then
`μ[‖y - x⋆‖² | m] ≤ (1 + 2 (L² + B) γ²) ‖v - x⋆‖² + 2 A γ² - 2 κ γ ‖v - x⋆‖²` almost everywhere. -/
theorem condExp_norm_sub_sq_le_of_eq_sub_smul [CompleteSpace E] [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) (hγ : 0 ≤ γ)
    (hmono : ∀ u, κ * ‖u - xStar‖ ^ 2 ≤ ⟪g u, u - xStar⟫_ℝ) (hlip : ∀ u, ‖g u‖ ≤ L * ‖u - xStar‖)
    (hvm : StronglyMeasurable[m] v) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hy : Integrable (fun ω ↦ ‖y ω - xStar‖ ^ 2) μ)
    (hupdate : ∀ ω, y ω = v ω - γ • (g (v ω) + w ω)) (hmean : μ[w | m] =ᵐ[μ] 0)
    (hvar : μ[fun ω ↦ ‖w ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ A + B * ‖v ω - xStar‖ ^ 2) :
    μ[fun ω ↦ ‖y ω - xStar‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦
      (1 + 2 * (L ^ 2 + B) * γ ^ 2) * ‖v ω - xStar‖ ^ 2 + 2 * A * γ ^ 2 -
        2 * κ * γ * ‖v ω - xStar‖ ^ 2 := by
  set c : ℝ := 1 - 2 * κ * γ + 2 * L ^ 2 * γ ^ 2 with hc
  set V : Ω → ℝ := fun ω ↦ ‖v ω - xStar‖ ^ 2 with hVdef
  set I : Ω → ℝ := fun ω ↦ ⟪v ω - xStar, w ω⟫_ℝ with hIdef
  set W : Ω → ℝ := fun ω ↦ ‖w ω‖ ^ 2 with hWdef
  have hVi : Integrable V μ := (hv.sub (memLp_const xStar)).norm.integrable_sq
  have hIi : Integrable I μ := integrable_inner_sub hv hw
  have hWi : Integrable W μ := hw.norm.integrable_sq
  have hVm : StronglyMeasurable[m] V := ((hvm.sub stronglyMeasurable_const).norm).pow 2
  -- the cross term is conditionally centered
  have hI0 : μ[I | m] =ᵐ[μ] 0 := by
    have hpull : μ[I | m] =ᵐ[μ] fun ω ↦ ⟪v ω - xStar, (μ[w | m]) ω⟫_ℝ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hvm.sub stronglyMeasurable_const)
        hIi (hw.integrable one_le_two)
    filter_upwards [hpull, hmean] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, inner_zero_right, Pi.zero_apply]
  -- pointwise majorant
  have hpt : (fun ω ↦ ‖y ω - xStar‖ ^ 2) ≤ᵐ[μ] c • V + ((-(2 * γ)) • I + (2 * γ ^ 2) • W) :=
    ae_of_all _ fun ω ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVdef, hIdef, hWdef, hupdate ω]
      have := norm_sub_smul_add_sub_sq_le (w := w ω) hγ (hmono (v ω)) (hlip (v ω))
      linarith
  have hmaj : μ[c • V + ((-(2 * γ)) • I + (2 * γ ^ 2) • W) | m] =ᵐ[μ]
      c • V + ((-(2 * γ)) • μ[I | m] + (2 * γ ^ 2) • μ[W | m]) := by
    refine (condExp_add (hVi.smul c) ((hIi.smul _).add (hWi.smul _)) m).trans ?_
    rw [condExp_of_stronglyMeasurable hm (hVm.const_smul c) (hVi.smul c)]
    exact EventuallyEq.add (EventuallyEq.refl _ _)
      ((condExp_add (hIi.smul _) (hWi.smul _) m).trans
        ((condExp_smul _ _ _).add (condExp_smul _ _ _)))
  filter_upwards [condExp_mono hy ((hVi.smul c).add ((hIi.smul _).add (hWi.smul _))) hpt, hmaj,
    hI0, hvar] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 h3
  rw [h2, h3] at h1
  have h4' : 2 * γ ^ 2 * (μ[W | m]) ω ≤ 2 * γ ^ 2 * (A + B * V ω) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  simp only [hVdef, hc] at h1 h4' ⊢
  nlinarith

end Conditional

section Convergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Almost supermartingales with non-summable decrease vanish.** Let `V ≥ 0` be adapted and
integrable with `μ[V (n + 1) | ℱ n] ≤ (1 + a n) V n + b n - γ n V n`, where `a, b ≥ 0` are
summable, `γ ≥ 0` and `∑ γ n = ∞`. Then `V n → 0` almost surely. This is the Robbins–Siegmund
theorem `MeasureTheory.robbinsSiegmund` with deterministic perturbations,
followed by `tendsto_zero_of_not_summable_of_summable_mul`.
-/
theorem ae_tendsto_zero_of_condExp_le [IsFiniteMeasure μ] {V : ℕ → Ω → ℝ} {a b γ : ℕ → ℝ}
    (hVm : StronglyAdapted ℱ V) (hV : 0 ≤ V) (hVi : ∀ n, Integrable (V n) μ)
    (ha : ∀ n, 0 ≤ a n) (has : Summable a) (hb : ∀ n, 0 ≤ b n) (hbs : Summable b)
    (hγ : ∀ n, 0 ≤ γ n) (hγs : ¬ Summable γ)
    (hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n) * V n ω + b n - γ n * V n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ V n ω) atTop (𝓝 0) := by
  have hRS := robbinsSiegmund (ℱ := ℱ) (V := V)
    (a := fun n _ ↦ a n) (b := fun n _ ↦ b n) (c := fun n ω ↦ γ n * V n ω) hVm
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun n ↦ (hVm n).const_mul (γ n)) hV (fun n _ ↦ ha n) (fun n _ ↦ hb n)
    (fun n ω ↦ mul_nonneg (hγ n) (hV n ω)) hVi hstep
  filter_upwards [hRS] with ω hω
  obtain ⟨⟨l, hl⟩, hsum⟩ := hω has hbs
  exact tendsto_zero_of_not_summable_of_summable_mul (fun n ↦ hV n ω) hγ hγs hl hsum

/-- **Almost-sure convergence from a conditional drift inequality.** Let `x` be adapted with
`‖x n - x⋆‖²` integrable and
`μ[‖x (n + 1) - x⋆‖² | ℱ n] ≤ (1 + a n) ‖x n - x⋆‖² + b n - γ n ‖x n - x⋆‖²`, where `a, b ≥ 0`
are summable, `γ ≥ 0` and `∑ γ n = ∞`. Then `x n → x⋆` almost surely. -/
theorem ae_tendsto_of_condExp_norm_sub_sq_le [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] {x : ℕ → Ω → E} {xStar : E} {a b γ : ℕ → ℝ}
    (hx : StronglyAdapted ℱ x) (hVi : ∀ n, Integrable (fun ω ↦ ‖x n ω - xStar‖ ^ 2) μ)
    (ha : ∀ n, 0 ≤ a n) (has : Summable a) (hb : ∀ n, 0 ≤ b n) (hbs : Summable b)
    (hγ : ∀ n, 0 ≤ γ n) (hγs : ¬ Summable γ)
    (hstep : ∀ n, μ[fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ (1 + a n) * ‖x n ω - xStar‖ ^ 2 + b n - γ n * ‖x n ω - xStar‖ ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) := by
  have h := ae_tendsto_zero_of_condExp_le (ℱ := ℱ) (V := fun n ω ↦ ‖x n ω - xStar‖ ^ 2)
    (fun n ↦ (((hx n).sub stronglyMeasurable_const).norm).pow 2) (fun n ω ↦ sq_nonneg _) hVi
    ha has hb hbs hγ hγs hstep
  filter_upwards [h] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hω
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end Convergence

end OptimizationDynamics
