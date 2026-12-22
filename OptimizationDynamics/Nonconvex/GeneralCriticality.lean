/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Foundations.Analysis.Calculus.BorweinPreiss
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeCalculus

/-!
# General Criticality Notions: Hierarchy, Constrained Fermat Rules, and Variational Stationarity

Deepens Section `6.01` (`[mordukhovich2006]`, `[clarke1990]`, `[borwein1987]`) by assembling
generalized criticality calculus beyond shared gradient and normal interfaces:

1. **Unified criticality hierarchy** (`criticality_hierarchy_frechet_limiting_clarke`):
   for every real function `f : E → ℝ` on an arbitrary real normed space `E`,
   `frechetSubdiff (fun y ↦ (f y : EReal)) x ⊆ limitingSubdiff (fun y ↦ (f y : EReal)) x`
   and `limitingSubdiff (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdiff f x` (zero Lipschitz or
   finite-dimensional assumptions!).
2. **Smooth-plus-nonsmooth fuzzy/limiting sum and constrained Fermat rules on arbitrary complete
   real Hilbert spaces `H`** (via `frechetSubdiff_fuzzy_sum_hilbert`):
   - `limiting_fuzzy_sum_hilbert`: for locally Lipschitz `f` and lower semicontinuous `φ`,
     every `ξ ∈ frechetSubdiff (f + φ) x` admits sequences `x_n, y_n → x` with
     `u_n ∈ frechetSubdiff f (x_n)`, `v_n ∈ frechetSubdiff φ (y_n)`, `f (x_n) → f x`,
     `(φ (y_n)).toReal → (φ x).toReal`, and `‖ξ - (u_n + v_n)‖ → 0`.
   - `limiting_constrained_fermat_hilbert`: for a locally Lipschitz objective `f : H → ℝ` and
     closed (possibly nonconvex) constraint set `S ⊆ H`, every local minimizer `x₀ ∈ S` admits
     exact fuzzy-normal Fermat sequences `x_n, y_n → x₀` with `u_n ∈ frechetSubdiff f (x_n)`,
     `v_n ∈ frechetNormalCone S (y_n)`, `f (x_n) → f x₀`, and `‖u_n + v_n‖ → 0`.
   - `limiting_constrained_fermat_of_smooth`: on arbitrary real normed spaces `E` (no
     completeness), if `f` is differentiable on a neighborhood of `x₀` with continuous derivative
     at `x₀` and locally minimal on `S`, then `-f' ∈ limitingNormalCone S x₀`.
3. **Ekeland & Borwein–Preiss variational `ε`-stationarity**:
   - `ekeland_frechet_eps_stationary_hilbert`: on any complete real Hilbert space `H`, every
     lower-semicontinuous proper `φ : H → EReal` bounded below admits a genuine
     `(11 * ε / δ)`-Fréchet-critical point `v` within distance `δ` of any `ε`-minimizer `x₀`.
   - `ekeland_clarke_eps_stationary`: on any real Banach space `E`, every locally Lipschitz
     `f : E → ℝ` bounded below admits an `(ε / δ)`-Clarke-critical point `v` within distance `δ`
     of any `ε`-minimizer `x₀` (via Ekeland's variational principle and the Clarke sum rule).
-/

@[expose] public section

open Filter Set Topology
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics.Nonconvex

section CriticalityHierarchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Unified Fréchet–limiting–Clarke criticality hierarchy** `[mordukhovich2006]`:
for any real function `f : E → ℝ` on an arbitrary real normed space `E` (no Lipschitz,
completeness, or finite-dimensionality hypothesis),
`frechetSubdiff f x ⊆ limitingSubdiff f x ⊆ clarkeSubdiff f x`.
This statement differs from `[mordukhovich2006]` by using the norm-limiting subdifferential
and the shared extended-real Clarke generalized gradient on arbitrary real normed spaces. -/
@[main_result, cite mordukhovich2006 "Section 1.3, regular-limiting-Clarke inclusions"
  (relation := adapted)]
theorem criticality_hierarchy_frechet_limiting_clarke (f : E → ℝ) (x : E) :
    frechetSubdiff (fun y ↦ (f y : EReal)) x ⊆ limitingSubdiff (fun y ↦ (f y : EReal)) x ∧
      limitingSubdiff (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdiff f x :=
  ⟨fun _ hξ ↦ frechetSubdiff_subset_limitingSubdiff _ _ hξ,
    limitingSubdiff_coe_subset_clarkeSubdiff f x⟩

/-- **Smooth constrained limiting Fermat rule** `[mordukhovich2006]`:
on an arbitrary real normed space `E` (no completeness, closedness, or convexity of `S`),
if `f : E → ℝ` is Fréchet-differentiable at `x₀ ∈ S` and locally minimal on `S` at `x₀`,
then `-f' ∈ frechetNormalCone S x₀ ⊆ limitingNormalCone S x₀`.
This statement differs from `[mordukhovich2006]` by stating the norm-limiting inclusion directly
from `HasFDerivAt` on arbitrary real normed spaces. -/
@[main_result, cite mordukhovich2006 "Proposition 1.114, smooth constrained Fermat rule"
  (relation := adapted)]
theorem limiting_constrained_fermat_of_smooth {f : E → ℝ} {f' : StrongDual ℝ E}
    {S : Set E} {x₀ : E} (hx₀ : x₀ ∈ S) (hf : HasFDerivAt f f' x₀)
    (hmin : IsLocalMinOn f S x₀) :
    -f' ∈ frechetNormalCone S x₀ ∧ -f' ∈ limitingNormalCone S x₀ := by
  have hfr : -f' ∈ frechetNormalCone S x₀ := by
    refine ⟨hx₀, fun ε hε ↦ ?_⟩
    have hdiff := hf.hasFDerivWithinAt (s := S)
    rw [hasFDerivWithinAt_iff_isLittleO] at hdiff
    have ho := Asymptotics.isLittleO_iff.mp hdiff hε
    rw [IsLocalMinOn, IsMinFilter] at hmin
    filter_upwards [ho, hmin] with y hy_o hy_min
    have h1 : |f y - f x₀ - f' (y - x₀)| ≤ ε * ‖y - x₀‖ := by
      simpa [Real.norm_eq_abs] using hy_o
    have h2 := (abs_le.mp h1).2
    have h3 : 0 ≤ f y - f x₀ := sub_nonneg.mpr hy_min
    rw [_root_.neg_apply]
    linarith
  exact ⟨hfr, frechetNormalCone_subset_limitingNormalCone S x₀ hfr⟩

end CriticalityHierarchy

section HilbertFuzzyAndLimiting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Sequential fuzzy-to-limiting sum rule on arbitrary real Hilbert spaces**
`[mordukhovich2006]`: if `f : H → ℝ` is locally Lipschitz at `x₀`, `φ : H → EReal` is lower
semicontinuous and never takes `⊥`, and `ξ ∈ frechetSubdiff (f + φ) x₀`, then there exist
sequences `x₁, x₂ : ℕ → H` converging to `x₀` and regular subgradients `ξ₁ n ∈ ∂̂ f (x₁ n)`,
`ξ₂ n ∈ ∂̂ φ (x₂ n)` with `f (x₁ n) → f x₀`, `(φ (x₂ n)).toReal → (φ x₀).toReal`, and
`‖ξ - (ξ₁ n + ξ₂ n)‖ → 0`.
This statement differs from `[mordukhovich2006]` by providing explicit countable sequential
witnesses extracted from `frechetSubdiff_fuzzy_sum_hilbert` on arbitrary complete real Hilbert
spaces without finite dimensionality. -/
@[main_result, cite mordukhovich2006 "Theorem 2.33, sequential fuzzy sum rule"
  (relation := adapted)]
theorem limiting_fuzzy_sum_hilbert {f : H → ℝ} {φ : H → EReal} {x₀ : H}
    {ξ : StrongDual ℝ H}
    (hf : IsLocallyLipschitzAt f x₀)
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_bot : ∀ y, φ y ≠ ⊥)
    (hξ : ξ ∈ frechetSubdiff (fun y ↦ (f y : EReal) + φ y) x₀) :
    ∃ x₁ x₂ : ℕ → H, ∃ ξ₁ ξ₂ : ℕ → StrongDual ℝ H,
      Tendsto x₁ atTop (𝓝 x₀) ∧ Tendsto x₂ atTop (𝓝 x₀) ∧
      (∀ n, ξ₁ n ∈ frechetSubdiff (fun y ↦ (f y : EReal)) (x₁ n)) ∧
      (∀ n, ξ₂ n ∈ frechetSubdiff φ (x₂ n)) ∧
      Tendsto (fun n ↦ f (x₁ n)) atTop (𝓝 (f x₀)) ∧
      Tendsto (fun n ↦ (φ (x₂ n)).toReal) atTop (𝓝 (φ x₀).toReal) ∧
      Tendsto (fun n ↦ ‖ξ - (ξ₁ n + ξ₂ n)‖) atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ x₁ x₂ : H, ∃ ξ₁ ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x₁,
      ∃ ξ₂ ∈ frechetSubdiff φ x₂,
      ‖x₁ - x₀‖ < 1 / ((n : ℝ) + 1) ∧ ‖x₂ - x₀‖ < 1 / ((n : ℝ) + 1) ∧
      |f x₁ - f x₀| < 1 / ((n : ℝ) + 1) ∧
      |(φ x₂).toReal - (φ x₀).toReal| < 1 / ((n : ℝ) + 1) ∧
      ‖ξ - (ξ₁ + ξ₂)‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ frechetSubdiff_fuzzy_sum_hilbert hf hφ_lsc hφ_bot hξ (1 / ((n : ℝ) + 1)) (by positivity)
  choose x₁ x₂ ξ₁ hξ₁ ξ₂ hξ₂ hx₁ hx₂ hf_b hφ_b hξ_b using hex
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨x₁, x₂, ξ₁, ξ₂, ?_, ?_, hξ₁, hξ₂, ?_, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hx₁ n).le) h0
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hx₂ n).le) h0
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_order.mp h0).2 ε hε |> Filter.eventually_atTop.mp
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hf_b n).trans (hN n hn)⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_order.mp h0).2 ε hε |> Filter.eventually_atTop.mp
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hφ_b n).trans (hN n hn)⟩
  · exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hξ_b n).le) h0

/-- **Constrained nonsmooth fuzzy-normal Fermat rule on arbitrary real Hilbert spaces**
`[mordukhovich2006]`: if `f : H → ℝ` is locally Lipschitz at `x₀ ∈ S`, `S ⊆ H` is closed
(possibly nonconvex), and `x₀` is a local minimizer of `f` on `S`, then there exist sequences
`x₁, x₂ → x₀`, `ξ₁ n ∈ frechetSubdiff f (x₁ n)`, and `ξ₂ n ∈ frechetNormalCone S (x₂ n)`
with `f (x₁ n) → f x₀` and `‖ξ₁ n + ξ₂ n‖ → 0`.
This statement differs from `[mordukhovich2006]` by deriving exact Hilbert-space fuzzy-normal
optimality directly via `limiting_fuzzy_sum_hilbert` on `Sᶜ.indicator ⊤`. -/
@[main_result, cite mordukhovich2006 "Theorem 5.19, constrained fuzzy Fermat rule"
  (relation := adapted)]
theorem limiting_constrained_fermat_hilbert {f : H → ℝ} {S : Set H} {x₀ : H}
    (hx₀ : x₀ ∈ S) (hS_cl : IsClosed S) (hf : IsLocallyLipschitzAt f x₀)
    (hmin : IsLocalMinOn f S x₀) :
    ∃ x₁ x₂ : ℕ → H, ∃ ξ₁ ξ₂ : ℕ → StrongDual ℝ H,
      Tendsto x₁ atTop (𝓝 x₀) ∧ Tendsto x₂ atTop (𝓝 x₀) ∧
      (∀ n, ξ₁ n ∈ frechetSubdiff (fun y ↦ (f y : EReal)) (x₁ n)) ∧
      (∀ n, ξ₂ n ∈ frechetNormalCone S (x₂ n)) ∧
      Tendsto (fun n ↦ f (x₁ n)) atTop (𝓝 (f x₀)) ∧
      Tendsto (fun n ↦ ‖ξ₁ n + ξ₂ n‖) atTop (𝓝 0) := by
  let ind : H → EReal := Sᶜ.indicator fun _ ↦ (⊤ : EReal)
  have hind_bot : ∀ y : H, ind y ≠ ⊥ := by
    intro y; by_cases hy : y ∈ S
    · simp [ind, hy]
    · simp [ind, hy]
  have hind_lsc : LowerSemicontinuous ind := by
    intro y a ha
    by_cases hy : y ∈ S
    · have hlt : a < 0 := by simpa [ind, hy] using ha
      filter_upwards with z
      by_cases hz : z ∈ S
      · simpa [ind, hz] using hlt
      · simp only [ind, mem_compl_iff, hz, not_false_eq_true, indicator_of_mem, gt_iff_lt]
        exact lt_top_of_lt hlt
    · filter_upwards [hS_cl.isOpen_compl.mem_nhds hy] with z hz
      have hzn : z ∉ S := hz
      simpa [ind, hzn, hy] using ha
  have h0_mem : (0 : StrongDual ℝ H) ∈ frechetSubdiff (fun y ↦ (f y : EReal) + ind y) x₀ := by
    have hval : (fun y ↦ (f y : EReal) + ind y) x₀ = (f x₀ : EReal) := by
      dsimp only; simp [ind, hx₀]
    refine ⟨by rw [hval]; exact EReal.coe_ne_bot _, by rw [hval]; exact EReal.coe_ne_top _,
      fun ε hε ↦ ?_⟩
    rw [hval, EReal.toReal_coe]
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    filter_upwards [hmin] with y hy
    by_cases hyS : y ∈ S
    · have hsum_y : (f y : EReal) + ind y = (f y : EReal) := by
        simp [ind, hyS]
      rw [hsum_y, _root_.zero_apply, add_zero, EReal.coe_le_coe_iff]
      have h1 : f x₀ ≤ f y := hy hyS
      linarith [mul_nonneg hε.le (norm_nonneg (y - x₀))]
    · simp only [ind, mem_compl_iff, hyS, not_false_eq_true, indicator_of_mem,
        EReal.coe_add_top, le_top]
  obtain ⟨x₁, x₂, ξ₁, ξ₂, hx₁, hx₂, hξ₁, hξ₂, hf_t, _, hsum_t⟩ :=
    limiting_fuzzy_sum_hilbert hf hind_lsc hind_bot h0_mem
  have hnorm_mem : ∀ n, ξ₂ n ∈ frechetNormalCone S (x₂ n) := fun n ↦
    mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone.mp (hξ₂ n)
  refine ⟨x₁, x₂, ξ₁, ξ₂, hx₁, hx₂, hξ₁, hnorm_mem, hf_t, ?_⟩
  simpa only [zero_sub, norm_neg] using hsum_t

/-- **Borwein–Preiss / Ekeland Fréchet `ε`-stationarity on arbitrary real Hilbert spaces**
`[borwein1987]`: for any lower-semicontinuous proper `φ : H → EReal` bounded below on a complete
real Hilbert space `H` and any `ε > 0`, `δ > 0` with `φ x₀ ≤ inf φ + ε`, there exist a point
`v ∈ H` and a regular subgradient `ξ ∈ frechetSubdiff φ v` such that `‖v - x₀‖ ≤ δ`,
`φ v ≤ φ x₀`, and `‖ξ‖ ≤ 11 * ε / δ`.
This statement differs from `[borwein1987]` by extracting the explicit regular subgradient
`ξ ∈ frechetSubdiff φ v` from `borwein_preiss_smooth_variational`. -/
@[main_result, cite borwein1987 "Theorem 2.6, Fréchet epsilon-stationarity"
  (relation := adapted)]
theorem ekeland_frechet_eps_stationary_hilbert {φ : H → EReal} {x₀ : H} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hlsc : LowerSemicontinuous φ)
    (hbot : ∀ y, φ y ≠ ⊥)
    (hfin : φ x₀ ≠ ⊤)
    (hinf : ∃ m : ℝ, ∀ y, (m : EReal) ≤ φ y)
    (happrox : ∀ y, ((φ x₀).toReal - ε : EReal) ≤ φ y) :
    ∃ v : H, ∃ ξ ∈ frechetSubdiff φ v,
      ‖v - x₀‖ ≤ δ ∧ φ v ≤ φ x₀ ∧ ‖ξ‖ ≤ 11 * ε / δ := by
  obtain ⟨v, Δ, Δ', hdist, hv_bot, hv_top, hv_le, hΔ_deriv, hΔ'_norm, _, hmin⟩ :=
    borwein_preiss_smooth_variational hε hδ hlsc hbot hfin hinf happrox
  have hξ_mem : -Δ' ∈ frechetSubdiff φ v := by
    refine ⟨hv_bot, hv_top, fun η hη ↦ ?_⟩
    rw [hasFDerivAt_iff_isLittleO] at hΔ_deriv
    have ho := Asymptotics.isLittleO_iff.mp hΔ_deriv hη
    filter_upwards [ho] with y hy
    have hΔ_bd : Δ y - Δ v - Δ' (y - v) ≤ η * ‖y - v‖ :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using hy)).2
    have hmin_y := hmin y
    have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv_top hv_bot).symm
    rcases hφy : φ y with _ | r
    · exact absurd hφy (hbot y)
    · rcases r with _ | r
      · change _ ≤ (⊤ : EReal)
        exact le_top
      · have hcast : φ y = (r : EReal) := hφy
        rw [hv_eq, hcast] at hmin_y
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_y
        change (((φ v).toReal + (-Δ') (y - v) - η * ‖y - v‖ : ℝ) : EReal) ≤ (r : EReal)
        rw [EReal.coe_le_coe_iff]
        simp only [_root_.neg_apply]
        linarith
  exact ⟨v, -Δ', hξ_mem, hdist, hv_le, by rwa [norm_neg]⟩

end HilbertFuzzyAndLimiting

section BanachEkelandClarke

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
/-- **Ekeland variational principle on real Banach spaces** `[borwein1987]`:
for any lower-semicontinuous real function `f : E → ℝ` on a real Banach space `E` and any
`ε > 0`, `δ > 0`, `x₀ ∈ E` with `∀ y, f x₀ - ε ≤ f y`, there exists `v ∈ E` with
`‖v - x₀‖ ≤ δ`, `f v ≤ f x₀`, and `∀ y ≠ v, f v - (ε / δ) * ‖y - v‖ < f y`.
This statement differs from `[borwein1987]` by stating the real-valued Banach-space form
used directly for Clarke `ε`-stationarity. -/
@[main_result, cite borwein1987 "Section 2, Ekeland variational principle"
  (relation := adapted)]
theorem ekeland_variational_principle {f : E → ℝ} {x₀ : E} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hlsc : LowerSemicontinuous f)
    (happrox : ∀ y : E, f x₀ - ε ≤ f y) :
    ∃ v : E, ‖v - x₀‖ ≤ δ ∧ f v ≤ f x₀ ∧
      ∀ y : E, y ≠ v → f v - (ε / δ) * ‖y - v‖ < f y := by
  set α : ℝ := ε / δ
  have hα : 0 < α := div_pos hε hδ
  let S (x : E) : Set E := {y | f y + α * ‖y - x‖ ≤ f x}
  have hS_self : ∀ x, x ∈ S x := fun x ↦ by simp [S]
  have hS_closed : ∀ x, IsClosed (S x) := fun x ↦ by
    have hcont : Continuous (fun y : E ↦ α * ‖y - x‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    exact (hlsc.add hcont.lowerSemicontinuous).isClosed_preimage (f x)
  have hS_trans : ∀ x y, y ∈ S x → S y ⊆ S x := fun x y hy z hz ↦ by
    change f z + α * ‖z - x‖ ≤ f x
    have h1 : f y + α * ‖y - x‖ ≤ f x := hy
    have h2 : f z + α * ‖z - y‖ ≤ f y := hz
    have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - y) (y - x)
    nlinarith
  let infVal (x : E) : ℝ := sInf (f '' S x)
  have hbdd : ∀ x, BddBelow (f '' S x) := fun x ↦
    ⟨f x₀ - ε, by rintro _ ⟨y, _, rfl⟩; exact happrox y⟩
  have hne : ∀ x, (f '' S x).Nonempty := fun x ↦ ⟨f x, x, hS_self x, rfl⟩
  let step (x : E) : E :=
    by
      classical
      exact if h : ∃ y ∈ S x, f y < (f x + infVal x) / 2 then Classical.choose h else x
  have hstep_mem : ∀ x, step x ∈ S x := by
    intro x; dsimp only [step]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hS_self x
  have hstep_gap : ∀ x, f (step x) - infVal (step x) ≤ (f x - infVal x) / 2 := by
    intro x
    have hinf_mono : infVal x ≤ infVal (step x) :=
      csInf_le_csInf (hbdd x) (hne (step x)) (image_mono (hS_trans x (step x) (hstep_mem x)))
    dsimp only [step] at hinf_mono ⊢
    split_ifs with h
    · have hlt := (Classical.choose_spec h).2
      have hle_y : infVal x ≤ infVal (Classical.choose h) := by
        simpa only [step, h, dite_true] using hinf_mono
      linarith
    · push Not at h
      have hle : infVal x ≤ f x := csInf_le (hbdd x) ⟨x, hS_self x, rfl⟩
      have heq : f x = infVal x := by
        by_contra hne_eq
        have hlt_x : infVal x < f x := lt_of_le_of_ne hle (Ne.symm hne_eq)
        have hmid : infVal x < (f x + infVal x) / 2 := by linarith
        obtain ⟨_, ⟨y, hyS, rfl⟩, hylt⟩ := exists_lt_of_csInf_lt (hne x) hmid
        linarith [h y hyS]
      linarith
  let seq : ℕ → E := Nat.rec x₀ fun _ x ↦ step x
  have hseq_sub : ∀ {n m : ℕ}, n ≤ m → seq m ∈ S (seq n) := by
    intro n m hnm
    induction hnm with
    | refl => exact hS_self _
    | step _ ih => exact hS_trans _ _ ih (hstep_mem _)
  have hgap_pow : ∀ n : ℕ, f (seq n) - infVal (seq n) ≤ ε / 2 ^ n := by
    intro n; induction n with
    | zero =>
      change f x₀ - infVal x₀ ≤ ε / 2 ^ 0
      simp only [pow_zero, div_one]
      have h0 : f x₀ - ε ≤ infVal x₀ := le_csInf (hne x₀) (by rintro _ ⟨y, _, rfl⟩; exact happrox y)
      linarith
    | succ k ih =>
      have h1 := hstep_gap (seq k)
      change f (step (seq k)) - infVal (step (seq k)) ≤ ε / 2 ^ (k + 1)
      calc f (step (seq k)) - infVal (step (seq k))
          ≤ (f (seq k) - infVal (seq k)) / 2 := h1
        _ ≤ (ε / 2 ^ k) / 2 := by linarith
        _ = ε / 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hdist_nm : ∀ {n m : ℕ}, n ≤ m → α * ‖seq m - seq n‖ ≤ ε / 2 ^ n := by
    intro n m hnm
    have hmem : f (seq m) + α * ‖seq m - seq n‖ ≤ f (seq n) := hseq_sub hnm
    have hinf_le : infVal (seq n) ≤ f (seq m) := csInf_le (hbdd (seq n)) ⟨seq m, hseq_sub hnm, rfl⟩
    linarith [hgap_pow n]
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have ht : Tendsto (fun n : ℕ ↦ (ε / α) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (ε / α)
    obtain ⟨N, hN⟩ := (tendsto_order.mp ht).2 η hη |> Filter.eventually_atTop.mp
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle_case : ∀ {a b : ℕ}, N ≤ a → a ≤ b → dist (seq b) (seq a) < η := by
      intro a b ha hab
      rw [dist_eq_norm]
      have h1 : ‖seq b - seq a‖ ≤ (ε / α) * (1 / 2 : ℝ) ^ a := by
        have h2 := hdist_nm hab
        have heq : (ε / α) * (1 / 2 : ℝ) ^ a = ε / 2 ^ a / α := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, mul_comm α, ← div_div]
        rw [heq]
        exact (le_div_iff₀' hα).mpr h2
      exact h1.trans_lt (hN a ha)
    rcases le_total n m with h | h
    · exact hle_case hn h
    · rw [dist_comm]; exact hle_case hm h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_mem : ∀ n : ℕ, v ∈ S (seq n) := fun n ↦
    (hS_closed (seq n)).mem_of_tendsto hv (eventually_atTop.mpr ⟨n, fun m hm ↦ hseq_sub hm⟩)
  have hv_0 : v ∈ S x₀ := hv_mem 0
  have hfv : f v ≤ f x₀ := by
    have h1 : f v + α * ‖v - x₀‖ ≤ f x₀ := hv_0
    linarith [mul_nonneg hα.le (norm_nonneg (v - x₀))]
  have hdist : ‖v - x₀‖ ≤ δ := by
    have h1 : f v + α * ‖v - x₀‖ ≤ f x₀ := hv_0
    have h2 : α * ‖v - x₀‖ ≤ ε := by linarith [happrox v]
    have h3 : (ε / δ) * ‖v - x₀‖ ≤ ε := h2
    have h4 : ‖v - x₀‖ ≤ ε / (ε / δ) := (le_div_iff₀' hα).mpr h3
    refine h4.trans_eq ?_
    field_simp [hε.ne', hδ.ne']
  refine ⟨v, hdist, hfv, fun y hyv ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hy_v : y ∈ S v := by change f y + α * ‖y - v‖ ≤ f v; linarith
  have hnorm_le : ∀ n : ℕ, α * ‖y - v‖ ≤ ε / 2 ^ n := fun n ↦ by
    have hy_n : y ∈ S (seq n) := hS_trans (seq n) v (hv_mem n) hy_v
    have hinf_y : infVal (seq n) ≤ f y := csInf_le (hbdd (seq n)) ⟨y, hy_n, rfl⟩
    have hv_n : f v + α * ‖v - seq n‖ ≤ f (seq n) := hv_mem n
    linarith [hgap_pow n, mul_nonneg hα.le (norm_nonneg (v - seq n)),
      show f y + α * ‖y - v‖ ≤ f v from hy_v]
  have ht0 : Tendsto (fun n : ℕ ↦ ε * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ε
  have hzero : α * ‖y - v‖ ≤ 0 := ge_of_tendsto' (by simpa only [zero_div] using ht0) fun n ↦ by
    simpa only [one_div, inv_pow, ← div_eq_mul_inv] using hnorm_le n
  have hpos : 0 < α * ‖y - v‖ := mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr hyv))
  linarith

/-- **Ekeland Clarke `ε`-stationarity on arbitrary real Banach spaces** `[clarke1990]`:
if `f : E → ℝ` is locally Lipschitz at every point on a real Banach space `E` and
`∀ y, f x₀ - ε ≤ f y` (`ε > 0`, `δ > 0`), then there exist `v ∈ E` and `ξ ∈ clarkeSubdiff f v`
with `‖v - x₀‖ ≤ δ`, `f v ≤ f x₀`, and `‖ξ‖ ≤ ε / δ`.
This statement differs from `[clarke1990]` by deriving the Clarke `ε`-stationary point directly
from Ekeland's variational principle and the seminormed Clarke sum rule without finite
dimensionality. -/
@[main_result, cite clarke1990 "Section 2.2, Clarke epsilon-stationarity via Ekeland"
  (relation := adapted)]
theorem ekeland_clarke_eps_stationary {f : E → ℝ} {x₀ : E} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hlip : ∀ x : E, IsLocallyLipschitzAt f x)
    (happrox : ∀ y : E, f x₀ - ε ≤ f y) :
    ∃ v : E, ∃ ξ ∈ clarkeSubdiff f v,
      ‖v - x₀‖ ≤ δ ∧ f v ≤ f x₀ ∧ ‖ξ‖ ≤ ε / δ := by
  have hlsc : LowerSemicontinuous f :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hlip x).continuousAt).lowerSemicontinuous
  obtain ⟨v, hdist, hfv, hmin⟩ := ekeland_variational_principle hε hδ hlsc happrox
  set α : ℝ := ε / δ
  have hα : 0 < α := div_pos hε hδ
  let pen : E → ℝ := fun y ↦ α * ‖y - v‖
  have hpen_lip : IsLocallyLipschitzAt pen v := by
    refine ⟨α, hα.le, univ, univ_mem, fun y _ z _ ↦ ?_⟩
    dsimp only [pen]
    rw [← mul_sub, abs_mul, abs_of_pos hα]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - v) (z - v)
  have hmin_g : ∀ y : E, f v + pen v ≤ f y + pen y := fun y ↦ by
    dsimp only [pen]; rw [sub_self, norm_zero, mul_zero, add_zero]
    by_cases hy : y = v
    · subst hy; simp
    · linarith [hmin y hy]
  have h0_sum : (0 : StrongDual ℝ E) ∈ clarkeSubdiff (fun y ↦ f y + pen y) v := by
    intro d
    rw [zero_apply, clarkeDirDeriv_def]
    by_contra hlt
    push Not at hlt
    have hlt_0 : Filter.limsup (fun p : E × ℝ ↦
        (((f (p.1 + p.2 • d) + pen (p.1 + p.2 • d) - (f p.1 + pen p.1)) / p.2 : ℝ) : EReal))
        (𝓝 v ×ˢ 𝓝[>] (0 : ℝ)) < ((0 : ℝ) : EReal) := by
      simpa using hlt
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp (eventually_lt_of_limsup_lt hlt_0)
    have hQ' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (((f (v + t • d) + pen (v + t • d) - (f v + pen v)) / t : ℝ) : EReal) <
          ((0 : ℝ) : EReal) :=
      hQ.mono fun t ht ↦ hPQ (mem_of_mem_nhds hP) ht
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_pos, ht_lt⟩ := (hpos_ev.and hQ').exists
    rw [EReal.coe_lt_coe_iff] at ht_lt
    have hnn : 0 ≤ (f (v + t • d) + pen (v + t • d) - (f v + pen v)) / t :=
      div_nonneg (sub_nonneg.mpr (hmin_g (v + t • d))) ht_pos.le
    linarith
  have hsum := clarkeSubdiff_add_subset (hlip v) hpen_lip h0_sum
  obtain ⟨ξ, hξ, η, hη, heq⟩ := hsum
  have hη_bound : ∀ d : E, η d ≤ α * ‖d‖ := by
    intro d
    have h1 := hη d
    have h2 : clarkeDirDeriv pen v d ≤ ((α * ‖d‖ : ℝ) : EReal) := by
      rw [clarkeDirDeriv_def]
      refine (Filter.limsup_le_limsup (f := 𝓝 v ×ˢ 𝓝[>] (0 : ℝ)) ?_).trans_eq
        (Filter.limsup_const (f := 𝓝 v ×ˢ 𝓝[>] (0 : ℝ)) ((α * ‖d‖ : ℝ) : EReal))
      filter_upwards [Filter.prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))
        (a := (0 : ℝ)))] with p ⟨_, hp_pos⟩
      rw [EReal.coe_le_coe_iff]
      refine (div_le_iff₀ hp_pos).mpr ?_
      dsimp only [pen]
      have htri : ‖p.1 + p.2 • d - v‖ - ‖p.1 - v‖ ≤ p.2 * ‖d‖ := by
        have h := norm_add_le (p.1 - v) (p.2 • d)
        rw [show p.1 - v + p.2 • d = p.1 + p.2 • d - v by abel,
          norm_smul, Real.norm_of_nonneg hp_pos.le] at h
        linarith
      nlinarith
    exact EReal.coe_le_coe_iff.mp (h1.trans h2)
  have hξ_eq : ξ = -η := eq_neg_of_add_eq_zero_left heq
  have hξ_norm : ‖ξ‖ ≤ α := by
    rw [hξ_eq, norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ hα.le fun d ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hη_bound d⟩
    have := hη_bound (-d)
    rw [map_neg, norm_neg] at this
    linarith
  exact ⟨v, ξ, hξ, hdist, hfv, hξ_norm⟩

end BanachEkelandClarke

end OptimizationDynamics.Nonconvex
