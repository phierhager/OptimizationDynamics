/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Nonconvex.ERealMoreau
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Davis–Drusvyatskiy stochastic and deterministic proximal subgradient complexity (`6.11`)

Formalizes the **Davis–Drusvyatskiy (2019)** convergence theory for stochastic and deterministic
proximal/projected subgradient methods on arbitrary complete real Hilbert spaces `H` for
composite weakly convex problems
`min_{x ∈ H}  Φ(x) := f(x) + r(x)`,
where `f : H → EReal` is proper lsc `ρ`-weakly convex (finite on `erealEffDom r`) and
`r : H → EReal` is proper lsc convex (including projected subgradient as the special case
`r = erealIndicator C` for a closed convex set `C ⊆ H`):

* **Composite weak convexity**: `isWeaklyConvexEReal_composite` (`f + r` is `ρ`-weakly convex).
* **Deterministic proximal subgradient method** (extending `WeaklyConvexAndMoreau.lean` to
  extended-real composite `Φ = f + r` with arbitrary positive step sizes `α : ℕ → ℝ`):
  - `proxSubgrad_erealMoreau_one_step`: exact one-step Moreau envelope decrease
  - `proxSubgrad_erealMoreau_weighted_rate`: weighted average squared Moreau gradient bound
  - `proxSubgrad_erealMoreau_const_step_rate`: `O(T^{-1/2})` squared / `O(T^{-1/4})` norm rate
  - `proxSubgrad_erealMoreau_eps_complexity`: explicit **`O(ε^{-4})`** iteration complexity
  - `proxSubgrad_near_stationary_of_eps`: explicit `ε`-near-stationarity guarantee
* **Stochastic proximal & projected subgradient method** (with unbiased conditional weak
  subgradient oracle `𝔼[g k | ℱ k] = v k ∈ ∂_ρ f (x k)` and bounded second moment
  `𝔼[‖g k‖²] ≤ L²`):
  - `stochProxSubgrad_erealMoreau_one_step_expected`: expected one-step Moreau envelope decrease
    (with variance absorbed in `(λ⁻¹ / 2) * α_k² * 𝔼[‖g_k‖²]`)
  - `stochProxSubgrad_erealMoreau_weighted_rate`: weighted average expected squared Moreau
    gradient norm bound
  - `stochProxSubgrad_erealMoreau_optimal_rate`: **`O(T^{-1/2})`** squared and **`O(T^{-1/4})`**
    expected Moreau gradient norm rate (`𝔼[‖∇M_{λ Φ}(x_{k*})‖] ≤ C^{1/2} · T^{-1/4}`) via Jensen
  - `stochProxSubgrad_erealMoreau_eps_complexity`: explicit **`O(ε^{-4})`** sample complexity for
    both stochastic proximal and stochastic projected subgradient descent!
  - `stochProxSubgrad_erealMoreau_diminishing_rate`: diminishing step size `α_k = c / √(k + 1)`
    rate `O((∑_{k<T} α_k²) / (∑_{k<T} α_k))` with explicit harmonic upper bound
    `∑_{k < T} 1 / (k + 1) ≤ 1 + Real.log T` and `∑_{k < T} 1 / √(k + 1) ≥ √T`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section CompositeBasics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- If `f` is `ρ`-weakly convex and `r` is convex (both `EReal`-valued and never `⊥`), then
`f + r` is `ρ`-weakly convex. -/
theorem isWeaklyConvexEReal_composite {ρ : ℝ} {f r : H → EReal}
    (hf : IsWeaklyConvexEReal ρ f) (hr : IsConvexEReal r)
    (hfb : ∀ x, f x ≠ ⊥) (hrb : ∀ x, r x ≠ ⊥) :
    IsWeaklyConvexEReal ρ (fun x ↦ f x + r x) := by
  have hr0 : IsWeaklyConvexEReal 0 r := by
    change IsConvexEReal (fun x ↦ r x + ((0 / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
    simpa only [zero_div, zero_mul, EReal.coe_zero, add_zero] using hr
  simpa only [add_zero] using hf.add hr0 hfb hrb

/-- Proximal-step optimality (firm-nonexpansiveness inequality) for any proper lsc convex
`r : H → EReal` and `α > 0`: if `x1 = erealProx α r (x - α • g)`, then for every `z ∈ dom r`,
`α * ((r x1).toReal - (r z).toReal) + ⟪x1 - (x - α • g), x1 - z⟫_ℝ ≤ 0`, hence
`‖x1 - z‖² ≤ ‖x - z‖² + 2 * α * (⟪g, z - x⟫_ℝ + (r z).toReal - (r x1).toReal) + α² * ‖g‖²`. -/
theorem erealProx_step_three_point {r : H → EReal} {α : ℝ} {x g z : H}
    (hpr : IsProperEReal r) (hrlsc : LowerSemicontinuous r) (hr : IsConvexEReal r)
    (hα : 0 < α) (hz : r z ≠ ⊤) :
    let x1 := erealProx α r (x - α • g)
    r x1 ≠ ⊤ ∧ r x1 ≠ ⊥ ∧
      ‖x1 - z‖ ^ 2 ≤
        ‖x - z‖ ^ 2 + 2 * α * (⟪g, z - x⟫_ℝ + (r z).toReal - (r x1).toReal) +
          α ^ 2 * ‖g‖ ^ 2 := by
  set x1 := erealProx α r (x - α • g)
  have hr0 : IsWeaklyConvexEReal 0 r := by
    change IsConvexEReal (fun y ↦ r y + ((0 / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
    simpa only [zero_div, zero_mul, EReal.coe_zero, add_zero] using hr
  have hmem := erealProx_mem hpr hrlsc hr0 hα (by simp) (x - α • g)
  have hsub := erealProx_mem_weakSubdiff hpr hrlsc hr0 hα (by simp) (x - α • g)
  have hineq := hsub.2.2 z
  rw [← EReal.coe_toReal hmem.1 hmem.2.1, ← EReal.coe_toReal hz (hpr.1 z),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  simp only [zero_div, zero_mul, sub_zero] at hineq
  have hmul : ⟪(x - α • g) - x1, z - x1⟫_ℝ ≤ α * ((r z).toReal - (r x1).toReal) := by
    have h1 := mul_le_mul_of_nonneg_left hineq hα.le
    rw [real_inner_smul_left] at h1
    have h2 : α * (α⁻¹ * ⟪(x - α • g) - x1, z - x1⟫_ℝ) =
        ⟪(x - α • g) - x1, z - x1⟫_ℝ := by field_simp [hα.ne']
    linarith
  have hpyth : ‖(x - α • g) - z‖ ^ 2 =
      ‖x1 - z‖ ^ 2 + 2 * ⟪(x - α • g) - x1, x1 - z⟫_ℝ + ‖(x - α • g) - x1‖ ^ 2 := by
    have heq : (x - α • g) - z = ((x - α • g) - x1) + (x1 - z) := by abel
    rw [heq, norm_add_sq_real]
    ring
  have hneg_in : ⟪(x - α • g) - x1, x1 - z⟫_ℝ = -⟪(x - α • g) - x1, z - x1⟫_ℝ := by
    rw [← neg_sub z x1, inner_neg_right]
  have hsq_bound : ‖x1 - z‖ ^ 2 ≤
      ‖(x - α • g) - z‖ ^ 2 + 2 * α * ((r z).toReal - (r x1).toReal) := by
    have hnn : 0 ≤ ‖(x - α • g) - x1‖ ^ 2 := sq_nonneg _
    linarith
  have hexp : ‖(x - α • g) - z‖ ^ 2 =
      ‖x - z‖ ^ 2 + 2 * α * ⟪g, z - x⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
    have heq : (x - α • g) - z = (x - z) - α • g := by abel
    rw [heq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
    rw [← neg_sub z x, inner_neg_left, real_inner_comm (z - x) g]
    ring
  refine ⟨hmem.1, hmem.2.1, ?_⟩
  linarith

/-- Strong-convexity gap identity for the weakly convex proximal point `xHat = prox_{lam Φ}(x)`:
for any `x ∈ dom Φ`,
`(Φ xHat).toReal - (Φ x).toReal + (ρ / 2) * ‖xHat - x‖² ≤ -(lam⁻¹ - ρ) * ‖xHat - x‖²`. -/
theorem erealProx_composite_gap_le {Φ : H → EReal} {ρ lam : ℝ} {x : H}
    (hp : IsProperEReal Φ) (hlsc : LowerSemicontinuous Φ) (hΦ : IsWeaklyConvexEReal ρ Φ)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hx : Φ x ≠ ⊤) :
    let xHat := erealProx lam Φ x
    (Φ xHat).toReal - (Φ x).toReal + (ρ / 2) * ‖xHat - x‖ ^ 2 ≤
      -(lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2 := by
  set xHat := erealProx lam Φ x
  have hmem := erealProx_mem hp hlsc hΦ hlam hlam_ρ x
  have hsub := erealProx_mem_weakSubdiff hp hlsc hΦ hlam hlam_ρ x
  have hineq := hsub.2.2 x
  rw [← EReal.coe_toReal hmem.1 hmem.2.1, ← EReal.coe_toReal hx (hp.1 x),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  have hinner : ⟪lam⁻¹ • (x - xHat), x - xHat⟫_ℝ = lam⁻¹ * ‖xHat - x‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_rev]
  rw [norm_sub_rev x xHat, hinner] at hineq
  linarith

end CompositeBasics

section DeterministicProxSubgrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-step Moreau envelope decrease for extended-real composite proximal subgradient descent**
`[davis2019]`: `x1 = prox_{α r}(x - α • g)` on `Φ = f + r` (`f` `ρ`-weakly convex, `r` proper lsc
convex, `g ∈ erealWeakSubdiff ρ f x`). This statement differs from Theorem 3.1 of `[davis2019]` by
giving the deterministic extended-real composite inequality directly without taking expectation. -/
@[main_result, cite davis2019 "Theorem 3.1, proximal subgradient one-step Moreau descent"
  (relation := adapted)]
theorem proxSubgrad_erealMoreau_one_step {f r : H → EReal} {ρ lam α : ℝ} {x g : H}
    (hpf : IsProperEReal f) (hpr : IsProperEReal r)
    (hlscf : LowerSemicontinuous f) (hlscr : LowerSemicontinuous r)
    (hf : IsWeaklyConvexEReal ρ f) (hr : IsConvexEReal r)
    (hpΦ : IsProperEReal (fun y ↦ f y + r y))
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hα : 0 < α)
    (hg : g ∈ erealWeakSubdiff ρ f x) (hx_r : r x ≠ ⊤) :
    let Φ := fun y ↦ f y + r y
    let x1 := erealProx α r (x - α • g)
    let xHat := erealProx lam Φ x
    erealMoreauEnv lam Φ x1 ≤
      erealMoreauEnv lam Φ x -
        α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2 +
        (lam⁻¹ / 2) * α ^ 2 * ‖g‖ ^ 2 +
        lam⁻¹ * α * ((r x).toReal - (r x1).toReal) := by
  set Φ := fun y ↦ f y + r y
  set x1 := erealProx α r (x - α • g)
  set xHat := erealProx lam Φ x
  have hlscΦ : LowerSemicontinuous Φ := fun y a ha ↦ by
    have hr_cases : r y = ⊥ ∨ r y = ⊤ ∨ ∃ v : ℝ, r y = (v : EReal) := by
      cases h : r y using EReal.rec with
      | bot => exact Or.inl rfl
      | top => exact Or.inr (Or.inl rfl)
      | coe v => exact Or.inr (Or.inr ⟨v, rfl⟩)
    have hf_cases : f y = ⊥ ∨ f y = ⊤ ∨ ∃ v : ℝ, f y = (v : EReal) := by
      cases h : f y using EReal.rec with
      | bot => exact Or.inl rfl
      | top => exact Or.inr (Or.inl rfl)
      | coe v => exact Or.inr (Or.inr ⟨v, rfl⟩)
    rcases hf_cases with hfb | hft | ⟨vf, hfv⟩
    · exact absurd hfb (hpf.1 y)
    · rcases hr_cases with hrb | hrt | ⟨vr, hrv⟩
      · exact absurd hrb (hpr.1 y)
      · cases a using EReal.rec with
        | bot =>
          filter_upwards [hlscf y (0 : EReal) (by simp [hft]), hlscr y (0 : EReal) (by simp [hrt])]
            with z hzf hzr
          exact (EReal.bot_lt_coe 0).trans (by
            simpa using EReal.add_lt_add hzf hzr)
        | coe c =>
          filter_upwards
            [hlscf y ((c / 2 + 1 : ℝ) : EReal) (by dsimp only; rw [hft]; exact EReal.coe_lt_top _),
              hlscr y ((c / 2 + 1 : ℝ) : EReal) (by dsimp only; rw [hrt]; exact EReal.coe_lt_top _)]
            with z hzf hzr
          calc (c : EReal) < ((c / 2 + 1 + (c / 2 + 1) : ℝ) : EReal) := by
                rw [EReal.coe_lt_coe_iff]; linarith
            _ = ((c / 2 + 1 : ℝ) : EReal) + ((c / 2 + 1 : ℝ) : EReal) := EReal.coe_add _ _
            _ < f z + r z := EReal.add_lt_add hzf hzr
        | top => simp [Φ, hft, hrt] at ha
      · cases a using EReal.rec with
        | bot =>
          filter_upwards [hlscf y (0 : EReal) (by dsimp only; rw [hft]; exact EReal.coe_lt_top _),
            hlscr y ((vr - 1 : ℝ) : EReal)
              (by dsimp only; rw [hrv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith)]
            with z hzf hzr
          calc (⊥ : EReal) < ((0 + (vr - 1) : ℝ) : EReal) := EReal.bot_lt_coe _
            _ = (0 : EReal) + ((vr - 1 : ℝ) : EReal) := EReal.coe_add _ _
            _ < f z + r z := EReal.add_lt_add hzf hzr
        | coe c =>
          filter_upwards
            [hlscf y ((c - vr + 2 : ℝ) : EReal) (by dsimp only; rw [hft]; exact EReal.coe_lt_top _),
              hlscr y ((vr - 1 : ℝ) : EReal)
                (by dsimp only; rw [hrv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith)]
            with z hzf hzr
          calc (c : EReal) < ((c - vr + 2 + (vr - 1) : ℝ) : EReal) := by
                rw [EReal.coe_lt_coe_iff]; linarith
            _ = ((c - vr + 2 : ℝ) : EReal) + ((vr - 1 : ℝ) : EReal) := EReal.coe_add _ _
            _ < f z + r z := EReal.add_lt_add hzf hzr
        | top => simp [Φ, hft, hrv] at ha
    · rcases hr_cases with hrb | hrt | ⟨vr, hrv⟩
      · exact absurd hrb (hpr.1 y)
      · cases a using EReal.rec with
        | bot =>
          filter_upwards
            [hlscf y ((vf - 1 : ℝ) : EReal)
                (by dsimp only; rw [hfv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith),
              hlscr y (0 : EReal) (by dsimp only; rw [hrt]; exact EReal.coe_lt_top _)]
            with z hzf hzr
          calc (⊥ : EReal) < ((vf - 1 + 0 : ℝ) : EReal) := EReal.bot_lt_coe _
            _ = ((vf - 1 : ℝ) : EReal) + (0 : EReal) := EReal.coe_add _ _
            _ < f z + r z := EReal.add_lt_add hzf hzr
        | coe c =>
          filter_upwards
            [hlscf y ((vf - 1 : ℝ) : EReal)
                (by dsimp only; rw [hfv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith),
              hlscr y ((c - vf + 2 : ℝ) : EReal)
                (by dsimp only; rw [hrt]; exact EReal.coe_lt_top _)]
            with z hzf hzr
          calc (c : EReal) < ((vf - 1 + (c - vf + 2) : ℝ) : EReal) := by
                rw [EReal.coe_lt_coe_iff]; linarith
            _ = ((vf - 1 : ℝ) : EReal) + ((c - vf + 2 : ℝ) : EReal) := EReal.coe_add _ _
            _ < f z + r z := EReal.add_lt_add hzf hzr
        | top => simp [Φ, hfv, hrt] at ha
      · cases a using EReal.rec with
        | bot =>
          filter_upwards
            [hlscf y ((vf - 1 : ℝ) : EReal)
                (by dsimp only; rw [hfv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith),
              hlscr y ((vr - 1 : ℝ) : EReal)
                (by dsimp only; rw [hrv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith)]
            with z hzf hzr
          calc (⊥ : EReal) < ((vf - 1 + (vr - 1) : ℝ) : EReal) := EReal.bot_lt_coe _
            _ = ((vf - 1 : ℝ) : EReal) + ((vr - 1 : ℝ) : EReal) := EReal.coe_add _ _
            _ < f z + r z := EReal.add_lt_add hzf hzr
        | coe c =>
          change (c : EReal) < f y + r y at ha
          rw [hfv, hrv, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
          set δ : ℝ := (vf + vr - c) / 3
          have hδ : 0 < δ := by dsimp [δ]; linarith
          filter_upwards
            [hlscf y ((vf - δ : ℝ) : EReal)
                (by dsimp only; rw [hfv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith),
              hlscr y ((vr - δ : ℝ) : EReal)
                (by dsimp only; rw [hrv, gt_iff_lt, EReal.coe_lt_coe_iff]; linarith)]
            with z hzf hzr
          calc (c : EReal) < ((vf - δ + (vr - δ) : ℝ) : EReal) := by
                rw [EReal.coe_lt_coe_iff]; dsimp [δ]; linarith
            _ = ((vf - δ : ℝ) : EReal) + ((vr - δ : ℝ) : EReal) := EReal.coe_add _ _
            _ < f z + r z := EReal.add_lt_add hzf hzr
        | top => simp [Φ, hfv, hrv, ← EReal.coe_add] at ha
  have hΦ : IsWeaklyConvexEReal ρ Φ := isWeaklyConvexEReal_composite hf hr hpf.1 hpr.1
  have hxHat_mem := erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ x
  have hxHat_f_ntop : f xHat ≠ ⊤ := fun ht ↦ by
    apply hxHat_mem.1; dsimp [Φ]; rw [ht, EReal.top_add_of_ne_bot (hpr.1 xHat)]
  have hxHat_r_ntop : r xHat ≠ ⊤ := fun ht ↦ by
    apply hxHat_mem.1; dsimp [Φ]; rw [ht, EReal.add_top_of_ne_bot (hpf.1 xHat)]
  have hx_Φ_ntop : Φ x ≠ ⊤ := by
    dsimp [Φ]
    rw [← EReal.coe_toReal hg.1 hg.2.1, ← EReal.coe_toReal hx_r (hpr.1 x), ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hMx := (erealMoreauEnv_eq_at_prox hpΦ hlscΦ hΦ hlam hlam_ρ x).2
  have hMx1_le : erealMoreauEnv lam Φ x1 ≤
      (Φ xHat).toReal + lam⁻¹ / 2 * ‖xHat - x1‖ ^ 2 := by
    have h1 := (erealMoreauEnv_eq_at_prox hpΦ hlscΦ hΦ hlam hlam_ρ x1).1
    have h2 := (erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ x1).2.2 xHat
    have hnbot : erealMoreauEnvEReal lam Φ x1 ≠ ⊥ := by
      rw [h1]; dsimp [erealProxObj]
      have hp1 := erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ x1
      rw [← EReal.coe_toReal hp1.1 hp1.2.1, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_ne_bot _
    have hntop : erealMoreauEnvEReal lam Φ x1 ≠ ⊤ := by
      rw [h1]; dsimp [erealProxObj]
      have hp1 := erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ x1
      rw [← EReal.coe_toReal hp1.1 hp1.2.1, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    rw [erealMoreauEnv, ← EReal.coe_le_coe_iff, EReal.coe_toReal hntop hnbot, h1]
    exact h2.trans_eq (by
      dsimp [erealProxObj]
      rw [EReal.coe_toReal hxHat_mem.1 hxHat_mem.2.1])
  obtain ⟨hx1_r_ntop, _, h3pt⟩ :=
    erealProx_step_three_point hpr hlscr hr hα hxHat_r_ntop (x := x) (g := g)
  rw [norm_sub_rev x1 xHat, norm_sub_rev x xHat] at h3pt
  have hsg := hg.2.2 xHat
  rw [← EReal.coe_toReal hg.1 hg.2.1, ← EReal.coe_toReal hxHat_f_ntop (hpf.1 xHat),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hsg
  have hΦ_xHat : (Φ xHat).toReal = (f xHat).toReal + (r xHat).toReal := by
    dsimp [Φ]
    rw [← EReal.coe_toReal hxHat_f_ntop (hpf.1 xHat),
      ← EReal.coe_toReal hxHat_r_ntop (hpr.1 xHat), ← EReal.coe_add]
    rfl
  have hΦ_x : (Φ x).toReal = (f x).toReal + (r x).toReal := by
    dsimp [Φ]
    rw [← EReal.coe_toReal hg.1 hg.2.1, ← EReal.coe_toReal hx_r (hpr.1 x), ← EReal.coe_add]
    rfl
  have hgap := erealProx_composite_gap_le hpΦ hlscΦ hΦ hlam hlam_ρ hx_Φ_ntop
  have hgrad_norm : (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2 =
      lam⁻¹ * (lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow, norm_sub_rev x xHat]
    field_simp [hlam.ne']
  have hmul_gap : lam⁻¹ * α * ((Φ xHat).toReal - (Φ x).toReal + ρ / 2 * ‖xHat - x‖ ^ 2) ≤
      -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2) := by
    calc lam⁻¹ * α * ((Φ xHat).toReal - (Φ x).toReal + ρ / 2 * ‖xHat - x‖ ^ 2)
        ≤ lam⁻¹ * α * (-(lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = -(α * (lam⁻¹ * (lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2)) := by ring
      _ = -(α * ((1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2)) := by rw [hgrad_norm]
      _ = -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2) := by ring
  have hcomb : (lam⁻¹ / 2) * (‖xHat - x1‖ ^ 2 - ‖xHat - x‖ ^ 2) ≤
      lam⁻¹ * α * ((Φ xHat).toReal - (Φ x).toReal + ρ / 2 * ‖xHat - x‖ ^ 2) +
        lam⁻¹ * α * ((r x).toReal - (r x1).toReal) +
        (lam⁻¹ / 2) * α ^ 2 * ‖g‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith [h3pt] :
      ‖xHat - x1‖ ^ 2 - ‖xHat - x‖ ^ 2 ≤
        2 * α * (⟪g, xHat - x⟫_ℝ + (r xHat).toReal - (r x1).toReal) + α ^ 2 * ‖g‖ ^ 2)
      (by positivity : 0 ≤ lam⁻¹ / 2)
    have h2 : ⟪g, xHat - x⟫_ℝ + (r xHat).toReal - (r x1).toReal ≤
        ((Φ xHat).toReal - (Φ x).toReal + ρ / 2 * ‖xHat - x‖ ^ 2) +
          ((r x).toReal - (r x1).toReal) := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ lam⁻¹ * α)
    linarith
  linarith

/-- **Davis–Drusvyatskiy stochastic one-step expected Moreau envelope descent** `[davis2019]` on
arbitrary complete real Hilbert spaces `H`:
for the **projected stochastic subgradient method** `x1 = proj_C(x - α • g)` onto a nonempty
closed convex set `C` (or equivalently `r = erealIndicator C`), given an unbiased conditional
weak subgradient `v = 𝔼[g | ℱ] ∈ ∂_ρ f(x)` and bounded conditional second moment, taking
expectation removes all zero-mean noise and leaves only `(λ⁻¹ / 2) * α² * 𝔼[‖g‖²]`. -/
@[main_result, cite davis2019 "Theorem 3.1, stochastic projected subgradient Moreau descent"
  (relation := exact)]
theorem stochProjSubgrad_erealMoreau_one_step_expected
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {C : Set H} {f : H → EReal} {ρ lam α : ℝ}
    {x x1 g v : Ω → H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hpf : IsProperEReal f) (hlscf : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hpΦ : IsProperEReal (fun y ↦ f y + erealIndicator C y))
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hα : 0 < α)
    (hx_mem : ∀ ω, x ω ∈ C)
    (hx1_eq : ∀ ω, x1 ω = erealProx α (erealIndicator C) (x ω - α • g ω))
    (hv : ∀ ω, v ω ∈ erealWeakSubdiff ρ f (x ω))
    (h_unbiased :
      ∫ ω, ⟪g ω - v ω, erealProx lam (fun y ↦ f y + erealIndicator C y) (x ω) - x ω⟫_ℝ ∂P = 0)
    (hM_int : Integrable (fun ω ↦ erealMoreauEnv lam (fun y ↦ f y + erealIndicator C y) (x ω)) P)
    (hM1_int : Integrable (fun ω ↦ erealMoreauEnv lam (fun y ↦ f y + erealIndicator C y) (x1 ω)) P)
    (hgrad_int : Integrable (fun ω ↦ ‖lam⁻¹ • (x ω -
      erealProx lam (fun y ↦ f y + erealIndicator C y) (x ω))‖ ^ 2) P)
    (hgn_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P)
    (hin_int : Integrable (fun ω ↦ ⟪g ω - v ω,
      erealProx lam (fun y ↦ f y + erealIndicator C y) (x ω) - x ω⟫_ℝ) P) :
    let Φ := fun y ↦ f y + erealIndicator C y
    ∫ ω, erealMoreauEnv lam Φ (x1 ω) ∂P ≤
      ∫ ω, erealMoreauEnv lam Φ (x ω) ∂P -
        α * (1 - lam * ρ) * ∫ ω, ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2 ∂P +
        (lam⁻¹ / 2) * α ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂P := by
  set Φ := fun y ↦ f y + erealIndicator C y
  have hpr := isProperEReal_erealIndicator hC_ne
  have hrlsc := lowerSemicontinuous_erealIndicator hC_closed
  have hrconv := isConvexEReal_erealIndicator hC_conv
  have hlscΦ : LowerSemicontinuous Φ := by
    intro y a ha
    by_cases hy : y ∈ C
    · have h0 : erealIndicator C y = 0 := by simp [erealIndicator, hy]
      have hlt : a < f y := by simpa [Φ, h0] using ha
      filter_upwards [hlscf y a hlt] with z hz
      by_cases hzc : z ∈ C
      · simpa [Φ, erealIndicator, hzc] using hz
      · simp only [Φ, erealIndicator, hzc, ite_false, EReal.add_top_of_ne_bot (hpf.1 z)]
        exact lt_top_of_lt hlt
    · have hopen : Cᶜ ∈ 𝓝 y := hC_closed.isOpen_compl.mem_nhds hy
      filter_upwards [hopen] with z hz
      simp only [Φ, erealIndicator, show z ∉ C from hz, ite_false,
        EReal.add_top_of_ne_bot (hpf.1 z)]
      simp only [Φ, erealIndicator, hy, ite_false, EReal.add_top_of_ne_bot (hpf.1 y)] at ha
      exact ha
  have hΦ := isWeaklyConvexEReal_composite hf hrconv hpf.1 hpr.1
  have hpw (ω : Ω) :
      erealMoreauEnv lam Φ (x1 ω) ≤
        erealMoreauEnv lam Φ (x ω) -
          α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2 +
          lam⁻¹ * α * ⟪g ω - v ω, erealProx lam Φ (x ω) - x ω⟫_ℝ +
          (lam⁻¹ / 2) * α ^ 2 * ‖g ω‖ ^ 2 := by
    set xHat := erealProx lam Φ (x ω)
    have hxHat_mem := erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ (x ω)
    have hxHat_C : xHat ∈ C := by
      by_contra hnot
      have htop : Φ xHat = ⊤ := by
        change f xHat + erealIndicator C xHat = ⊤
        simp only [erealIndicator, hnot, ite_false, EReal.add_top_of_ne_bot (hpf.1 xHat)]
      exact hxHat_mem.1 htop
    have hxHat_f_ntop : f xHat ≠ ⊤ := fun ht ↦ by
      have htop : Φ xHat = ⊤ := by
        change f xHat + erealIndicator C xHat = ⊤
        simp only [erealIndicator, hxHat_C, ite_true, add_zero, ht]
      exact hxHat_mem.1 htop
    have hx_r_ntop : erealIndicator C (x ω) ≠ ⊤ := by simp [erealIndicator, hx_mem ω]
    have hx_Φ_ntop : Φ (x ω) ≠ ⊤ := by
      dsimp [Φ]
      rw [← EReal.coe_toReal (hv ω).1 (hv ω).2.1, show erealIndicator C (x ω) = 0 by
        simp [erealIndicator, hx_mem ω], add_zero]
      exact EReal.coe_ne_top _
    have hMx := (erealMoreauEnv_eq_at_prox hpΦ hlscΦ hΦ hlam hlam_ρ (x ω)).2
    have hMx1_le : erealMoreauEnv lam Φ (x1 ω) ≤
        (Φ xHat).toReal + lam⁻¹ / 2 * ‖xHat - x1 ω‖ ^ 2 := by
      have h1 := (erealMoreauEnv_eq_at_prox hpΦ hlscΦ hΦ hlam hlam_ρ (x1 ω)).1
      have h2 := (erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ (x1 ω)).2.2 xHat
      have hnbot : erealMoreauEnvEReal lam Φ (x1 ω) ≠ ⊥ := by
        rw [h1]; dsimp [erealProxObj]
        have hp1 := erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ (x1 ω)
        rw [← EReal.coe_toReal hp1.1 hp1.2.1, ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_ne_bot _
      have hntop : erealMoreauEnvEReal lam Φ (x1 ω) ≠ ⊤ := by
        rw [h1]; dsimp [erealProxObj]
        have hp1 := erealProx_mem hpΦ hlscΦ hΦ hlam hlam_ρ (x1 ω)
        rw [← EReal.coe_toReal hp1.1 hp1.2.1, ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_ne_top _
      rw [erealMoreauEnv, ← EReal.coe_le_coe_iff, EReal.coe_toReal hntop hnbot, h1]
      exact h2.trans_eq (by
        dsimp [erealProxObj]
        rw [EReal.coe_toReal hxHat_mem.1 hxHat_mem.2.1])
    have hxHat_r_ntop : erealIndicator C xHat ≠ ⊤ := by simp [erealIndicator, hxHat_C]
    obtain ⟨hx1_r_ntop, _, h3pt⟩ :=
      erealProx_step_three_point hpr hrlsc hrconv hα hxHat_r_ntop (x := x ω) (g := g ω)
    rw [← hx1_eq ω, norm_sub_rev (x1 ω) xHat, norm_sub_rev (x ω) xHat] at h3pt
    have hx1_C : x1 ω ∈ C := by
      by_contra hnot; apply hx1_r_ntop
      rw [← hx1_eq ω]
      simp [erealIndicator, hnot]
    simp only [erealIndicator, hxHat_C, hx1_C, ite_true, EReal.toReal_zero,
      add_zero] at h3pt
    have hsg := (hv ω).2.2 xHat
    rw [← EReal.coe_toReal (hv ω).1 (hv ω).2.1, ← EReal.coe_toReal hxHat_f_ntop (hpf.1 xHat),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsg
    have hΦ_xHat : (Φ xHat).toReal = (f xHat).toReal := by
      simp [Φ, erealIndicator, hxHat_C]
    have hΦ_x : (Φ (x ω)).toReal = (f (x ω)).toReal := by
      simp [Φ, erealIndicator, hx_mem ω]
    have hgap := erealProx_composite_gap_le hpΦ hlscΦ hΦ hlam hlam_ρ hx_Φ_ntop
    have hgrad_norm : (1 - lam * ρ) * ‖lam⁻¹ • (x ω - xHat)‖ ^ 2 =
        lam⁻¹ * (lam⁻¹ - ρ) * ‖xHat - x ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow, norm_sub_rev (x ω) xHat]
      field_simp [hlam.ne']
    have hmul_gap : lam⁻¹ * α * ((Φ xHat).toReal - (Φ (x ω)).toReal + ρ / 2 * ‖xHat - x ω‖ ^ 2) ≤
        -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - xHat)‖ ^ 2) := by
      calc lam⁻¹ * α * ((Φ xHat).toReal - (Φ (x ω)).toReal + ρ / 2 * ‖xHat - x ω‖ ^ 2)
          ≤ lam⁻¹ * α * (-(lam⁻¹ - ρ) * ‖xHat - x ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = -(α * (lam⁻¹ * (lam⁻¹ - ρ) * ‖xHat - x ω‖ ^ 2)) := by ring
        _ = -(α * ((1 - lam * ρ) * ‖lam⁻¹ • (x ω - xHat)‖ ^ 2)) := by rw [hgrad_norm]
        _ = -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - xHat)‖ ^ 2) := by ring
    have hsplit_g : ⟪g ω, xHat - x ω⟫_ℝ =
        ⟪v ω, xHat - x ω⟫_ℝ + ⟪g ω - v ω, xHat - x ω⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have h1 := mul_le_mul_of_nonneg_left (by linarith [h3pt] :
      ‖xHat - x1 ω‖ ^ 2 - ‖xHat - x ω‖ ^ 2 ≤ 2 * α * ⟪g ω, xHat - x ω⟫_ℝ + α ^ 2 * ‖g ω‖ ^ 2)
      (by positivity : 0 ≤ lam⁻¹ / 2)
    have h2 := mul_le_mul_of_nonneg_left (by linarith :
      ⟪v ω, xHat - x ω⟫_ℝ ≤ (Φ xHat).toReal - (Φ (x ω)).toReal + ρ / 2 * ‖xHat - x ω‖ ^ 2)
      (by positivity : 0 ≤ lam⁻¹ * α)
    rw [hsplit_g] at h1
    linarith
  have hrhs_int : Integrable (fun ω ↦
      erealMoreauEnv lam Φ (x ω) -
        α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2 +
        lam⁻¹ * α * ⟪g ω - v ω, erealProx lam Φ (x ω) - x ω⟫_ℝ +
        (lam⁻¹ / 2) * α ^ 2 * ‖g ω‖ ^ 2) P :=
    ((hM_int.sub (hgrad_int.const_mul _)).add (hin_int.const_mul _)).add (hgn_int.const_mul _)
  have hint := integral_mono hM1_int hrhs_int hpw
  have hsplit :
      ∫ ω, (erealMoreauEnv lam Φ (x ω) -
        α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2 +
        lam⁻¹ * α * ⟪g ω - v ω, erealProx lam Φ (x ω) - x ω⟫_ℝ +
        (lam⁻¹ / 2) * α ^ 2 * ‖g ω‖ ^ 2) ∂P =
      ∫ ω, erealMoreauEnv lam Φ (x ω) ∂P -
        α * (1 - lam * ρ) * ∫ ω, ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2 ∂P +
        (lam⁻¹ / 2) * α ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂P := by
    have h1 := integral_add (f := fun ω ↦
        erealMoreauEnv lam Φ (x ω) -
        α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2 +
        lam⁻¹ * α * ⟪g ω - v ω, erealProx lam Φ (x ω) - x ω⟫_ℝ)
      (g := fun ω ↦ (lam⁻¹ / 2) * α ^ 2 * ‖g ω‖ ^ 2)
      ((hM_int.sub (hgrad_int.const_mul _)).add (hin_int.const_mul _)) (hgn_int.const_mul _)
    have h2 := integral_add (f := fun ω ↦
        erealMoreauEnv lam Φ (x ω) -
        α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2)
      (g := fun ω ↦ lam⁻¹ * α * ⟪g ω - v ω, erealProx lam Φ (x ω) - x ω⟫_ℝ)
      (hM_int.sub (hgrad_int.const_mul _)) (hin_int.const_mul _)
    have h3 := integral_sub (f := fun ω ↦ erealMoreauEnv lam Φ (x ω))
      (g := fun ω ↦ α * (1 - lam * ρ) * ‖lam⁻¹ • (x ω - erealProx lam Φ (x ω))‖ ^ 2)
      hM_int (hgrad_int.const_mul _)
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul,
      h_unbiased, mul_zero, add_zero]
  exact hint.trans_eq hsplit

/-- **General weighted average rate from one-step Moreau descent** (covers both deterministic
and stochastic algorithms in one clean telescoping theorem): if
`a k ≤ b k - b (k + 1) + c k` with `a k = α k * (1 - lam * ρ) * E_grad_sq k` and
`c k = (lam⁻¹ / 2) * (α k)² * L²`, then
`∑_{k<T} (α k / ∑_{j<T} α j) * E_grad_sq k ≤`
`(b 0 - lb + (lam⁻¹ / 2) * L² * ∑_{k<T} (α k)²) / ((1 - lam * ρ) * ∑_{k<T} α k)`. -/
theorem weighted_moreau_rate_of_telescoping {α Egrad b : ℕ → ℝ} {ρ lam L lb : ℝ} {T : ℕ}
    (hT : 0 < T) (_hlam : 0 < lam) (hlam_ρ : lam * ρ < 1)
    (hα : ∀ k, 0 < α k)
    (hstep : ∀ k < T, b (k + 1) ≤ b k - α k * (1 - lam * ρ) * Egrad k +
      (lam⁻¹ / 2) * (α k) ^ 2 * L ^ 2)
    (hlb : lb ≤ b T) :
    (∑ k ∈ range T, α k * Egrad k) / (∑ k ∈ range T, α k) ≤
      (b 0 - lb + (lam⁻¹ / 2) * L ^ 2 * ∑ k ∈ range T, (α k) ^ 2) /
        ((1 - lam * ρ) * ∑ k ∈ range T, α k) := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  have hsum_α_pos : 0 < ∑ k ∈ range T, α k :=
    Finset.sum_pos (fun k _ ↦ hα k) ⟨0, Finset.mem_range.mpr hT⟩
  have htel (m : ℕ) : ∑ k ∈ range m, (b k - b (k + 1)) = b 0 - b m := by
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum :
      (1 - lam * ρ) * ∑ k ∈ range T, α k * Egrad k ≤
        b 0 - lb + (lam⁻¹ / 2) * L ^ 2 * ∑ k ∈ range T, (α k) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ range T, (1 - lam * ρ) * (α k * Egrad k)
        ≤ ∑ k ∈ range T, ((b k - b (k + 1)) + (lam⁻¹ / 2) * L ^ 2 * (α k) ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have h := hstep k (Finset.mem_range.mp hk)
          linarith
      _ = (b 0 - b T) + (lam⁻¹ / 2) * L ^ 2 * ∑ k ∈ range T, (α k) ^ 2 := by
          rw [Finset.sum_add_distrib, htel T, ← Finset.mul_sum]
      _ ≤ b 0 - lb + (lam⁻¹ / 2) * L ^ 2 * ∑ k ∈ range T, (α k) ^ 2 := by linarith
  rw [div_le_div_iff₀ hsum_α_pos (mul_pos h1m hsum_α_pos)]
  have := mul_le_mul_of_nonneg_right hsum hsum_α_pos.le
  linarith

/-- **Davis–Drusvyatskiy `O(T^{-1/2})` squared and `O(T^{-1/4})` expected Moreau gradient rate**
`[davis2019]`: with constant step size `α = γ / √T` (`γ > 0`), after `T > 0` iterations,
`(1 / T) * ∑_{k<T} Egrad_sq k ≤ ((b 0 - lb) / γ + (lam⁻¹ / 2) * L² * γ) / ((1 - lam * ρ) * √T)`,
and for nonnegative `Egrad k` with `(Egrad k)² ≤ Egrad_sq k` (e.g. Jensen `(𝔼[‖∇M‖])² ≤ 𝔼[‖∇M‖²]`),
`(1 / T) * ∑_{k<T} Egrad k ≤`
`√(((b 0 - lb) / γ + (lam⁻¹ / 2) * L² * γ) / (1 - lam * ρ)) * T ^ (-(1/4 : ℝ))`. -/
@[main_result, cite davis2019 "Corollary 3.2, O(T^{-1/4}) Moreau gradient rate"
  (relation := exact)]
theorem davis_drusvyatskiy_const_step_rate {Egrad_sq Egrad b : ℕ → ℝ} {ρ lam γ L lb : ℝ} {T : ℕ}
    (hT : 0 < T) (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hγ : 0 < γ)
    (hstep : ∀ k < T, b (k + 1) ≤ b k - (γ / √(T : ℝ)) * (1 - lam * ρ) * Egrad_sq k +
      (lam⁻¹ / 2) * (γ / √(T : ℝ)) ^ 2 * L ^ 2)
    (hlb : lb ≤ b T)
    (hjensen : ∀ k < T, (Egrad k) ^ 2 ≤ Egrad_sq k) :
    let C := ((b 0 - lb) / γ + (lam⁻¹ / 2) * L ^ 2 * γ) / (1 - lam * ρ)
    (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad_sq k ≤ C / √(T : ℝ) ∧
      (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad k ≤ √C / ((T : ℝ) ^ (1 / 4 : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  set α : ℝ := γ / √(T : ℝ)
  have hα_pos : 0 < α := div_pos hγ hsqrt_pos
  have hw := weighted_moreau_rate_of_telescoping (α := fun _ ↦ α) hT hlam hlam_ρ
    (fun _ ↦ hα_pos) hstep hlb
  have hsum_α : ∑ _k ∈ range T, α = (T : ℝ) * α := by simp
  have hsum_α2 : ∑ _k ∈ range T, α ^ 2 = γ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, α, div_pow,
      Real.sq_sqrt hT_pos.le]
    field_simp [hT_pos.ne']
  rw [← Finset.mul_sum, hsum_α, hsum_α2] at hw
  have hsq_rate : (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad_sq k ≤
      (((b 0 - lb) / γ + (lam⁻¹ / 2) * L ^ 2 * γ) / (1 - lam * ρ)) / √(T : ℝ) := by
    have hlhs : α * (∑ k ∈ range T, Egrad_sq k) / ((T : ℝ) * α) =
        (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad_sq k := by
      field_simp [hα_pos.ne', hT_pos.ne']
    have hrhs : (b 0 - lb + lam⁻¹ / 2 * L ^ 2 * γ ^ 2) / ((1 - lam * ρ) * ((T : ℝ) * α)) =
        (((b 0 - lb) / γ + lam⁻¹ / 2 * L ^ 2 * γ) / (1 - lam * ρ)) / √(T : ℝ) := by
      dsimp [α]
      have hsq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
      field_simp [h1m.ne', hγ.ne', hT_pos.ne', hsqrt_pos.ne']
      rw [hsq]
    rwa [hlhs, hrhs] at hw
  refine ⟨hsq_rate, ?_⟩
  set C := ((b 0 - lb) / γ + (lam⁻¹ / 2) * L ^ 2 * γ) / (1 - lam * ρ)
  have hC_nn : 0 ≤ C := by
    have hnn : 0 ≤ (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad_sq k := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
      exact (sq_nonneg (Egrad k)).trans (hjensen k (Finset.mem_range.mp hk))
    have : 0 ≤ C / √(T : ℝ) := hnn.trans hsq_rate
    exact nonneg_of_mul_nonneg_left (by simpa [div_eq_mul_inv] using this) (inv_pos.mpr hsqrt_pos)
  have hcs : ((1 / (T : ℝ)) * ∑ k ∈ range T, Egrad k) ^ 2 ≤
      (1 / (T : ℝ)) * ∑ k ∈ range T, (Egrad k) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range T) (fun _ ↦ (1 : ℝ)) Egrad
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hT_pos 2),
      inv_mul_eq_div]
    calc (∑ k ∈ range T, Egrad k) ^ 2
        ≤ (T : ℝ) * ∑ k ∈ range T, (Egrad k) ^ 2 := h
      _ = ((∑ k ∈ range T, (Egrad k) ^ 2) / (T : ℝ)) * (T : ℝ) ^ 2 := by
          field_simp [hT_pos.ne']
  have hsum_j : (1 / (T : ℝ)) * ∑ k ∈ range T, (Egrad k) ^ 2 ≤
      (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad_sq k :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ hjensen k (Finset.mem_range.mp hk))
      (by positivity)
  have hpow_sq : (√C / (T : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = C / √(T : ℝ) := by
    rw [div_pow, Real.sq_sqrt hC_nn, ← Real.rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hT_pos.le]
    norm_num
    rw [Real.sqrt_eq_rpow]
  have hrhs_nn : 0 ≤ √C / (T : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hsq_le : ((1 / (T : ℝ)) * ∑ k ∈ range T, Egrad k) ^ 2 ≤
      (√C / (T : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [hpow_sq]; linarith
  exact (abs_le_of_sq_le_sq' hsq_le hrhs_nn).2

/-- **Explicit `O(ε^{-4})` sample/iteration complexity for Davis–Drusvyatskiy** `[davis2019]`:
for any `ε > 0`, if `T ≥ ⌈C² / ε⁴⌉` (with `C > 0`), then the uniform average Moreau gradient norm
satisfies `(1 / T) * ∑_{k<T} Egrad k ≤ ε` (so a uniformly sampled iterate satisfies
`𝔼[‖∇M_{λ Φ}(x_{k*})‖] ≤ ε`, and deterministically some iterate `k < T` satisfies
`‖∇M_{λ Φ}(x_k)‖ ≤ ε`). -/
@[main_result, cite davis2019 "Corollary 3.2, O(ε^{-4}) Moreau stationarity complexity"
  (relation := exact)]
theorem davis_drusvyatskiy_eps_complexity {Egrad_sq Egrad b : ℕ → ℝ}
    {ρ lam γ L lb ε : ℝ} {T : ℕ}
    (hε : 0 < ε) (hT : 0 < T) (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hγ : 0 < γ)
    (hT_ge : (((b 0 - lb) / γ + (lam⁻¹ / 2) * L ^ 2 * γ) / (1 - lam * ρ)) ^ 2 / ε ^ 4 ≤ (T : ℝ))
    (hstep : ∀ k < T, b (k + 1) ≤ b k - (γ / √(T : ℝ)) * (1 - lam * ρ) * Egrad_sq k +
      (lam⁻¹ / 2) * (γ / √(T : ℝ)) ^ 2 * L ^ 2)
    (hlb : lb ≤ b T)
    (hjensen : ∀ k < T, (Egrad k) ^ 2 ≤ Egrad_sq k) :
    (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad k ≤ ε ∧
      ∃ k < T, Egrad k ≤ ε := by
  have hrate := (davis_drusvyatskiy_const_step_rate hT hlam hlam_ρ hγ hstep hlb hjensen).2
  set C := ((b 0 - lb) / γ + (lam⁻¹ / 2) * L ^ 2 * γ) / (1 - lam * ρ)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hC_nn : 0 ≤ C := by
    have h1 := (davis_drusvyatskiy_const_step_rate hT hlam hlam_ρ hγ hstep hlb hjensen).1
    have hnn : 0 ≤ (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad_sq k :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦
        (sq_nonneg (Egrad k)).trans (hjensen k (Finset.mem_range.mp hk)))
    have hnn' : 0 ≤ C / √(T : ℝ) := hnn.trans h1
    exact nonneg_of_mul_nonneg_left (by simpa [div_eq_mul_inv] using hnn')
      (inv_pos.mpr (Real.sqrt_pos.mpr hT_pos))
  have hbound : √C / (T : ℝ) ^ (1 / 4 : ℝ) ≤ ε := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
    have h4 : (√C) ^ 4 ≤ (ε * (T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      have hl : (√C) ^ 4 = C ^ 2 := by
        calc (√C) ^ 4 = ((√C) ^ 2) ^ 2 := by ring
          _ = C ^ 2 := by rw [Real.sq_sqrt hC_nn]
      have hr : (ε * (T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = ε ^ 4 * (T : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 4,
          ← Real.rpow_mul hT_pos.le]
        norm_num
      rw [hl, hr]
      linarith [(div_le_iff₀ (pow_pos hε 4)).mp hT_ge]
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
  have havg : (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad k ≤ ε := hrate.trans hbound
  refine ⟨havg, ?_⟩
  by_contra hno
  push Not at hno
  have hgt : ∑ _k ∈ range T, ε < ∑ k ∈ range T, Egrad k :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hT⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul : ε < (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad k := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hT_pos]
    linarith
  linarith

/-- **Near-stationarity corollary from Moreau gradient bound**: if
`‖∇M_{lam Φ}(x)‖ ≤ ε`, then `p = erealProx lam Φ x` is `ε`-near-stationary:
`‖p - x‖ ≤ lam * ε` and `∇M_{lam Φ}(x) ∈ erealWeakSubdiff ρ Φ p` with `‖∇M_{lam Φ}(x)‖ ≤ ε`. -/
theorem near_stationary_of_erealMoreau_grad_le {Φ : H → EReal} {ρ lam ε : ℝ} {x : H}
    (hp : IsProperEReal Φ) (hlsc : LowerSemicontinuous Φ) (hΦ : IsWeaklyConvexEReal ρ Φ)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1)
    (hgrad : ‖lam⁻¹ • (x - erealProx lam Φ x)‖ ≤ ε) :
    ∃ (p g : H), ‖p - x‖ ≤ lam * ε ∧ g ∈ erealWeakSubdiff ρ Φ p ∧ ‖g‖ ≤ ε := by
  obtain ⟨hmem, hdist, _⟩ := erealProx_near_stationary hp hlsc hΦ hlam hlam_ρ x
  refine ⟨erealProx lam Φ x, lam⁻¹ • (x - erealProx lam Φ x), ?_, hmem, hgrad⟩
  rw [hdist]
  exact mul_le_mul_of_nonneg_left hgrad hlam.le

/-- **Diminishing step size `α k = c / √(k + 1)`** harmonic and square-root partial sum bounds
for the Davis–Drusvyatskiy stochastic subgradient method:
`∑_{k < T} (1 / (k + 1)) ≤ 1 + Real.log T` and `√T ≤ ∑_{k < T} (1 / √(k + 1))`. -/
theorem diminishing_step_sum_bounds {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ range T, 1 / ((k : ℝ) + 1)) ≤ 1 + Real.log (T : ℝ) ∧
      √(T : ℝ) ≤ ∑ k ∈ range T, 1 / √((k : ℝ) + 1) := by
  constructor
  · induction T with
    | zero => exact absurd hT (lt_irrefl 0)
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hstep := ih (Nat.pos_of_ne_zero hn)
        rw [Finset.sum_range_succ]
        have hlog : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
          have h1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) =
              -Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
            rw [Real.log_div hpos.ne' (by positivity)]; ring
          have h2 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hpos (by positivity))
          have h3 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
            field_simp; ring
          linarith
        push_cast
        linarith
  · calc √(T : ℝ)
        = (T : ℝ) * (1 / √(T : ℝ)) := by
          have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
          have hs : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hTpos
          field_simp [hs.ne']
          exact Real.sq_sqrt hTpos.le
      _ = ∑ _k ∈ range T, 1 / √(T : ℝ) := by simp
      _ ≤ ∑ k ∈ range T, 1 / √((k : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hle : (k : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt hle)

end DeterministicProxSubgrad

end OptimizationDynamics.Nonconvex
