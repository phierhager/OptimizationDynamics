/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Dynamics.Splitting.ProximalGradient
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity.Finset
public import OptimizationDynamics.Dynamics.Splitting.Basic
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Convergence.ProximalGradient.FISTA

/-!
# Adaptive gradient-based restart and non-Euclidean Bregman composite acceleration

This module formalizes two generalizations of accelerated composite optimization:

1. **O'Donoghue–Candès adaptive gradient-based restart ([odonoghue2015])** on arbitrary real
   Hilbert spaces:
   * `gradientRestartTrigger`: the O'Donoghue–Candès directional momentum-gradient condition
     `0 < ⟪y - x', x' - x⟫_ℝ`.
   * `odonoghueCandes_step_energy_le`: composite energy bound relating `G x' - G x` directly to
     `⟪y - x', x' - x⟫_ℝ`.
   * `adaptiveRestartFISTA_linear_convergence_of_pl_qg`: safeguarded adaptive gradient-based
     restart FISTA achieving global linear convergence under the Polyak–Łojasiewicz and quadratic
     growth conditions (with an explicit accelerated epoch cap `K + 1` and contraction factor
     `max (1 - γ * μ_pl) (4 / (γ * μ_qg * (K + 2) ^ 2))`).
2. **Non-Euclidean Bregman composite acceleration (`O(1 / k^2)` and `O(1 / k^γ)`)** on arbitrary
   real normed/Banach spaces (`[NormedAddCommGroup E] [NormedSpace ℝ E]`):
   * `bregmanAccelerated_objective_gap_le`: Auslender–Teboulle / Tseng non-Euclidean Bregman
     composite acceleration ([auslender2006]) with `O(L / (σ * (k + 2)^2))` rate for any
     `σ`-strongly convex Bregman regularizer `ψ` and norm-`L`-smooth convex objective `f`.
   * `bregmanRelativeSmooth_accelerated_gap_le`: relative-smooth Bregman composite acceleration
     ([lu2018]) under the triangle scaling property with exponent `γ ∈ [1, 2]`, achieving
     `O(c * L * (γ / (k + γ))^γ)` — in particular `O(1 / (k + 2)^2)` when `γ = 2`.
-/

@[expose] public section

open Filter Finset Set Topology Real
open scoped InnerProductSpace

namespace OptimizationDynamics

section AdaptiveRestart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **O'Donoghue–Candès gradient-based restart condition** ([odonoghue2015], eq. (13)):
restart momentum whenever the negative gradient-mapping step `y - x'` forms an acute angle with
the momentum displacement `x' - x`, i.e., `0 < ⟪y - x', x' - x⟫_ℝ`. -/
def gradientRestartTrigger (x y x' : H) : Prop :=
  0 < ⟪y - x', x' - x⟫_ℝ

/-- Exact composite descent bound connecting the objective change `G x' - G x` directly to the
O'Donoghue–Candès restart inner product `⟪y - x', x' - x⟫_ℝ` ([odonoghue2015]). -/
@[cite odonoghue2015 "Section 3.2, gradient restart energy bound" (relation := generalizes),
  nolint taxonomy]
theorem odonoghueCandes_step_energy_le {f g : H → ℝ} {F J : H → H} {s : Set H} {L : NNReal}
    {γ : ℝ} (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) {x y : H} (hx : x ∈ s) :
    let x' := Splitting.forwardBackwardStep γ F J y
    (f x' + g x') - (f x + g x) ≤
      (1 / (2 * γ)) * ‖x' - y‖ ^ 2 + (1 / γ) * ⟪y - x', x' - x⟫_ℝ := by
  dsimp only
  set x' := Splitting.forwardBackwardStep γ F J y
  have hmodel := Splitting.proximalGradient_three_point hf (subset_univ s)
    (fun w _ ↦ hF w) hL.lipschitzOnWith hJ hγ hstep (mem_univ y) hx
  change γ * ((f x' + g x') - (f x + g x)) ≤ (‖y - x‖ ^ 2 - ‖x' - x‖ ^ 2) / 2 at hmodel
  have hexp : ‖y - x‖ ^ 2 - ‖x' - x‖ ^ 2 =
      ‖x' - y‖ ^ 2 + 2 * ⟪y - x', x' - x⟫_ℝ := by
    rw [show y - x = (y - x') + (x' - x) by abel, norm_add_sq_real, norm_sub_rev y x']
    ring
  rw [hexp] at hmodel
  have hmul := mul_le_mul_of_nonneg_left hmodel (inv_nonneg.mpr hγ.le)
  have h1 : γ⁻¹ * (γ * ((f x' + g x') - (f x + g x))) = (f x' + g x') - (f x + g x) := by
    rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  have h2 : γ⁻¹ * ((‖x' - y‖ ^ 2 + 2 * ⟪y - x', x' - x⟫_ℝ) / 2) =
      (1 / (2 * γ)) * ‖x' - y‖ ^ 2 + (1 / γ) * ⟪y - x', x' - x⟫_ℝ := by
    field_simp [hγ.ne']
  linarith

/-- Recursive helper for `adaptiveRestartEpoch`. -/
noncomputable def adaptiveRestartEpochGo (f g : H → ℝ) (γ : ℝ) (F J : H → H) :
    ℕ → H → H → ℝ → H :=
  Nat.rec (fun x _ _ ↦ x) fun _ ih x y t ↦
    let _ := Classical.propDecidable
    let x' := Splitting.forwardBackwardStep γ F J y
    if (f x' + g x') ≤ (f x + g x) ∧ ¬ gradientRestartTrigger x y x' then
      let t' := (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2
      ih x' (x' + ((t - 1) / t') • (x' - x)) t'
    else
      Splitting.forwardBackwardStep γ F J x

/-- One epoch of **safeguarded O'Donoghue–Candès adaptive gradient-based restart FISTA**.
Inside an epoch starting at `x₀`, the algorithm runs constant-step FISTA steps `x_{k+1} = T(y_k)`
while maintaining `G(x_{k+1}) ≤ G(x_k)` and `¬ gradientRestartTrigger x_k y_k x_{k+1}`, up to a
horizon cap `K + 1`. If either the O'Donoghue–Candès gradient-restart trigger fires or monotone
descent fails before step `K + 1`, the epoch immediately performs a safeguarded proximal-gradient
restart step `T(x_k)` and resets momentum to `t = 1, y = T(x_k)`. -/
noncomputable def adaptiveRestartEpoch (f g : H → ℝ) (γ : ℝ) (F J : H → H)
    (K : ℕ) (x₀ : H) : H :=
  adaptiveRestartEpochGo f g γ F J (K + 1) x₀ x₀ 1

/-- Iterated adaptive gradient-restarted FISTA sequence over epochs `m = 0, 1, ...`. -/
noncomputable def adaptiveRestartFISTA (f g : H → ℝ) (γ : ℝ) (F J : H → H)
    (K : ℕ) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun _ prev ↦ adaptiveRestartEpoch f g γ F J K prev

private lemma adaptiveRestartEpochGo_eq_fista
    {f g : H → ℝ} {γ : ℝ} {F J : H → H} {x₀ : H} {n : ℕ}
    (h : ∀ j < n,
      let p := Splitting.fistaIterate (Splitting.forwardBackwardStep γ F J) x₀ j
      let x' := Splitting.forwardBackwardStep γ F J p.2
      (f x' + g x') ≤ (f p.1 + g p.1) ∧ ¬ gradientRestartTrigger p.1 p.2 x') :
    adaptiveRestartEpochGo f g γ F J n
        (Splitting.fistaIterate (Splitting.forwardBackwardStep γ F J) x₀ 0).1
        (Splitting.fistaIterate (Splitting.forwardBackwardStep γ F J) x₀ 0).2
        (fistaWeight 0) =
      (Splitting.fistaIterate (Splitting.forwardBackwardStep γ F J) x₀ n).1 := by
  let T := Splitting.forwardBackwardStep γ F J
  let G := fun z ↦ f z + g z
  suffices ∀ (m i : ℕ),
      (∀ j < m,
        let p := Splitting.fistaIterate T x₀ (i + j)
        let x' := T p.2
        G x' ≤ G p.1 ∧ ¬ gradientRestartTrigger p.1 p.2 x') →
      adaptiveRestartEpochGo f g γ F J m
          (Splitting.fistaIterate T x₀ i).1
          (Splitting.fistaIterate T x₀ i).2
          (fistaWeight i) =
        (Splitting.fistaIterate T x₀ (i + m)).1 by
    simpa using this n 0 (by simpa using h)
  intro m
  induction m with
  | zero => intro i _; simp [adaptiveRestartEpochGo]
  | succ m ih =>
    intro i hi
    have h0 := hi 0 (Nat.succ_pos m)
    simp only [Nat.add_zero] at h0
    have hrec : adaptiveRestartEpochGo f g γ F J (m + 1)
        (Splitting.fistaIterate T x₀ i).1 (Splitting.fistaIterate T x₀ i).2 (fistaWeight i) =
        let _ := Classical.propDecidable
        let x' := T (Splitting.fistaIterate T x₀ i).2
        if (f x' + g x') ≤
              (f (Splitting.fistaIterate T x₀ i).1 + g (Splitting.fistaIterate T x₀ i).1)
            ∧ ¬ gradientRestartTrigger (Splitting.fistaIterate T x₀ i).1
              (Splitting.fistaIterate T x₀ i).2 x' then
          let t' := (1 + Real.sqrt (1 + 4 * fistaWeight i ^ 2)) / 2
          adaptiveRestartEpochGo f g γ F J m x'
            (x' + ((fistaWeight i - 1) / t') • (x' - (Splitting.fistaIterate T x₀ i).1)) t'
        else
          T (Splitting.fistaIterate T x₀ i).1 := rfl
    rw [hrec]
    dsimp only
    split_ifs with hc
    · have ht_eq : (1 + Real.sqrt (1 + 4 * fistaWeight i ^ 2)) / 2 = fistaWeight (i + 1) := rfl
      rw [ht_eq]
      have hstep := ih (i + 1) fun j hj ↦ by
        have h' := hi (j + 1) (Nat.succ_lt_succ hj)
        rwa [show i + (j + 1) = i + 1 + j by omega] at h'
      rwa [show i + 1 + m = i + (m + 1) by omega] at hstep
    · exact (hc h0).elim

/-- **Global linear convergence of O'Donoghue–Candès adaptive gradient-based restart FISTA under
PL and quadratic growth ([odonoghue2015]).**
Suppose `G = f + g` satisfies:
1. One-step proximal-PL contraction `G (T x) - G xStar ≤ (1 - c_pl) * (G x - G xStar)` on `s`
   with `0 < c_pl < 1` (for smooth `f` with `μ`-PL and `γ L ≤ 1`, this holds with `c_pl = γ * μ`).
2. Quadratic growth `(μ_qg / 2) * ‖x - xStar‖ ^ 2 ≤ G x - G xStar` on `s` with `0 < μ_qg`.

Then every epoch of `adaptiveRestartFISTA` contracts `G - G xStar` by at most
`ρ := max (1 - c_pl) (4 / (γ * μ_qg * (K + 2) ^ 2))`, giving global linear convergence whenever
`4 < γ * μ_qg * (K + 2) ^ 2`. -/
@[main_result, cite odonoghue2015 "Section 3.2, adaptive gradient-based restart under PL and QG"
  (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := fista) (mode := lastIterate)
    (rate := "O(rho^m) linear convergence per adaptive restart epoch")]
theorem restartedFista_linear_convergence_of_pl_qg
    {f g : H → ℝ} {F J : H → H} {s : Set H} {L : NNReal} {γ μ_qg c_pl : ℝ} {x₀ xStar : H}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1)
    (hμ_qg : 0 < μ_qg) (_hc_pos : 0 < c_pl) (hc_lt : c_pl < 1)
    (hpl : ∀ x ∈ s, (f (Splitting.forwardBackwardStep γ F J x) +
        g (Splitting.forwardBackwardStep γ F J x)) - (f xStar + g xStar) ≤
      (1 - c_pl) * ((f x + g x) - (f xStar + g xStar)))
    (hqg : ∀ x ∈ s, (μ_qg / 2) * ‖x - xStar‖ ^ 2 ≤ (f x + g x) - (f xStar + g xStar))
    (hx₀ : x₀ ∈ s) (hxStar : xStar ∈ s)
    (hmin : IsMinOn (fun z ↦ f z + g z) s xStar) (K : ℕ) :
    let G := fun z ↦ f z + g z
    let ρ := max (1 - c_pl) (4 / (γ * μ_qg * ((K : ℝ) + 2) ^ 2))
    (∀ m : ℕ, adaptiveRestartFISTA f g γ F J K x₀ m ∈ s ∧
      G (adaptiveRestartFISTA f g γ F J K x₀ m) - G xStar ≤ ρ ^ m * (G x₀ - G xStar)) ∧
    (ρ < 1 → Tendsto (fun m ↦ G (adaptiveRestartFISTA f g γ F J K x₀ m)) atTop (𝓝 (G xStar))) := by
  dsimp only
  let T := Splitting.forwardBackwardStep γ F J
  let G : H → ℝ := fun z ↦ f z + g z
  let ρ := max (1 - c_pl) (4 / (γ * μ_qg * ((K : ℝ) + 2) ^ 2))
  have hT_mem (x : H) : T x ∈ s :=
    ((SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ _)).1
  have hρ_nn : 0 ≤ ρ := (sub_nonneg.mpr hc_lt.le).trans (le_max_left _ _)
  have hepoch (u : H) (hu : u ∈ s) :
      adaptiveRestartEpoch f g γ F J K u ∈ s ∧
      G (adaptiveRestartEpoch f g γ F J K u) - G xStar ≤ ρ * (G u - G xStar) := by
    classical
    by_cases hall : ∀ j < K + 1,
        let p := Splitting.fistaIterate T u j
        let x' := T p.2
        G x' ≤ G p.1 ∧ ¬ gradientRestartTrigger p.1 p.2 x'
    · have heq : adaptiveRestartEpoch f g γ F J K u = (Splitting.fistaIterate T u (K + 1)).1 := by
        unfold adaptiveRestartEpoch
        have := adaptiveRestartEpochGo_eq_fista (f := f) (g := g) (γ := γ) (F := F) (J := J)
          (x₀ := u) (n := K + 1) hall
        simpa [T, fistaWeight_zero] using this
      rw [heq]
      have hmem_end : (Splitting.fistaIterate T u (K + 1)).1 ∈ s := hT_mem _
      have hfis := OptimizationDynamics.fista_objective_gap_le hf hg hF hL hJ hγ hstep
        hu hxStar hmin K
      have hnorm : ‖u - xStar‖ ^ 2 ≤ (2 / μ_qg) * (G u - G xStar) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hμ_qg]
        linarith [hqg u hu]
      have h1 : 2 * ‖u - xStar‖ ^ 2 / (γ * ((K : ℝ) + 2) ^ 2) ≤
          (4 / (γ * μ_qg * ((K : ℝ) + 2) ^ 2)) * (G u - G xStar) := by
        have hK2 : (K : ℝ) + 2 ≠ 0 := by positivity
        calc 2 * ‖u - xStar‖ ^ 2 / (γ * ((K : ℝ) + 2) ^ 2)
            ≤ 2 * ((2 / μ_qg) * (G u - G xStar)) / (γ * ((K : ℝ) + 2) ^ 2) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnorm zero_le_two) (by positivity)
          _ = (4 / (γ * μ_qg * ((K : ℝ) + 2) ^ 2)) * (G u - G xStar) := by
              field_simp [hμ_qg.ne', hγ.ne', hK2]; ring
      have h2 : (4 / (γ * μ_qg * ((K : ℝ) + 2) ^ 2)) * (G u - G xStar) ≤ ρ * (G u - G xStar) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr (hmin hu))
      exact ⟨hmem_end, hfis.trans (h1.trans h2)⟩
    · have hgo : ∀ (m : ℕ) (x y : H) (t : ℝ), x ∈ s →
          ∀ (i : ℕ), x = (Splitting.fistaIterate T u i).1 →
          y = (Splitting.fistaIterate T u i).2 → t = fistaWeight i →
          G x ≤ G u →
          (¬ ∀ j < m,
            let p := Splitting.fistaIterate T u (i + j)
            G (T p.2) ≤ G p.1 ∧ ¬ gradientRestartTrigger p.1 p.2 (T p.2)) →
          adaptiveRestartEpochGo f g γ F J m x y t ∈ s ∧
          G (adaptiveRestartEpochGo f g γ F J m x y t) - G xStar ≤
            (1 - c_pl) * (G u - G xStar) := by
        intro m
        induction m with
        | zero =>
          intro x y t _ i _ _ _ _ hbad
          exact (hbad fun j hj ↦ (Nat.not_lt_zero j hj).elim).elim
        | succ m ih =>
          intro x y t hx_s i hxi hyi hti hG_le hbad
          have hrec : adaptiveRestartEpochGo f g γ F J (m + 1) x y t =
              let _ := Classical.propDecidable
              let x' := T y
              if (f x' + g x') ≤ (f x + g x) ∧ ¬ gradientRestartTrigger x y x' then
                let t' := (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2
                adaptiveRestartEpochGo f g γ F J m x' (x' + ((t - 1) / t') • (x' - x)) t'
              else
                T x := rfl
          rw [hrec]
          dsimp only
          split_ifs with hcond
          · have hcond_i : G (T (Splitting.fistaIterate T u i).2) ≤
                G (Splitting.fistaIterate T u i).1 ∧
                ¬ gradientRestartTrigger (Splitting.fistaIterate T u i).1
                    (Splitting.fistaIterate T u i).2
                    (T (Splitting.fistaIterate T u i).2) := by
              simpa [← hxi, ← hyi] using hcond
            have hbad' : ¬ ∀ j < m,
                let p := Splitting.fistaIterate T u ((i + 1) + j)
                G (T p.2) ≤ G p.1 ∧ ¬ gradientRestartTrigger p.1 p.2 (T p.2) := by
              intro hrest
              apply hbad
              intro j hj
              cases j with
              | zero => simpa using hcond_i
              | succ j' =>
                have hr := hrest j' (Nat.lt_of_succ_lt_succ hj)
                rwa [show i + 1 + j' = i + (j' + 1) by omega] at hr
            have hx'_s : T y ∈ s := hT_mem y
            have hx'_eq : T y = (Splitting.fistaIterate T u (i + 1)).1 := by
              rw [hyi]; rfl
            have hy'_eq : T y + ((t - 1) / ((1 + Real.sqrt (1 + 4 * t ^ 2)) / 2)) • (T y - x) =
                (Splitting.fistaIterate T u (i + 1)).2 := by
              rw [hxi, hyi, hti]; rfl
            have ht'_eq : (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2 = fistaWeight (i + 1) := by
              rw [hti]; rfl
            exact ih (T y) _ _ hx'_s (i + 1) hx'_eq hy'_eq ht'_eq
              (show G (T y) ≤ G u from hcond.1.trans hG_le) hbad'
          · refine ⟨hT_mem x, ?_⟩
            have hpl_x := hpl x hx_s
            have hmul : (1 - c_pl) * (G x - G xStar) ≤ (1 - c_pl) * (G u - G xStar) :=
              mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hc_lt.le)
            exact hpl_x.trans hmul
      obtain ⟨hmem_r, hle_r⟩ := hgo (K + 1) u u 1 hu 0 rfl rfl (fistaWeight_zero.symm)
        le_rfl (by simpa using hall)
      exact ⟨hmem_r, hle_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sub_nonneg.mpr (hmin hu)))⟩
  have hind : ∀ m : ℕ, adaptiveRestartFISTA f g γ F J K x₀ m ∈ s ∧
      G (adaptiveRestartFISTA f g γ F J K x₀ m) - G xStar ≤ ρ ^ m * (G x₀ - G xStar) := by
    intro m
    induction m with
    | zero => exact ⟨hx₀, by simp [adaptiveRestartFISTA]⟩
    | succ m ih =>
      obtain ⟨hm_s, hm_le⟩ := ih
      obtain ⟨hs', hle'⟩ := hepoch _ hm_s
      refine ⟨hs', ?_⟩
      calc G (adaptiveRestartFISTA f g γ F J K x₀ (m + 1)) - G xStar
          ≤ ρ * (G (adaptiveRestartFISTA f g γ F J K x₀ m) - G xStar) := hle'
        _ ≤ ρ * (ρ ^ m * (G x₀ - G xStar)) := mul_le_mul_of_nonneg_left hm_le hρ_nn
        _ = ρ ^ (m + 1) * (G x₀ - G xStar) := by rw [pow_succ']; ring
  refine ⟨hind, fun hρ1 ↦ ?_⟩
  have hgeom : Tendsto (fun m : ℕ ↦ ρ ^ m * (G x₀ - G xStar)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ1).mul_const (G x₀ - G xStar)
  have hgap : Tendsto (fun m ↦ G (adaptiveRestartFISTA f g γ F J K x₀ m) - G xStar) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ sub_nonneg.mpr (hmin (hind m).1)) (fun m ↦ (hind m).2) hgeom
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (G xStar)

/-- Smooth `μ`-PL one-step contraction: for any `L`-smooth function satisfying `μ`-PL with floor
`fmin`, a gradient step with `0 < γ` and `γ * L ≤ 1` contracts `f - fmin` by `1 - γ * μ`. -/
@[folklore, nolint taxonomy]
theorem gradientStep_pl_contraction {f : H → ℝ} {F : H → H} {L : NNReal} {γ μ fmin : ℝ} {x : H}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1)
    (hpl : IsPolyakLojasiewicz μ f F fmin) :
    f (gradientStep γ F x) - fmin ≤ (1 - γ * μ) * (f x - fmin) := by
  have hdesc := gradientStep_objective_le (η := γ) (x := x) hF hL
  have h1 : f (gradientStep γ F x) ≤ f x - (γ / 2) * ‖F x‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hstep (mul_nonneg hγ.le (sq_nonneg ‖F x‖))]
  have hpl_x := hpl x
  nlinarith [mul_le_mul_of_nonneg_left hpl_x hγ.le]

end AdaptiveRestart

section BregmanAcceleration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Triangle scaling property** for a Bregman regularizer `ψ` on `s` with constant `c` and
exponent `γ ∈ [1, 2]`:
`D((1 - θ) • x + θ • z, (1 - θ) • x + θ • z') ≤ c * θ ^ γ * D(z, z')`.
For Euclidean/Mahalanobis potentials this holds with `c = 1, γ = 2`. -/
def BregmanRegularizer.HasTriangleScalingOn (ψ : BregmanRegularizer E) (s : Set E)
    (c γ : ℝ) : Prop :=
  ∀ ⦃x z z' : E⦄, x ∈ s → z ∈ s → z' ∈ s → ∀ ⦃θ : ℝ⦄, θ ∈ Set.Icc (0 : ℝ) 1 →
    ψ.divergence ((1 - θ) • x + θ • z) ((1 - θ) • x + θ • z') ≤
      c * θ ^ γ * ψ.divergence z z'

/-- The Euclidean regularizer satisfies the triangle scaling property with optimal constants
`c = 1` and `γ = 2` on every set. -/
@[folklore, nolint taxonomy]
theorem BregmanRegularizer.euclidean_hasTriangleScalingOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Set H) :
    (BregmanRegularizer.euclidean H).HasTriangleScalingOn s 1 2 := by
  intro x z z' _ _ _ θ hθ
  simp only [euclidean_divergence, one_mul, Real.rpow_two]
  rw [show (1 - θ) • x + θ • z - ((1 - θ) • x + θ • z') = θ • (z - z') by module,
    norm_smul, Real.norm_of_nonneg hθ.1, mul_pow]
  ring_nf
  exact le_rfl

/-- One-step inequality for **Auslender–Teboulle / Tseng non-Euclidean Bregman composite
acceleration** on an arbitrary real normed space `E` ([auslender2006]).
Given `θ ∈ (0, 1]`, `y = (1 - θ) • x + θ • z`, `x' = (1 - θ) • x + θ • z'`, and Bregman proximal
optimality of `z'` with weight `λ`, if `f` is `L`-smooth w.r.t. `‖·‖` and `ψ` is `σ`-strongly
convex w.r.t. `‖·‖` (`λ ≥ L * θ / σ`), then
`(G x' - G u) + (θ * λ) * D(u, z') ≤ (1 - θ) * (G x - G u) + (θ * λ) * D(u, z)`. -/
@[cite auslender2006 "One-step Bregman acceleration inequality" (relation := generalizes),
  nolint taxonomy]
theorem bregmanAccelerated_one_step_le (ψ : BregmanRegularizer E)
    {f g : E → ℝ} {F : E → StrongDual ℝ E} {s : Set E} {L σ θ lam : ℝ}
    {x z z' u : E}
    (hf_conv : ∀ a ∈ s, ∀ b ∈ s, f b + F b (a - b) ≤ f a)
    (hf_smooth : ∀ a ∈ s, ∀ b ∈ s, f a ≤ f b + F b (a - b) + (L / 2) * ‖a - b‖ ^ 2)
    (hg : ConvexOn ℝ s g)
    (hψ_sc : ψ.CoercivePowerOn s (σ / 2) 2)
    (hL : 0 ≤ L) (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hlam_ge : L * θ / σ ≤ lam)
    (hx : x ∈ s) (hz : z ∈ s) (hz' : z' ∈ s) (hu : u ∈ s)
    (hopt : ∀ w ∈ s, 0 ≤ F ((1 - θ) • x + θ • z) (w - z') +
      lam * (ψ.gradient z' - ψ.gradient z) (w - z') + (g w - g z')) :
    let x' := (1 - θ) • x + θ • z'
    ((f x' + g x') - (f u + g u)) + (θ * lam) * ψ.divergence u z' ≤
      (1 - θ) * ((f x + g x) - (f u + g u)) + (θ * lam) * ψ.divergence u z := by
  dsimp only
  set y := (1 - θ) • x + θ • z
  set x' := (1 - θ) • x + θ • z'
  have hy : y ∈ s := hg.1 hx hz (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
  have hx' : x' ∈ s := hg.1 hx hz' (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
  have hdiff : x' - y = θ • (z' - z) := by dsimp [x', y]; module
  have hsm := hf_smooth x' hx' y hy
  rw [hdiff, norm_smul, Real.norm_of_nonneg hθ0.le, mul_pow] at hsm
  have hsc : (σ / 2) * ‖z' - z‖ ^ 2 ≤ ψ.divergence z' z := by
    simpa only [Real.rpow_two] using hψ_sc hz' hz
  have hquad : (L / 2) * (θ ^ 2 * ‖z' - z‖ ^ 2) ≤ (θ * lam) * ψ.divergence z' z := by
    have h1 : (L / 2) * (θ ^ 2 * ‖z' - z‖ ^ 2) = (L * θ ^ 2 / σ) * ((σ / 2) * ‖z' - z‖ ^ 2) := by
      field_simp [hσ.ne']
    have h2 : L * θ ^ 2 / σ ≤ θ * lam := by
      have hm := mul_le_mul_of_nonneg_left hlam_ge hθ0.le
      linarith [show θ * (L * θ / σ) = L * θ ^ 2 / σ by ring]
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hsc (by positivity)).trans
      (mul_le_mul_of_nonneg_right h2 (ψ.divergence_nonneg z' z))
  have hlin_split : F y (θ • (z' - z)) =
      (1 - θ) * F y (x - y) + θ * F y (z' - y) := by
    have hvec : θ • (z' - z) = (1 - θ) • (x - y) + θ • (z' - y) := by dsimp [y]; module
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hfx := mul_le_mul_of_nonneg_left (hf_conv x hx y hy) (sub_nonneg.mpr hθ1)
  have hfu := mul_le_mul_of_nonneg_left (hf_conv u hu y hy) hθ0.le
  have hgx' : g x' ≤ (1 - θ) * g x + θ * g z' := by
    simpa only [smul_eq_mul] using hg.2 hx hz' (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
  have hopt_u := hopt u hu
  rw [ψ.three_point u z z'] at hopt_u
  have hopt_sc := mul_le_mul_of_nonneg_left hopt_u hθ0.le
  have hFy_z' : F y (z' - y) + F y (u - z') = F y (u - y) := by
    rw [← map_add, show (z' - y) + (u - z') = u - y by abel]
  have h1 : (1 - θ) * (f y + F y (x - y)) + θ * (f y + F y (z' - y)) =
      f y + F y (θ • (z' - z)) := by linarith [hlin_split]
  have h2 : θ * (f y + F y (z' - y) + F y (u - z')) = θ * (f y + F y (u - y)) := by
    rw [add_assoc, hFy_z']
  nlinarith [hsm, hquad, h1, h2, hfx, hfu, hgx', hopt_sc]

/-- **Non-Euclidean Bregman composite acceleration (`O(1 / (k + 2)^2)`, [auslender2006]).**
On an arbitrary real normed/Banach space `E`, if `f` is convex and `L`-smooth w.r.t. `‖·‖`, `g` is
convex on `s`, and `ψ : BregmanRegularizer E` is `σ`-strongly convex w.r.t. `‖·‖`, then the
Auslender–Teboulle / Tseng Bregman accelerated sequence with `θ k = 2 / (k + 2)` achieves
`G (x (N + 1)) - G u ≤ (4 * L / (σ * (N + 2)^2)) * ψ.divergence u (z 0)`. -/
@[main_result, cite auslender2006 "Improved interior gradient algorithm O(1/k^2) rate"
  (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := lastIterate)
    (rate := "O(L / (sigma * k^2)) Bregman acceleration")]
theorem mirrorDescent_bregman_objective_gap_le (ψ : BregmanRegularizer E)
    {f g : E → ℝ} {F : E → StrongDual ℝ E} {s : Set E} {L σ : ℝ}
    {x z : ℕ → E}
    (hf_conv : ∀ a ∈ s, ∀ b ∈ s, f b + F b (a - b) ≤ f a)
    (hf_smooth : ∀ a ∈ s, ∀ b ∈ s, f a ≤ f b + F b (a - b) + (L / 2) * ‖a - b‖ ^ 2)
    (hg : ConvexOn ℝ s g)
    (hψ_sc : ψ.CoercivePowerOn s (σ / 2) 2)
    (hL : 0 ≤ L) (hσ : 0 < σ)
    (hx_mem : ∀ k, x k ∈ s) (hz_mem : ∀ k, z k ∈ s)
    (hx_upd : ∀ k : ℕ,
      let θ := (2 : ℝ) / ((k : ℝ) + 2)
      x (k + 1) = (1 - θ) • x k + θ • z (k + 1))
    (hz_opt : ∀ k : ℕ,
      let θ := (2 : ℝ) / ((k : ℝ) + 2)
      ∀ w ∈ s, 0 ≤ F ((1 - θ) • x k + θ • z k) (w - z (k + 1)) +
        (L * θ / σ) * (ψ.gradient (z (k + 1)) - ψ.gradient (z k)) (w - z (k + 1)) +
        (g w - g (z (k + 1))))
    {u : E} (hu : u ∈ s) (hmin : IsMinOn (fun w ↦ f w + g w) s u) (N : ℕ) :
    (f (x (N + 1)) + g (x (N + 1))) - (f u + g u) ≤
      (4 * L / (σ * ((N : ℝ) + 2) ^ 2)) * ψ.divergence u (z 0) := by
  let G : E → ℝ := fun w ↦ f w + g w
  let θ : ℕ → ℝ := fun k ↦ (2 : ℝ) / ((k : ℝ) + 2)
  have hθ_pos (k : ℕ) : 0 < θ k := by dsimp [θ]; positivity
  have hθ_le1 (k : ℕ) : θ k ≤ 1 := by
    dsimp [θ]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hθ_dec (k : ℕ) : (1 - θ (k + 1)) / θ (k + 1) ^ 2 ≤ 1 / θ k ^ 2 := by
    dsimp [θ]
    push_cast
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk3 : (0 : ℝ) < (k : ℝ) + 1 + 2 := by positivity
    have hlhs : (1 - 2 / ((k : ℝ) + 1 + 2)) / (2 / ((k : ℝ) + 1 + 2)) ^ 2 =
        ((k : ℝ) + 1) * ((k : ℝ) + 3) / 4 := by
      field_simp [hk3.ne']; ring
    have hrhs : 1 / (2 / ((k : ℝ) + 2)) ^ 2 = ((k : ℝ) + 2) ^ 2 / 4 := by
      field_simp [hk2.ne']; ring
    rw [hlhs, hrhs]
    nlinarith
  have hstep (k : ℕ) :
      (G (x (k + 1)) - G u) / θ k ^ 2 + (L / σ) * ψ.divergence u (z (k + 1)) ≤
        ((1 - θ k) / θ k ^ 2) * (G (x k) - G u) + (L / σ) * ψ.divergence u (z k) := by
    have h1 := bregmanAccelerated_one_step_le ψ hf_conv hf_smooth hg hψ_sc hL hσ
      (hθ_pos k) (hθ_le1 k) le_rfl (hx_mem k) (hz_mem k) (hz_mem (k + 1)) hu (hz_opt k)
    rw [← hx_upd k] at h1
    have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_pos_of_pos (hθ_pos k)).le)
    have hL_eq : (θ k ^ 2)⁻¹ * (f (x (k + 1)) + g (x (k + 1)) - (f u + g u) +
          θ k * (L * θ k / σ) * ψ.divergence u (z (k + 1))) =
        (G (x (k + 1)) - G u) / θ k ^ 2 + (L / σ) * ψ.divergence u (z (k + 1)) := by
      dsimp [G]; field_simp [(hθ_pos k).ne', hσ.ne']
    have hR_eq : (θ k ^ 2)⁻¹ * ((1 - θ k) * (f (x k) + g (x k) - (f u + g u)) +
          θ k * (L * θ k / σ) * ψ.divergence u (z k)) =
        ((1 - θ k) / θ k ^ 2) * (G (x k) - G u) + (L / σ) * ψ.divergence u (z k) := by
      dsimp [G]; field_simp [(hθ_pos k).ne', hσ.ne']
    linarith [hdiv, hL_eq, hR_eq]
  have htel : ∀ M : ℕ,
      (G (x (M + 1)) - G u) / θ M ^ 2 + (L / σ) * ψ.divergence u (z (M + 1)) ≤
        (L / σ) * ψ.divergence u (z 0) := by
    intro M
    induction M with
    | zero =>
      have h0 := hstep 0
      have hθ0 : θ 0 = 1 := by simp [θ]
      rw [hθ0] at h0 ⊢
      linarith
    | succ m ih =>
      have hm := hstep (m + 1)
      have hgap : 0 ≤ G (x (m + 1)) - G u := sub_nonneg.mpr (hmin (hx_mem (m + 1)))
      have hle : ((1 - θ (m + 1)) / θ (m + 1) ^ 2) * (G (x (m + 1)) - G u) ≤
          (G (x (m + 1)) - G u) / θ m ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hθ_dec m) hgap
        simpa only [one_div_mul_eq_div] using this
      linarith
  have hN := htel N
  have hD_nn : 0 ≤ (L / σ) * ψ.divergence u (z (N + 1)) :=
    mul_nonneg (div_nonneg hL hσ.le) (ψ.divergence_nonneg u (z (N + 1)))
  have hbound : (G (x (N + 1)) - G u) / θ N ^ 2 ≤ (L / σ) * ψ.divergence u (z 0) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg (θ N))
  rw [div_mul_cancel₀ _ (sq_pos_of_pos (hθ_pos N)).ne'] at hmul
  have heq : (L / σ) * ψ.divergence u (z 0) * θ N ^ 2 =
      (4 * L / (σ * ((N : ℝ) + 2) ^ 2)) * ψ.divergence u (z 0) := by
    dsimp [θ]; field_simp [hσ.ne']; ring
  linarith

/-- **Relative-smooth Bregman composite acceleration under triangle scaling ([lu2018]).**
On an arbitrary real normed/Banach space `E`, if `f` is convex and `L`-relatively smooth w.r.t.
`ψ` (`f a ≤ f b + F b (a - b) + L * D(a, b)`) and `ψ` satisfies the triangle scaling property with
constant `c ≥ 0` and exponent `γ ∈ [1, 2]`, then the Bregman accelerated sequence with
`θ k = γ / (k + γ)` achieves
`G (x (N + 1)) - G u ≤ c * L * (γ / (N + γ)) ^ γ * ψ.divergence u (z 0)`.
When `γ = 2`, this yields an `O(1 / (N + 2)^2)` rate for relatively smooth objectives. -/
@[main_result, cite lu2018 "Relatively smooth Bregman acceleration under triangle scaling"
  (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := lastIterate)
    (rate := "O(c * L / k^gamma) relative-smooth Bregman acceleration")]
theorem mirrorDescent_relative_smooth_gap_le (ψ : BregmanRegularizer E)
    {f g : E → ℝ} {F : E → StrongDual ℝ E} {s : Set E} {L c γ : ℝ}
    {x z : ℕ → E}
    (hf_conv : ∀ a ∈ s, ∀ b ∈ s, f b + F b (a - b) ≤ f a)
    (hf_rel : ∀ a ∈ s, ∀ b ∈ s, f a ≤ f b + F b (a - b) + L * ψ.divergence a b)
    (hg : ConvexOn ℝ s g)
    (hψ_ts : ψ.HasTriangleScalingOn s c γ)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2)
    (hx_mem : ∀ k, x k ∈ s) (hz_mem : ∀ k, z k ∈ s)
    (hx_upd : ∀ k : ℕ,
      let θ := γ / ((k : ℝ) + γ)
      x (k + 1) = (1 - θ) • x k + θ • z (k + 1))
    (hz_opt : ∀ k : ℕ,
      let θ := γ / ((k : ℝ) + γ)
      ∀ w ∈ s, 0 ≤ F ((1 - θ) • x k + θ • z k) (w - z (k + 1)) +
        (c * L * θ ^ (γ - 1)) * (ψ.gradient (z (k + 1)) - ψ.gradient (z k)) (w - z (k + 1)) +
        (g w - g (z (k + 1))))
    {u : E} (hu : u ∈ s) (hmin : IsMinOn (fun w ↦ f w + g w) s u) (N : ℕ) :
    (f (x (N + 1)) + g (x (N + 1))) - (f u + g u) ≤
      c * L * (γ / ((N : ℝ) + γ)) ^ γ * ψ.divergence u (z 0) := by
  let G : E → ℝ := fun w ↦ f w + g w
  let θ : ℕ → ℝ := fun k ↦ γ / ((k : ℝ) + γ)
  have hγ_pos : 0 < γ := by linarith
  have hθ_pos (k : ℕ) : 0 < θ k := by dsimp [θ]; positivity
  have hθ_le1 (k : ℕ) : θ k ≤ 1 := by
    dsimp [θ]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hθ_dec (k : ℕ) : (1 - θ (k + 1)) / θ (k + 1) ^ γ ≤ 1 / θ k ^ γ := by
    dsimp [θ]
    push_cast
    set a : ℝ := (k : ℝ) + γ
    have ha : 0 < a := by positivity
    have ha1 : 0 < a + 1 := by positivity
    have hpow_ne : ∀ t : ℝ, 0 < t → (γ / t) ^ γ ≠ 0 := fun t ht ↦
      (Real.rpow_pos_of_pos (div_pos hγ_pos ht) γ).ne'
    have h1m : 1 - γ / (a + 1) = ((k : ℝ) + 1) / (a + 1) := by
      field_simp [ha1.ne']
      dsimp [a]; ring
    rw [show (k : ℝ) + 1 + γ = a + 1 by dsimp [a]; ring]
    rw [h1m]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (div_pos hγ_pos ha1) γ)
      (Real.rpow_pos_of_pos (div_pos hγ_pos ha) γ)]
    rw [one_mul]
    have hdiv_rpow (t : ℝ) (ht : 0 < t) : (γ / t) ^ γ = γ ^ γ / t ^ γ :=
      Real.div_rpow hγ_pos.le ht.le γ
    rw [hdiv_rpow a ha, hdiv_rpow (a + 1) ha1]
    have hγp : 0 < γ ^ γ := Real.rpow_pos_of_pos hγ_pos γ
    have hkey : ((k : ℝ) + 1) * (a + 1) ^ (γ - 1) ≤ a ^ γ := by
      have hratio : (1 + a⁻¹) ^ (γ - 1) ≤ 1 + (γ - 1) * a⁻¹ := by
        have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ γ - 1 by linarith)
          (show 0 ≤ 1 - (γ - 1) by linarith) (show 0 ≤ 1 + a⁻¹ by positivity) zero_le_one
          (by ring)
        simp only [Real.one_rpow, mul_one] at h
        linarith
      have hmul1 : (a + 1) ^ (γ - 1) = a ^ (γ - 1) * (1 + a⁻¹) ^ (γ - 1) := by
        rw [← Real.mul_rpow ha.le (by positivity)]
        congr 1; field_simp [ha.ne']
      have hpoly : ((k : ℝ) + 1) * (1 + (γ - 1) * a⁻¹) ≤ a := by
        have hka : (k : ℝ) + 1 = a - (γ - 1) := by dsimp [a]; ring
        rw [hka]
        have hsq : 0 ≤ (γ - 1) ^ 2 := sq_nonneg _
        have hmul_a : (a - (γ - 1)) * (a + (γ - 1)) ≤ a ^ 2 := by nlinarith
        have heq : (a - (γ - 1)) * (1 + (γ - 1) * a⁻¹) =
            (a - (γ - 1)) * (a + (γ - 1)) / a := by field_simp [ha.ne']
        rw [heq, div_le_iff₀ ha]
        nlinarith
      calc ((k : ℝ) + 1) * (a + 1) ^ (γ - 1)
          = a ^ (γ - 1) * (((k : ℝ) + 1) * (1 + a⁻¹) ^ (γ - 1)) := by rw [hmul1]; ring
        _ ≤ a ^ (γ - 1) * (((k : ℝ) + 1) * (1 + (γ - 1) * a⁻¹)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hratio (by positivity)) (Real.rpow_nonneg ha.le _)
        _ ≤ a ^ (γ - 1) * a := mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg ha.le _)
        _ = a ^ γ := by
            conv_rhs => rw [show γ = (γ - 1) + 1 by ring]
            rw [Real.rpow_add ha, Real.rpow_one]
    have hsplit : (a + 1) ^ γ = (a + 1) * (a + 1) ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
      rw [Real.rpow_add ha1, Real.rpow_one]
    have hpos_a : 0 < a ^ γ := Real.rpow_pos_of_pos ha γ
    have hpos_a1 : 0 < (a + 1) ^ γ := Real.rpow_pos_of_pos ha1 γ
    calc ((k : ℝ) + 1) / (a + 1) * (γ ^ γ / a ^ γ)
        = (γ ^ γ * (((k : ℝ) + 1) * (a + 1) ^ (γ - 1))) / (a ^ γ * (a + 1) ^ γ) := by
            rw [hsplit]; field_simp [ha1.ne', hpos_a.ne', hpos_a1.ne']
      _ ≤ (γ ^ γ * a ^ γ) / (a ^ γ * (a + 1) ^ γ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hγp.le) (by positivity)
      _ = γ ^ γ / (a + 1) ^ γ := by field_simp [hpos_a.ne', hpos_a1.ne']
  have hstep (k : ℕ) :
      (G (x (k + 1)) - G u) / θ k ^ γ + (c * L) * ψ.divergence u (z (k + 1)) ≤
        ((1 - θ k) / θ k ^ γ) * (G (x k) - G u) + (c * L) * ψ.divergence u (z k) := by
    let y := (1 - θ k) • x k + θ k • z k
    have hy : y ∈ s := hg.1 (hx_mem k) (hz_mem k) (sub_nonneg.mpr (hθ_le1 k)) (hθ_pos k).le
      (sub_add_cancel 1 (θ k))
    have hx' : x (k + 1) ∈ s := hx_mem (k + 1)
    have hrel := hf_rel (x (k + 1)) hx' y hy
    have hts := hψ_ts (hx_mem k) (hz_mem (k + 1)) (hz_mem k)
      ⟨(hθ_pos k).le, hθ_le1 k⟩
    rw [← hx_upd k] at hts
    have hL_ts := mul_le_mul_of_nonneg_left hts hL
    have hdiff : x (k + 1) - y = θ k • (z (k + 1) - z k) := by
      rw [hx_upd k]; dsimp [y]; module
    rw [hdiff] at hrel
    have hlin_split : F y (θ k • (z (k + 1) - z k)) =
        (1 - θ k) * F y (x k - y) + θ k * F y (z (k + 1) - y) := by
      have hvec : θ k • (z (k + 1) - z k) = (1 - θ k) • (x k - y) + θ k • (z (k + 1) - y) := by
        dsimp [y]; module
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hfx := mul_le_mul_of_nonneg_left (hf_conv (x k) (hx_mem k) y hy)
      (sub_nonneg.mpr (hθ_le1 k))
    have hfu := mul_le_mul_of_nonneg_left (hf_conv u hu y hy) (hθ_pos k).le
    have hgx' : g (x (k + 1)) ≤ (1 - θ k) * g (x k) + θ k * g (z (k + 1)) := by
      rw [hx_upd k]
      simpa only [smul_eq_mul] using
        hg.2 (hx_mem k) (hz_mem (k + 1)) (sub_nonneg.mpr (hθ_le1 k)) (hθ_pos k).le
          (sub_add_cancel 1 (θ k))
    have hopt_u := hz_opt k u hu
    rw [ψ.three_point u (z k) (z (k + 1))] at hopt_u
    have hopt_sc := mul_le_mul_of_nonneg_left hopt_u (hθ_pos k).le
    have hpow_mul : θ k * (c * L * θ k ^ (γ - 1)) = c * L * θ k ^ γ := by
      have : θ k * θ k ^ (γ - 1) = θ k ^ γ := by
        conv_rhs => rw [show γ = 1 + (γ - 1) by ring]
        rw [Real.rpow_add (hθ_pos k), Real.rpow_one]
      calc θ k * (c * L * θ k ^ (γ - 1)) = c * L * (θ k * θ k ^ (γ - 1)) := by ring
        _ = c * L * θ k ^ γ := by rw [this]
    have hFy_z' : F y (z (k + 1) - y) + F y (u - z (k + 1)) = F y (u - y) := by
      rw [← map_add, show (z (k + 1) - y) + (u - z (k + 1)) = u - y by abel]
    have hopt_sc' : 0 ≤ θ k * (F y (u - z (k + 1)) +
        c * L * θ k ^ (γ - 1) *
          (ψ.divergence u (z k) - ψ.divergence u (z (k + 1)) - ψ.divergence (z (k + 1)) (z k)) +
        (g u - g (z (k + 1)))) := by
      simpa only [mul_zero] using hopt_sc
    have h1 : (G (x (k + 1)) - G u) + (c * L * θ k ^ γ) * ψ.divergence u (z (k + 1)) ≤
        (1 - θ k) * (G (x k) - G u) + (c * L * θ k ^ γ) * ψ.divergence u (z k) := by
      dsimp [G]
      have hlin1 : (1 - θ k) * (f y + F y (x k - y)) + θ k * (f y + F y (z (k + 1) - y)) =
          f y + F y (θ k • (z (k + 1) - z k)) := by linarith [hlin_split]
      have hlin2 : θ k * (f y + F y (z (k + 1) - y) + F y (u - z (k + 1))) =
          θ k * (f y + F y (u - y)) := by rw [add_assoc, hFy_z']
      have hpow_d : θ k * (c * L * θ k ^ (γ - 1) *
            (ψ.divergence u (z k) - ψ.divergence u (z (k + 1)) - ψ.divergence (z (k + 1)) (z k))) =
          c * L * θ k ^ γ *
            (ψ.divergence u (z k) - ψ.divergence u (z (k + 1)) -
              ψ.divergence (z (k + 1)) (z k)) := by
        rw [← mul_assoc, hpow_mul]
      have hts_eq : L * (c * θ k ^ γ * ψ.divergence (z (k + 1)) (z k)) =
          c * L * θ k ^ γ * ψ.divergence (z (k + 1)) (z k) := by ring
      nlinarith [hrel, hL_ts, hts_eq, hlin1, hlin2, hfx, hfu, hgx', hopt_sc', hpow_d]
    have hθp : 0 < θ k ^ γ := Real.rpow_pos_of_pos (hθ_pos k) γ
    have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθp.le)
    have hL_eq : (θ k ^ γ)⁻¹ * ((G (x (k + 1)) - G u) +
          (c * L * θ k ^ γ) * ψ.divergence u (z (k + 1))) =
        (G (x (k + 1)) - G u) / θ k ^ γ + (c * L) * ψ.divergence u (z (k + 1)) := by
      field_simp [hθp.ne']
    have hR_eq : (θ k ^ γ)⁻¹ * ((1 - θ k) * (G (x k) - G u) +
          (c * L * θ k ^ γ) * ψ.divergence u (z k)) =
        ((1 - θ k) / θ k ^ γ) * (G (x k) - G u) + (c * L) * ψ.divergence u (z k) := by
      field_simp [hθp.ne']
    linarith [hdiv, hL_eq, hR_eq]
  have htel : ∀ M : ℕ,
      (G (x (M + 1)) - G u) / θ M ^ γ + (c * L) * ψ.divergence u (z (M + 1)) ≤
        (c * L) * ψ.divergence u (z 0) := by
    intro M
    induction M with
    | zero =>
      have h0 := hstep 0
      have hθ0 : θ 0 = 1 := by simp [θ, div_self hγ_pos.ne']
      rw [hθ0, Real.one_rpow] at h0 ⊢
      linarith
    | succ m ih =>
      have hm := hstep (m + 1)
      have hgap : 0 ≤ G (x (m + 1)) - G u := sub_nonneg.mpr (hmin (hx_mem (m + 1)))
      have hle : ((1 - θ (m + 1)) / θ (m + 1) ^ γ) * (G (x (m + 1)) - G u) ≤
          (G (x (m + 1)) - G u) / θ m ^ γ := by
        have := mul_le_mul_of_nonneg_right (hθ_dec m) hgap
        simpa only [one_div_mul_eq_div] using this
      linarith
  have hN := htel N
  have hD_nn : 0 ≤ (c * L) * ψ.divergence u (z (N + 1)) :=
    mul_nonneg (mul_nonneg hc hL) (ψ.divergence_nonneg u (z (N + 1)))
  have hbound : (G (x (N + 1)) - G u) / θ N ^ γ ≤ (c * L) * ψ.divergence u (z 0) := by linarith
  have hθp : 0 < θ N ^ γ := Real.rpow_pos_of_pos (hθ_pos N) γ
  have hmul := mul_le_mul_of_nonneg_right hbound hθp.le
  rw [div_mul_cancel₀ _ hθp.ne'] at hmul
  linarith

end BregmanAcceleration

end OptimizationDynamics
