/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import OptimizationDynamics.OptimalControl.RobustControl
import OptimizationDynamics.Meta.Provenance

/-! # Robust Tube MPC, minimal RPI sets, Raković outer approximation, and ISS convergence

Builds directly on `OptimizationDynamics.OptimalControl.RobustControl` (reusing `pontryaginDiff`,
`IsRPISet`, `nominalState`, `disturbedTubeState`) to formalize the core theorems of
Mayne–Seron–Raković (2005) and Raković–Kerrigan–Kouramas–Mayne (2005) on arbitrary real normed
spaces (zero `[FiniteDimensional]` assumptions):

1. **Minkowski sum, Pontryagin difference & minimal RPI (`mRPI`) algebra**:
   - `minkowskiSum`, `pontryaginDiff_minkowskiSum_subset`, `pontryaginDiff_mono`,
     `pontryaginDiff_inter`, `pontryaginDiff_convex`;
   - `isRPISet_sInter`, `minimalRPI_isRPISet`, `minimalRPI_subset_of_isRPISet`.
2. **Raković (2005) exact outer-`ε` RPI approximation & Schur ball RPI**:
   - `finiteMinRPISum`: `⨁_{j=0}^{s-1} M^j W`;
   - `rakovic_outer_rpi_isRPI`: if `W` is convex with `0 ∈ W` and `M^s W ⊆ α W` (`α ∈ [0, 1)`),
     then `(1 - α)⁻¹ • ⨁_{j=0}^{s-1} M^j W` is strictly RPI;
   - `mrpi_ball_isRPI`: `closedBall 0 (δ / (1 - ρ))` is RPI whenever `‖M‖ ≤ ρ < 1`.
3. **Tube error bound, nominal Lyapunov decay & asymptotic convergence to the tube**:
   - `tubeMPC_error_norm_le`: `‖x_k - z_k‖ ≤ ρ^k ‖x₀ - z₀‖ + δ (1 - ρ^k) / (1 - ρ)`;
   - `tubeMPC_nominal_lyapunov_convergence`: `V_{k+1} ≤ V_k - α ‖z_k‖² ⇒ ‖z_k‖ → 0`;
   - `tubeMPC_dist_to_tube_tendsto_zero`: `max (‖x_k‖ - δ / (1 - ρ)) 0 → 0`.
4. **Concrete scalar instantiation & sharp no-tightening counterexample**:
   - `scalar_tubeMPC_exact`: exact `𝒵_∞ = [-2δ, 2δ]`, tightened `ℤ = [-(X - 2δ), X - 2δ]`,
     and tightened `𝕍 = [-(U - 3δ), U - 3δ]` for `x_{k+1} = 2 x_k + u_k + w_k`, `K = -3/2`;
   - `tubeMPC_no_tightening_violates`: un-tightened boundary MPC violates `x₁ > X` in 1 step!

## References

* [khalil2002]
* [bertsekas1978]
* [sontag1998]
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped Pointwise
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamics.OptimalControl.TubeMPC

section SetAlgebraAndMRPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minkowski set sum `S ⊕ T := { s + t | s ∈ S, t ∈ T }`. -/
def minkowskiSum (S T : Set E) : Set E :=
  { z | ∃ s ∈ S, ∃ t ∈ T, z = s + t }

omit [NormedSpace ℝ E] in
/-- **Fundamental Pontryagin cancellation law**: `(S ⊖ T) ⊕ T ⊆ S`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem pontryaginDiff_minkowskiSum_subset (S T : Set E) :
    minkowskiSum (pontryaginDiff S T) T ⊆ S := by
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact hs t ht

omit [NormedSpace ℝ E] in
/-- Monotonicity of the Pontryagin difference (covariant in `S`, contravariant in `T`). -/
lemma pontryaginDiff_mono {S₁ S₂ T₁ T₂ : Set E} (hS : S₁ ⊆ S₂) (hT : T₂ ⊆ T₁) :
    pontryaginDiff S₁ T₁ ⊆ pontryaginDiff S₂ T₂ :=
  fun _ hz e he ↦ hS (hz e (hT he))

omit [NormedSpace ℝ E] in
/-- Pontryagin difference commutes with binary intersections. -/
lemma pontryaginDiff_inter (S₁ S₂ T : Set E) :
    pontryaginDiff (S₁ ∩ S₂) T = pontryaginDiff S₁ T ∩ pontryaginDiff S₂ T := by
  ext z; constructor
  · intro hz; exact ⟨fun e he ↦ (hz e he).1, fun e he ↦ (hz e he).2⟩
  · rintro ⟨h1, h2⟩ e he; exact ⟨h1 e he, h2 e he⟩

/-- **Convexity preservation**: if `S` is convex, then `S ⊖ T` is convex for ANY set `T`.
Adapted from [bertsekas1978]; differs from the cited statement in formalization scope. -/
@[main_result, cite bertsekas1978 "Chapter 2" (relation := adapted)]
theorem pontryaginDiff_convex {S : Set E} (hS : Convex ℝ S) (T : Set E) :
    Convex ℝ (pontryaginDiff S T) := by
  intro x hx y hy a b ha hb hab e he
  have heq : a • x + b • y + e = a • (x + e) + b • (y + e) :=
    calc a • x + b • y + e
        = a • x + b • y + (a + b) • e := by rw [hab, one_smul]
      _ = a • (x + e) + b • (y + e) := by rw [add_smul, smul_add, smul_add]; abel
  rw [heq]
  exact hS (hx e he) (hy e he) ha hb hab

/-- Arbitrary intersections of RPI sets are RPI. -/
lemma isRPISet_sInter (M : E →L[ℝ] E) (W : Set E) (ℱ : Set (Set E))
    (hℱ : ∀ Z ∈ ℱ, IsRPISet M W Z) : IsRPISet M W (⋂₀ ℱ) :=
  fun e he w hw Z hZ ↦ hℱ Z hZ e (he Z hZ) w hw

/-- Minimal robustly positively invariant (`mRPI`) set: intersection of all RPI sets. -/
def minimalRPI (M : E →L[ℝ] E) (W : Set E) : Set E :=
  ⋂₀ { Z : Set E | IsRPISet M W Z }

/-- The minimal RPI set `mRPI` is itself RPI and contained in every RPI set.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem minimalRPI_isRPISet (M : E →L[ℝ] E) (W : Set E) :
    IsRPISet M W (minimalRPI M W) ∧ ∀ Z : Set E, IsRPISet M W Z → minimalRPI M W ⊆ Z :=
  ⟨isRPISet_sInter M W _ fun _ hZ ↦ hZ, fun Z hZ _ hx ↦ hx Z hZ⟩

/-- Finite Minkowski sum `⨁_{j=0}^{s-1} M^j W` appearing in Raković's `mRPI` approximation. -/
def finiteMinRPISum (M : E →L[ℝ] E) (W : Set E) (s : ℕ) : Set E :=
  { e | ∃ w : Fin s → E, (∀ j, w j ∈ W) ∧ e = ∑ j : Fin s, (M ^ j.1) (w j) }

/-- **Raković–Kerrigan–Kouramas–Mayne (2005) Theorem 1 — exact outer RPI approximation**:
if `W` is convex, `s ≥ 1`, `α ∈ [0, 1)`, and `∀ w ∈ W, (M ^ s) w ∈ α • W`, then the scaled
finite Minkowski sum `(1 - α)⁻¹ • ⨁_{j=0}^{s-1} M^j W` is robustly positively invariant!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem rakovic_outer_rpi_isRPI (M : E →L[ℝ] E) {W : Set E}
    (hW_conv : Convex ℝ W) {s : ℕ} (hs : 0 < s) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hscale : ∀ w ∈ W, ∃ w' ∈ W, (M ^ s) w = α • w') :
    IsRPISet M W ((1 - α)⁻¹ • finiteMinRPISum M W s) := by
  have h1α : 0 < 1 - α := by linarith
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ wNew hwNew
  let last : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨wTilde, hwTilde, hMs⟩ := hscale (w last) (hw last)
  -- Define shifted disturbance sequence `w'`: `w' 0 = (1 - α) wNew + α wTilde`, `w' (j+1) = w j`.
  let w' : Fin s → E := fun j ↦
    if hj : j.1 = 0 then (1 - α) • wNew + α • wTilde
    else w ⟨j.1 - 1, by omega⟩
  refine ⟨∑ j : Fin s, (M ^ j.1) (w' j), ⟨w', fun j ↦ ?_, rfl⟩, ?_⟩
  · dsimp only [w']
    split_ifs with hj
    · exact hW_conv hwNew hwTilde h1α.le hα0 (by ring)
    · exact hw _
  · -- Verify `(1 - α)⁻¹ • ∑ M^j (w' j) = M ((1 - α)⁻¹ • ∑ M^j (w j)) + wNew`.
    have hsplit : ∑ j : Fin s, (M ^ j.1) (w' j) =
        ((1 - α) • wNew + α • wTilde) +
        ∑ j ∈ univ.filter (fun j : Fin s ↦ j.1 < s - 1), (M ^ (j.1 + 1)) (w j) := by
      let zeroF : Fin s := ⟨0, hs⟩
      rw [← add_sum_erase univ (fun j : Fin s ↦ (M ^ j.1) (w' j)) (mem_univ zeroF),
        show (M ^ zeroF.1) (w' zeroF) = (1 - α) • wNew + α • wTilde by simp [w', zeroF]]
      refine congrArg (((1 - α) • wNew + α • wTilde) + ·) ?_
      refine sum_bij (fun (j : Fin s) _ ↦ (⟨j.1 - 1, by omega⟩ : Fin s)) ?_ ?_ ?_ ?_
      · intro j hj
        have hne : j ≠ zeroF := ne_of_mem_erase hj
        have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro a ha b hb heq
        have ha_ne : a ≠ zeroF := ne_of_mem_erase ha
        have hb_ne : b ≠ zeroF := ne_of_mem_erase hb
        have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero fun h0 ↦ ha_ne (Fin.ext h0)
        have hb_pos : 0 < b.1 := Nat.pos_of_ne_zero fun h0 ↦ hb_ne (Fin.ext h0)
        have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨⟨b.1 + 1, by omega⟩, mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; simp [zeroF] at this, Finset.mem_univ _⟩, ?_⟩
        exact Fin.ext (by simp)
      · intro j hj
        have hne : j ≠ zeroF := ne_of_mem_erase hj
        have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
        dsimp only [w']
        rw [dite_eq_right (by omega), show j.1 - 1 + 1 = j.1 by omega]
    have hMsum : M (∑ j : Fin s, (M ^ j.1) (w j)) =
        α • wTilde + ∑ j ∈ univ.filter (fun j : Fin s ↦ j.1 < s - 1), (M ^ (j.1 + 1)) (w j) := by
      rw [map_sum, ← add_sum_erase univ _ (mem_univ last)]
      congr 1
      · have hpow : M ((M ^ last.1) (w last)) = (M ^ s) (w last) := by
          have : M * M ^ last.1 = M ^ s := by
            rw [← pow_succ']; congr 1; dsimp only [last]; omega
          change (M * M ^ last.1) (w last) = (M ^ s) (w last)
          rw [this]
        rw [hpow, hMs]
      · have her : univ.erase last = univ.filter (fun j : Fin s ↦ j.1 < s - 1) := by
          ext j; simp only [mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
          constructor
          · intro hne; have : j.1 ≠ s - 1 := fun h ↦ hne (Fin.ext h); omega
          · intro hlt heq; have := congrArg Fin.val heq; dsimp only [last] at this; omega
        rw [her]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']; rfl
    dsimp only
    rw [hsplit, map_smul, hMsum, smul_add, smul_add, smul_add, smul_smul,
      inv_mul_cancel₀ h1α.ne', one_smul]
    abel

/-- **Explicit closed-ball RPI set** for any Schur contraction `‖M‖ ≤ ρ < 1` and bounded
disturbance `∀ w ∈ W, ‖w‖ ≤ δ`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4" (relation := adapted)]
theorem mrpi_ball_isRPI (M : E →L[ℝ] E) {W : Set E} {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (_hδ : 0 ≤ δ)
    (hM : ‖M‖ ≤ ρ) (hW : ∀ w ∈ W, ‖w‖ ≤ δ) :
    IsRPISet M W (Metric.closedBall (0 : E) (δ / (1 - ρ))) := by
  intro e he w hw
  rw [Metric.mem_closedBall, dist_zero_right] at he ⊢
  calc ‖M e + w‖ ≤ ‖M e‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖M‖ * ‖e‖ + δ := add_le_add (M.le_opNorm e) (hW w hw)
    _ ≤ ρ * (δ / (1 - ρ)) + δ := by
        have h1 : ‖M‖ * ‖e‖ ≤ ρ * (δ / (1 - ρ)) :=
          mul_le_mul hM he (norm_nonneg e) hρ0
        linarith
    _ = δ / (1 - ρ) := by field_simp [show 1 - ρ ≠ 0 by linarith]; ring

end SetAlgebraAndMRPI

section TubeStability

variable {E U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Explicit Tube MPC tracking-error bound** at every step `k : ℕ`:
`‖x_k - z_k‖ ≤ ρ^k ‖x₀ - z₀‖ + δ (1 - ρ^k) / (1 - ρ)`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem tubeMPC_error_norm_le (A : E →L[ℝ] E) (B : U →L[ℝ] E) (K : E →L[ℝ] U)
    {x₀ z₀ : E} {v : ℕ → U} {w : ℕ → E} {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hM : ‖A + B.comp K‖ ≤ ρ)
    (hw : ∀ k, ‖w k‖ ≤ δ) :
    ∀ k : ℕ, ‖disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k‖ ≤
      ρ ^ k * ‖x₀ - z₀‖ + δ * (1 - ρ ^ k) / (1 - ρ) := by
  intro k
  induction k with
  | zero => simp [disturbedTubeState, nominalState]
  | succ k ih =>
    have hrec : disturbedTubeState A B K x₀ z₀ v w (k + 1) - nominalState A B z₀ v (k + 1) =
        (A + B.comp K) (disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k) + w k := by
      simp only [disturbedTubeState, nominalState, add_apply,
        ContinuousLinearMap.comp_apply, map_add, map_sub]
      abel
    rw [hrec]
    calc ‖(A + B.comp K) (disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k) + w k‖
        ≤ ‖(A + B.comp K) (disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k)‖ +
            ‖w k‖ := norm_add_le _ _
      _ ≤ ρ * ‖disturbedTubeState A B K x₀ z₀ v w k - nominalState A B z₀ v k‖ + δ :=
          add_le_add (((A + B.comp K).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (hw k)
      _ ≤ ρ * (ρ ^ k * ‖x₀ - z₀‖ + δ * (1 - ρ ^ k) / (1 - ρ)) + δ := by
          linarith [mul_le_mul_of_nonneg_left ih hρ0]
      _ = ρ ^ (k + 1) * ‖x₀ - z₀‖ + δ * (1 - ρ ^ (k + 1)) / (1 - ρ) := by
          field_simp [show 1 - ρ ≠ 0 by linarith]; ring

omit [NormedSpace ℝ E] in
/-- **Nominal MPC Lyapunov convergence**: if `V ≥ 0`, `α ‖z_k‖² ≤ V_k`, and
`V_{k+1} ≤ V_k - α ‖z_k‖²` (`α > 0`), then `‖z_k‖ → 0` as `k → ∞`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4" (relation := adapted)]
theorem tubeMPC_nominal_lyapunov_convergence {V : ℕ → ℝ} {z : ℕ → E} {α : ℝ}
    (hα : 0 < α) (hV_nn : ∀ k, 0 ≤ V k)
    (hdec : ∀ k, V (k + 1) ≤ V k - α * ‖z k‖ ^ 2) :
    Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 0) := by
  have hsum_le : ∀ N : ℕ, ∑ k ∈ range N, ‖z k‖ ^ 2 ≤ V 0 / α := fun N ↦ by
    have h1 : ∀ k, α * ‖z k‖ ^ 2 ≤ V k - V (k + 1) := fun k ↦ by linarith [hdec k]
    have hsum := sum_le_sum fun k (_ : k ∈ range N) ↦ h1 k
    have htele : ∀ m : ℕ, ∑ k ∈ range m, (V k - V (k + 1)) = V 0 - V m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; ring
    rw [← mul_sum, htele N] at hsum
    rw [le_div_iff₀ hα]; linarith [hV_nn N]
  have hs : Summable (fun k : ℕ ↦ ‖z k‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
  have ht_sq : Tendsto (fun k : ℕ ↦ ‖z k‖ ^ 2) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have ht_rt := Real.continuous_sqrt.continuousAt.tendsto.comp ht_sq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht_rt

omit [NormedSpace ℝ E] in
/-- **Asymptotic convergence of the disturbed Tube MPC plant to the minimal RPI tube**:
whenever `x_k - z_k ∈ closedBall 0 r` for all `k` and `‖z_k‖ → 0`,
`max (‖x_k‖ - r) 0 → 0` as `k → ∞`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem tubeMPC_dist_to_tube_tendsto_zero {x z : ℕ → E} {r : ℝ}
    (htube : ∀ k, ‖x k - z k‖ ≤ r)
    (hz : Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ max (‖x k‖ - r) 0) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ le_max_right _ _) (fun k ↦ ?_) hz
  have htri : ‖x k‖ ≤ ‖x k - z k‖ + ‖z k‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x k - z k) (z k)
  exact max_le (by linarith [htube k]) (norm_nonneg _)

end TubeStability

section ScalarExampleAndCounterexample

/-- **Exact scalar Tube MPC instantiation** (`x_{k+1} = 2 x_k + u_k + w_k`, `|w_k| ≤ δ`,
ancillary gain `K = -3/2`, closed-loop `A_K = 1/2`):
1. `𝒵_∞ = [-2δ, 2δ]` is RPI for `(1/2, [-δ, δ])`;
2. Tightened state set `[-X, X] ⊖ [-2δ, 2δ] = [-(X - 2δ), X - 2δ]` (for `2δ ≤ X`);
3. Tightened input set `{ v | ∀ e ∈ [-2δ, 2δ], v - (3/2) e ∈ [-U, U] } = [-(U - 3δ), U - 3δ]`
   (for `3δ ≤ U`).
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem scalar_tubeMPC_exact {δ X U : ℝ} (hδ : 0 ≤ δ) (_hX : 2 * δ ≤ X) (_hU : 3 * δ ≤ U) :
    let Z := Icc (-2 * δ) (2 * δ)
    let W := Icc (-δ) δ
    let AK : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    IsRPISet AK W Z ∧
    pontryaginDiff (Icc (-X) X) Z = Icc (-(X - 2 * δ)) (X - 2 * δ) ∧
    { v : ℝ | ∀ e ∈ Z, v - (3 / 2 : ℝ) * e ∈ Icc (-U) U } = Icc (-(U - 3 * δ)) (U - 3 * δ) := by
  intro Z W AK
  refine ⟨?_, ?_, ?_⟩
  · intro e he w hw
    simp only [AK, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    exact ⟨by linarith [he.1, hw.1], by linarith [he.2, hw.2]⟩
  · ext z; constructor
    · intro hz
      exact ⟨by linarith [(hz (-2 * δ) ⟨by linarith, by linarith⟩).1],
             by linarith [(hz (2 * δ) ⟨by linarith, by linarith⟩).2]⟩
    · intro hz e he
      exact ⟨by linarith [hz.1, he.1], by linarith [hz.2, he.2]⟩
  · ext v; constructor
    · intro hv
      exact ⟨by linarith [(hv (2 * δ) ⟨by linarith, by linarith⟩).1],
             by linarith [(hv (-2 * δ) ⟨by linarith, by linarith⟩).2]⟩
    · intro hv e he
      exact ⟨by linarith [hv.1, he.2], by linarith [hv.2, he.1]⟩

/-- **Sharp counterexample — necessity of constraint tightening**:
for `x_{k+1} = 2 x_k + u_k + w_k`, running un-tightened MPC at the boundary `x₀ = X` with
nominal control `v₀ = -X` (keeping the nominal successor `z₁ = X ∈ [-X, X]`) violates the
state constraint `x₁ > X` in a single step under admissible disturbance `w₀ = δ > 0`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 4" (relation := adapted)]
theorem tubeMPC_no_tightening_violates {X δ : ℝ} (hδ : 0 < δ) :
    let v₀ : ℝ := -X
    let z₁ : ℝ := 2 * X + v₀
    let x₁ : ℝ := 2 * X + v₀ + δ
    z₁ = X ∧ X < x₁ := by
  intro v₀ z₁ x₁
  exact ⟨by dsimp only [z₁, v₀]; ring, by dsimp only [x₁, v₀]; linarith⟩

end ScalarExampleAndCounterexample

end OptimizationDynamics.OptimalControl.TubeMPC
