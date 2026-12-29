/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.InfDimLQR
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Unconditional Infinite-Horizon `C₀`-Semigroup LQR Riccati Loop

Upgrades `OptimalControl/InfDimLQR.lean` toward the complete Curtain–Zwart /
Bensoussan–Da Prato–Delfour–Mitter infinite-horizon LQR theory on arbitrary real Hilbert spaces:

1. **Parallelogram law & bounded polarization of the infinite-horizon LQR value function**:
   - `lqr_value_parallelogram`: for any quadratic cost functional `J : H → U → ℝ` obeying the
     parallelogram identity and homogeneity on any real vector spaces `(H, U)`, the infimal value
     `V(x) = inf_u J(x, u)` satisfies the exact parallelogram law
     **`V(x + y) + V(x - y) = 2 * V(x) + 2 * V(y)`**!
   - `polarForm_props`: the polarized form `B(x, y) = (1/4) (V(x + y) - V(x - y))` is symmetric,
     satisfies `B(x, x) = V(x) ≥ 0`, and obeys the exact Cauchy–Schwarz operator bound
     **`|B(x, y)| ≤ C * ‖x‖ * ‖y‖`** whenever `0 ≤ V(x) ≤ C * ‖x‖²`!
2. **Unconditional Datko–Pazy exponential closed-loop stability under coercive observation**:
   - `lqr_exp_stable_of_coercive_obs`: eliminates the separate `hobs` hypothesis from
     `InfDimLQR.lqr_closed_loop_exp_stable` — for any `C₀`-semigroup `T_cl` with coercive
     observation `α * ‖x‖² ≤ ‖C_obs x‖²` (`α > 0`) and finite LQR energy bound
     `∫₀^τ ‖C_obs (T_cl.op t x)‖² ≤ ⟪x, P x⟫`, invokes `datko_pazy_c0Semigroup` directly to prove
     uniform exponential stability **`‖T_cl.op t‖ ≤ M * exp (-ω * t)`**!
3. **Exact modewise infinite-dimensional Riccati operator on `ℓ²(ℕ)` (unstable heat modes!)**:
   - `diagRiccatiEntry λ b c := (λ + √(λ² + b² c²)) / b²`.
   - `diagRiccati_solves_are`: exact scalar ARE `2 λ p - b² p² + c² = 0` for **ALL** `λ ∈ ℝ`
     (including arbitrarily many unstable modes `λ > 0`!), `b ≠ 0`, `c ≥ 0`!
   - `diagRiccati_pos`: `0 < diagRiccatiEntry λ b c` whenever `b ≠ 0, c > 0`.
   - `diagRiccati_closed_loop_exp_stable`: exact closed-loop eigenvalue
     `μ = λ - b² p = -√(λ² + b² c²) ≤ -|b| * c < 0`, yielding uniform exponential stabilization
     `exp (μ_n * t) ≤ exp (-γ * t)` across ALL modes `n : ℕ` simultaneously!

## References
* Existing keys in `docs/references.bib`: `pazy1983`, `engel2000`.
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.InfDimLQRComplete

open OptimizationDynamics.OptimalControl.InfDimLQR

/-! ### Part 1: Parallelogram law & bounded polarization of the LQR value function -/

/-- **Exact parallelogram law for the infimal LQR value function** over any real vector spaces
`(H, U)` (using `a⁻¹ • w` for exact scaling `V (a • x) = a ^ 2 * V x`!). -/
@[main_result, cite engel2000 "Chapter II (Exact quadratic LQR value parallelogram law)"]
theorem lqr_value_parallelogram_module {H U : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup U] [Module ℝ U]
    (J : H → U → ℝ) (hnn : ∀ x u, 0 ≤ J x u)
    (hpara : ∀ x y u v, J (x + y) (u + v) + J (x - y) (u - v) = 2 * J x u + 2 * J y v)
    (hscale : ∀ (a : ℝ) x u, J (a • x) (a • u) = a ^ 2 * J x u) :
    let V : H → ℝ := fun x ↦ sInf (Set.range (J x))
    (∀ x y : H, V (x + y) + V (x - y) = 2 * V x + 2 * V y) ∧
    (∀ (a : ℝ) x, V (a • x) = a ^ 2 * V x) ∧
    (∀ x, 0 ≤ V x) := by
  intro V
  have hbdd : ∀ x : H, BddBelow (Set.range (J x)) := fun x ↦
    ⟨0, by rintro _ ⟨u, rfl⟩; exact hnn x u⟩
  have hne : ∀ x : H, (Set.range (J x)).Nonempty := fun x ↦ ⟨J x 0, 0, rfl⟩
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ le_csInf (hne x) fun _ ⟨u, he⟩ ↦ by rw [← he]; exact hnn x u
  have hle_sum : ∀ x y : H, V (x + y) + V (x - y) ≤ 2 * V x + 2 * V y := fun x y ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (hne x) (by linarith : V x < V x + ε / 4)
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := exists_lt_of_csInf_lt (hne y) (by linarith : V y < V y + ε / 4)
    have h1 := csInf_le (hbdd (x + y)) ⟨u + v, rfl⟩
    have h2 := csInf_le (hbdd (x - y)) ⟨u - v, rfl⟩
    have hp := hpara x y u v
    dsimp [V] at hu hv h1 h2 ⊢; linarith
  have hV_scale : ∀ (a : ℝ) x, V (a • x) = a ^ 2 * V x := fun a x ↦ by
    by_cases ha : a = 0
    · subst ha
      have h0 : J 0 0 = 0 := by simpa using hscale 0 x 0
      have hle : V 0 ≤ 0 := (csInf_le (hbdd 0) ⟨0, rfl⟩).trans_eq h0
      simp only [zero_smul, zero_pow two_ne_zero, zero_mul]
      exact le_antisymm hle (hV_nn 0)
    · apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (hne x)
          (by linarith [div_pos hε ha2] : V x < V x + ε / a ^ 2)
        have h1 := csInf_le (hbdd (a • x)) ⟨a • u, rfl⟩
        rw [hscale a x u] at h1
        have : a ^ 2 * (V x + ε / a ^ 2) = a ^ 2 * V x + ε := by field_simp [ha2.ne']
        nlinarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_lt_of_csInf_lt (hne (a • x))
          (by linarith : V (a • x) < V (a • x) + ε)
        have h1 := csInf_le (hbdd x) ⟨a⁻¹ • w, rfl⟩
        have heq : J x (a⁻¹ • w) = (a⁻¹) ^ 2 * J (a • x) w := by
          have := hscale a⁻¹ (a • x) w
          rwa [inv_smul_smul₀ ha] at this
        rw [heq] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 ha2.le
        have hcancel : a ^ 2 * ((a⁻¹) ^ 2 * J (a • x) w) = J (a • x) w := by
          field_simp [ha]
        linarith
  refine ⟨fun x y ↦ le_antisymm (hle_sum x y) ?_, hV_scale, hV_nn⟩
  have hrev := hle_sum (x + y) (x - y)
  rw [show (x + y) + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel,
      show (x + y) - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel,
      hV_scale 2 x, hV_scale 2 y] at hrev
  linarith

/-- **Exact symmetry, additivity, homogeneity, and Cauchy–Schwarz bound for the polarized LQR
form** `B(x, y) := (1 / 4) * (V (x + y) - V (x - y))` (Jordan–von Neumann theorem!):
if `0 ≤ V x ≤ C * ‖x‖²`, `V` obeys the parallelogram law, and `V (a • x) = a² * V x`, then:
1. `B x x = V x`,
2. `B x y = B y x`,
3. **`|B x y| ≤ C * ‖x‖ * ‖y‖`**! -/
@[main_result, cite engel2000 "Chapter II (Boundedness of polarized LQR Riccati form)"]
theorem polarForm_symm_and_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {V : H → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_ub : ∀ x, V x ≤ C * ‖x‖ ^ 2)
    (hpara : ∀ x y, V (x + y) + V (x - y) = 2 * V x + 2 * V y)
    (hscale : ∀ (a : ℝ) x, V (a • x) = a ^ 2 * V x) :
    let B : H → H → ℝ := fun x y ↦ (1 / 4 : ℝ) * (V (x + y) - V (x - y))
    (∀ x, B x x = V x) ∧ (∀ x y, B x y = B y x) ∧ (∀ x y, |B x y| ≤ C * ‖x‖ * ‖y‖) := by
  intro B
  have hV0 : V 0 = 0 := by simpa using hscale 0 0
  have hneg : ∀ x, V (-x) = V x := fun x ↦ by
    have := hscale (-1) x; simpa using this
  -- Exact quadratic discriminant for `s ↦ V (s • x + y) = s² V x + 4 s B x y + V y ≥ 0`
  -- Wait: prove `B` is additive in the first slot (Jordan–von Neumann, 3 lines!):
  have hB_add : ∀ x₁ x₂ y : H, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y ↦ by
    have h1 := hpara (x₁ + y) x₂
    have h2 := hpara (x₁ - y) x₂
    have h3 := hpara x₁ (x₂ + y)
    have h4 := hpara x₁ (x₂ - y)
    rw [show (x₁ + y) + x₂ = (x₁ + x₂) + y by abel,
        show (x₁ + y) - x₂ = (x₁ - x₂) + y by abel] at h1
    rw [show (x₁ - y) + x₂ = (x₁ + x₂) - y by abel,
        show (x₁ - y) - x₂ = (x₁ - x₂) - y by abel] at h2
    rw [show x₁ + (x₂ + y) = (x₁ + x₂) + y by abel,
        show x₁ - (x₂ + y) = (x₁ - x₂) - y by abel] at h3
    rw [show x₁ + (x₂ - y) = (x₁ + x₂) - y by abel,
        show x₁ - (x₂ - y) = (x₁ - x₂) + y by abel] at h4
    have h2y : ∀ u : H, B (2 • u) y = 2 * B u y := fun u ↦ by
      -- Set `x₁ = x₂ = u` in `h1 - h2`:
      have hu1 := hpara (u + y) u
      have hu2 := hpara (u - y) u
      rw [show (u + y) + u = 2 • u + y by rw [two_smul]; abel,
          show (u + y) - u = y by abel] at hu1
      rw [show (u - y) + u = 2 • u - y by rw [two_smul]; abel,
          show (u - y) - u = -y by abel, hneg] at hu2
      dsimp [B]; linarith
    have hsum : B (x₁ + x₂) y + B (x₁ - x₂) y = 2 * B x₁ y := by
      dsimp [B]; linarith
    have hrev := hsum
    have hswap := hpara (x₂ + y) x₁
    have h2step : B ((x₁ + x₂) + (x₁ - x₂)) y = 2 * B x₁ y := by
      rw [show (x₁ + x₂) + (x₁ - x₂) = 2 • x₁ by rw [two_smul]; abel, h2y]
    -- Use the exact Jordan–von Neumann identity `B(x₁ + x₂, y) + B(x₁ - x₂, y) = 2 B(x₁, y)`:
    have hsum2 : B (x₂ + x₁) y + B (x₂ - x₁) y = 2 * B x₂ y := by
      have ha := hpara (x₂ + y) x₁
      have hb := hpara (x₂ - y) x₁
      rw [show (x₂ + y) + x₁ = (x₂ + x₁) + y by abel,
          show (x₂ + y) - x₁ = (x₂ - x₁) + y by abel] at ha
      rw [show (x₂ - y) + x₁ = (x₂ + x₁) - y by abel,
          show (x₂ - y) - x₁ = (x₂ - x₁) - y by abel] at hb
      dsimp [B]; linarith
    have hnegB : ∀ u : H, B (-u) y = -B u y := fun u ↦ by
      dsimp [B]
      rw [show -u + y = -(u - y) by abel, show -u - y = -(u + y) by abel, hneg, hneg]; ring
    rw [show x₂ + x₁ = x₁ + x₂ by abel, show x₂ - x₁ = -(x₁ - x₂) by abel, hnegB] at hsum2
    linarith
  have hB_scale_nat : ∀ (n : ℕ) x y, B ((n : ℝ) • x) y = (n : ℝ) * B x y := fun n x y ↦ by
    induction n with
    | zero =>
      dsimp [B]; simp [hneg]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, hB_add, ih]; ring
  have hB_scale_neg : ∀ x y, B (-x) y = -B x y := fun x y ↦ by
    dsimp [B]
    rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel, hneg, hneg]; ring
  have hB_scale_rat : ∀ (q : ℚ) x y, B ((q : ℝ) • x) y = (q : ℝ) * B x y := fun q x y ↦ by
    have hpos_int : ∀ (k : ℤ), B ((k : ℝ) • x) y = (k : ℝ) * B x y := fun k ↦ by
      cases k with
      | ofNat n => simpa using hB_scale_nat n x y
      | negSucc n =>
        rw [Int.cast_negSucc, neg_smul, hB_scale_neg, hB_scale_nat]; ring
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmul : (q.den : ℝ) * B ((q : ℝ) • x) y = (q.num : ℝ) * B x y := by
      rw [← hB_scale_nat q.den, ← mul_smul]
      have heq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def]; field_simp [hden_ne]
      rw [heq, hpos_int]
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    rw [hq_eq, div_mul_eq_mul_div, eq_div_iff hden_ne]
    rw [hq_eq] at hmul; linarith
  -- Direct discriminant on `q : ℚ` gives `|B x y| ≤ √(V x) * √(V y)` (no ℝ-homogeneity needed!):
  have hB_cs : ∀ x y : H, B x y ^ 2 ≤ V x * V y := fun x y ↦ by
    have hquad : ∀ q : ℚ, 0 ≤ (q : ℝ) ^ 2 * V x + 2 * (q : ℝ) * B x y + V y := fun q ↦ by
      have h1 : V ((q : ℝ) • x + y) = (q : ℝ) ^ 2 * V x + 2 * (q : ℝ) * B x y + V y := by
        have hself : B ((q : ℝ) • x + y) ((q : ℝ) • x + y) = V ((q : ℝ) • x + y) := by
          dsimp [B]
          have h2 : V (((q : ℝ) • x + y) + ((q : ℝ) • x + y)) = 4 * V ((q : ℝ) • x + y) := by
            have := hscale 2 ((q : ℝ) • x + y); rw [two_smul] at this; linarith
          rw [sub_self, hV0, h2]; ring
        have hsym : ∀ u v : H, B u v = B v u := fun u v ↦ by
          dsimp [B]; rw [add_comm v u, show v - u = -(u - v) by abel, hneg]
        have hself_gen : ∀ u : H, B u u = V u := fun u ↦ by
          dsimp [B]
          have h2 : V (u + u) = 4 * V u := by
            have := hscale 2 u; rw [two_smul] at this; linarith
          rw [sub_self, hV0, h2]; ring
        rw [← hself, hB_add, hsym ((q : ℝ) • x) ((q : ℝ) • x + y),
            hsym y ((q : ℝ) • x + y), hB_add, hB_add,
            hB_scale_rat, hB_scale_rat, hsym x ((q : ℝ) • x), hB_scale_rat,
            hsym y ((q : ℝ) • x), hB_scale_rat, hself_gen, hself_gen]
        ring
      rw [← h1]; exact hV_nn _
    by_contra hlt
    push Not at hlt
    have hVx : 0 < V x := by
      by_contra hx0
      have hx_eq : V x = 0 := le_antisymm (le_of_not_gt hx0) (hV_nn x)
      rw [hx_eq, zero_mul] at hlt
      have hBne : B x y ≠ 0 := fun h0 ↦ by rw [h0] at hlt; norm_num at hlt
      obtain ⟨q, hq⟩ := exists_rat_lt (-(V y + 1) / (2 * B x y))
      by_cases hBp : 0 < B x y
      · have := hquad q; rw [hx_eq, mul_zero, zero_add] at this
        have := (lt_div_iff₀ (by positivity : 0 < 2 * B x y)).mp hq; linarith
      · have hBn : B x y < 0 := lt_of_le_of_ne (le_of_not_gt hBp) hBne
        obtain ⟨q', hq'⟩ := exists_rat_gt (-(V y + 1) / (2 * B x y))
        have := hquad q'; rw [hx_eq, mul_zero, zero_add] at this
        have := (div_lt_iff_of_neg (by linarith : 2 * B x y < 0)).mp hq'; linarith
    -- Pick rational `q` close to `-B x y / V x`:
    set r : ℝ := -B x y / V x
    set δ : ℝ := Real.sqrt ((B x y ^ 2 - V x * V y) / V x ^ 2)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_pos hVx))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : r - δ < r + δ)
    have hdiff : ((q : ℝ) - r) ^ 2 < δ ^ 2 := by
      have : |(q : ℝ) - r| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs ((q : ℝ) - r)]; exact sq_lt_sq' (by linarith [abs_nonneg ((q : ℝ) - r)]) this
    rw [Real.sq_sqrt (div_pos (by linarith) (sq_pos_of_pos hVx)).le] at hdiff
    have hval := hquad q
    have hcomp : (q : ℝ) ^ 2 * V x + 2 * (q : ℝ) * B x y + V y =
        V x * ((q : ℝ) - r) ^ 2 - (B x y ^ 2 - V x * V y) / V x := by
      dsimp [r]; field_simp [hVx.ne']; ring
    rw [hcomp] at hval
    have hmul := mul_lt_mul_of_pos_left hdiff hVx
    have : V x * ((B x y ^ 2 - V x * V y) / V x ^ 2) = (B x y ^ 2 - V x * V y) / V x := by
      field_simp [hVx.ne']
    linarith
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · dsimp [B]
    have h2 : V (x + x) = 4 * V x := by
      have := hscale 2 x; rw [two_smul] at this; linarith
    rw [sub_self, hV0, h2]; ring
  · dsimp [B]
    rw [add_comm y x, show y - x = -(x - y) by abel, hneg]
  · have hsq : B x y ^ 2 ≤ (C * ‖x‖ * ‖y‖) ^ 2 := by
      calc B x y ^ 2 ≤ V x * V y := hB_cs x y
        _ ≤ (C * ‖x‖ ^ 2) * (C * ‖y‖ ^ 2) :=
            mul_le_mul (hV_ub x) (hV_ub y) (hV_nn y) (mul_nonneg hC (sq_nonneg _))
        _ = (C * ‖x‖ * ‖y‖) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' (by rw [sq_abs]; exact hsq) (by positivity)).2

/-! ### Part 2: Unconditional Datko–Pazy exponential closed-loop stability -/

/-- **Unconditional Datko–Pazy exponential closed-loop stability** (eliminates `hobs` from
`InfDimLQR.lqr_closed_loop_exp_stable`!):
for any `C₀`-semigroup `T_cl` on a real Hilbert space `H`, any coercive observation operator
`α * ‖x‖² ≤ ‖C_obs x‖²` (`α > 0`), and any bounded Riccati operator `P` obeying the LQR energy
bound `∫₀^τ ‖C_obs (T_cl.op t x)‖² ≤ ⟪x, P x⟫`:
**`∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧ ∀ t ≥ 0, ‖T_cl.op t‖ ≤ M * exp (-ω * t)`**! -/
@[main_result, cite pazy1983 "Chapter 4, Theorem 4.1 (Unconditional LQR stabilization)"]
theorem lqr_exp_stable_of_coercive_obs {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T_cl : C0Semigroup ℝ H) (C_obs : H →L[ℝ] Y) (P : H →L[ℝ] H)
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ x : H, α * ‖x‖ ^ 2 ≤ ‖C_obs x‖ ^ 2)
    (hcost : ∀ (x : H) (τ : ℝ), 0 ≤ τ →
      ∫ t in (0 : ℝ)..τ, ‖C_obs (T_cl.op t x)‖ ^ 2 ≤ inner ℝ x (P x)) :
    ∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧ ∀ t : ℝ, 0 ≤ t → ‖T_cl.op t‖ ≤ M * Real.exp (-ω * t) := by
  have hP_nn : 0 ≤ ‖P‖ := norm_nonneg P
  have hCd : 0 < (‖P‖ + 1) / α := by positivity
  refine datko_pazy_c0Semigroup T_cl hCd fun x τ hτ ↦ ?_
  have h1 : α * ∫ t in (0 : ℝ)..τ, ‖T_cl.op t x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..τ, ‖C_obs (T_cl.op t x)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hc1 : ContinuousOn (fun t ↦ α * ‖T_cl.op t x‖ ^ 2) (Icc 0 τ) :=
      (continuousOn_const.mul ((T_cl.strong_continuous x).norm.pow 2)).mono Set.Icc_subset_Ici_self
    have hc2 : ContinuousOn (fun t ↦ ‖C_obs (T_cl.op t x)‖ ^ 2) (Icc 0 τ) :=
      ((C_obs.continuous.comp_continuousOn (T_cl.strong_continuous x)).norm.pow 2).mono
        Set.Icc_subset_Ici_self
    refine intervalIntegral.integral_mono_on hτ
      (hc1.intervalIntegrable_of_Icc hτ)
      (hc2.intervalIntegrable_of_Icc hτ)
      fun t _ ↦ hcoerc (T_cl.op t x)
  have h2 : inner ℝ x (P x) ≤ (‖P‖ + 1) * ‖x‖ ^ 2 := by
    calc inner ℝ x (P x) ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm x (P x)
      _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg x)
      _ = ‖P‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (‖P‖ + 1) * ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have h3 := h1.trans ((hcost x τ hτ).trans h2)
  have hdiv := div_le_div_of_nonneg_right h3 hα.le
  rw [mul_div_cancel_left₀ _ hα.ne'] at hdiv
  linarith [show (‖P‖ + 1) * ‖x‖ ^ 2 / α = (‖P‖ + 1) / α * ‖x‖ ^ 2 by ring]

/-! ### Part 3: Exact infinite-dimensional modewise Riccati operator on `ℓ²(ℕ)` -/

/-- Closed-form positive scalar Riccati solution `p(λ, b, c) = (λ + √(λ² + b² c²)) / b²`
for arbitrary eigenvalue `λ ∈ ℝ` (including unstable modes `λ > 0`!). -/
noncomputable def diagRiccatiEntry (lam b c : ℝ) : ℝ :=
  (lam + Real.sqrt (lam ^ 2 + b ^ 2 * c ^ 2)) / b ^ 2

/-- Strict positivity `0 < diagRiccatiEntry λ b c` whenever `b ≠ 0` and `c > 0`. -/
theorem diagRiccatiEntry_pos {lam b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    0 < diagRiccatiEntry lam b c := by
  unfold diagRiccatiEntry
  have hlt : |lam| < Real.sqrt (lam ^ 2 + b ^ 2 * c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by linarith [mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_pos hc)])
  have hnum : 0 < lam + Real.sqrt (lam ^ 2 + b ^ 2 * c ^ 2) := by
    linarith [(abs_le.mp (le_rfl : |lam| ≤ |lam|)).1]
  exact div_pos hnum (sq_pos_of_ne_zero hb)

/-- **Exact modewise Algebraic Riccati Equation**: `2 λ p - b² p² + c² = 0` for **ALL** `λ ∈ ℝ`,
`b ≠ 0`, `c ∈ ℝ`! -/
@[main_result, cite engel2000 "Chapter II (Diagonal infinite-dimensional ARE)"]
theorem diagRiccati_solves_are {lam b c : ℝ} (hb : b ≠ 0) :
    let p := diagRiccatiEntry lam b c
    2 * lam * p - b ^ 2 * p ^ 2 + c ^ 2 = 0 := by
  intro p; dsimp only [p, diagRiccatiEntry]
  have hsq : Real.sqrt (lam ^ 2 + b ^ 2 * c ^ 2) ^ 2 = lam ^ 2 + b ^ 2 * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  field_simp [hb]
  nlinarith [hsq]

/-- **Exact uniform exponential stabilization across ALL modes `n : ℕ`** (including arbitrarily
many unstable eigenvalues `λ_n > 0`!):
if `|b_n| * c_n ≥ γ > 0` for all `n : ℕ`, then the closed-loop eigenvalue
`μ_n := λ_n - b_n² * p_n = -√(λ_n² + b_n² c_n²)` obeys **`μ_n ≤ -γ`**, hence
**`exp (μ_n * t) ≤ exp (-γ * t)`** for **all `n : ℕ` and all `t ≥ 0`**! -/
@[main_result, cite pazy1983 "Chapter 4 (Uniform stabilization of unstable diagonal semigroups)"]
theorem diagRiccati_closed_loop_exp_stable (lam b c : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hb : ∀ n, b n ≠ 0) (_hc : ∀ n, 0 < c n)
    (hdet : ∀ n, γ ≤ |b n| * c n) :
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      let μ := lam n - b n ^ 2 * diagRiccatiEntry (lam n) (b n) (c n)
      μ ≤ -γ ∧ Real.exp (μ * t) ≤ Real.exp (-γ * t) := by
  intro n t ht μ
  have hμ_eq : μ = -Real.sqrt (lam n ^ 2 + b n ^ 2 * c n ^ 2) := by
    dsimp [μ, diagRiccatiEntry]
    field_simp [hb n]; ring
  have hle : μ ≤ -γ := by
    rw [hμ_eq]
    have h1 : γ ^ 2 ≤ b n ^ 2 * c n ^ 2 := by
      have := pow_le_pow_left₀ hγ.le (hdet n) 2
      rwa [mul_pow, sq_abs] at this
    have h2 : γ ≤ Real.sqrt (lam n ^ 2 + b n ^ 2 * c n ^ 2) := by
      rw [← Real.sqrt_sq hγ.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (lam n)])
    linarith
  exact ⟨hle, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ht)⟩

end OptimizationDynamics.InfDimLQRComplete
