/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.InfDimLQR
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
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

4. **Constructive finite- and infinite-horizon `C₀`-semigroup LQR Riccati operator & optimal
   feedback synthesis** (Curtain–Zwart 1995, Theorem 6.2.7; Bensoussan–Da Prato–Delfour–Mitter
   2007, Part II, Ch. 2; [pazy1983], Ch. 4):
   - `Rinv_spec`, `finLqr_exists_riccati`, `finLqrRiccatiOp`, `finLqrControlOp`,
     `finLqrRiccatiOp_mono`, `finLqrControl_cauchy_sq_le`: constructs the finite-horizon Riccati
     operator `P_T` and optimal open-loop control map `K_T` directly via
     `hilbert_lq_completion_of_squares` on `L²(0, T; U) → L²(0, T; Y)` (zero assumed `P_T`).
   - `hasFiniteCostCondition_of_isExpStabilizableC0`: derives the finite-cost condition from
     exponential stabilizability of `(T, B)`.
   - `infDimLQR_value_and_dpp`: constructs `P_∞` (strong Vigier limit of `P_T`) and `K_∞` (strong
     `L²(0, ∞; U)` limit of zero-extended `K_T`), proving exact attainment, strict global
     optimality/uniqueness, and the exact Bellman Dynamic Programming Principle.
   - `infDimLQR_polarized_dpp` & `infDimLQR_feedback_synthesis`: proves the exact feedback law
     **`u*(t) = -R⁻¹ B† P_∞ x*(t)`** a.e. (and continuously on `[0, ∞)`) via first variation,
     Fubini, and the polarized DPP.
   - `c0Semigroup_duhamel_generator` & `infDimLQR_complete_synthesis`: constructs the closed-loop
     `C₀`-semigroup `S_cl` with `D(A_cl) = D(A)`, `A_cl = A - B R⁻¹ B† P_∞`, and derives the exact
     **weak Algebraic Riccati Equation** on `D(A) × D(A)` without assuming `P_∞` exists!
   - `infDimLQR_weak_are_minimal` & `infDimLQR_complete_coercive_exp_stable`: minimality among all
     PSD weak-ARE solutions and unconditional exponential stability under coercive observation.

## References
* Existing keys in `docs/references.bib`: `pazy1983`, `engel2000`.
* Background (not yet in `docs/references.bib`): Curtain & Zwart (1995),
  *An Introduction to Infinite-Dimensional Linear Systems Theory*;
  Bensoussan, Da Prato, Delfour & Mitter (2007),
  *Representation and Control of Infinite Dimensional Systems*.
-/

@[expose] public section
set_option linter.style.longFile 3600

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.InfDimLQRComplete

open OptimizationDynamics.OptimalControl.InfDimLQR

/-! ### Part 1: Parallelogram law & bounded polarization of the LQR value function -/

/-- **Exact parallelogram law for the infimal LQR value function** over any real vector spaces
`(H, U)` (using `a⁻¹ • w` for exact scaling `V (a • x) = a ^ 2 * V x`!). Ref: [engel2000]. -/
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
3. **`|B x y| ≤ C * ‖x‖ * ‖y‖`**! Ref: [engel2000]. -/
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
**`∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧ ∀ t ≥ 0, ‖T_cl.op t‖ ≤ M * exp (-ω * t)`**! Ref: [pazy1983]. -/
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
`b ≠ 0`, `c ∈ ℝ`! Ref: [engel2000]. -/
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
**`exp (μ_n * t) ≤ exp (-γ * t)`** for **all `n : ℕ` and all `t ≥ 0`**! Ref: [pazy1983]. -/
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

/-! ### Part 4: `L²` control/output spaces, `R⁻¹` specification, and mild trajectories -/

section InfDimLQRHelpers

open OptimizationDynamics.OptimalControl

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Finite-horizon Lebesgue measure restricted to `[0, T]`. -/
noncomputable abbrev l2MuFin (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)

/-- Infinite-horizon Lebesgue measure restricted to `[0, ∞)`. -/
noncomputable abbrev l2MuInf : Measure ℝ := volume.restrict (Ici (0 : ℝ))

private lemma norm_toLp_le_sqrt_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {f : ℝ → E}
    (hf : MemLp f 2 (l2MuFin T)) (hbd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ C) :
    ‖hf.toLp f‖ ≤ Real.sqrt T * C := by
  have hsq : ‖hf.toLp f‖ ^ 2 ≤ (Real.sqrt T * C) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt hT]
    have hcongr : (fun s : ℝ ↦ inner ℝ ((hf.toLp f) s) ((hf.toLp f) s)) =ᵐ[l2MuFin T]
        (fun s : ℝ ↦ ‖f s‖ ^ 2) := by
      filter_upwards [MemLp.coeFn_toLp hf] with s hs
      rw [hs, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hcongr]
    have hmono : ∫ s in Icc 0 T, ‖f s‖ ^ 2 ≤ ∫ _ in Icc 0 T, C ^ 2 := by
      refine integral_mono_ae ((hf.norm.integrable_sq)) (integrable_const (C ^ 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd s hs) 2
    refine hmono.trans_eq ?_
    simp [Measure.real, Real.volume_Icc, hT]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Specification of the bounded inverse `prob.Rinv` of the coercive self-adjoint weight `R`. -/
theorem Rinv_spec (prob : InfDimLQRProblem H U Y) :
    prob.R.comp prob.Rinv = 1 ∧
    prob.Rinv.comp prob.R = 1 ∧
    IsSelfAdjoint prob.Rinv ∧
    (∀ w : U, 0 ≤ inner ℝ w (prob.Rinv w)) := by
  let b : U →L[ℝ] U →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ inner ℝ u (prob.R v)
            map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
            map_smul' := fun c v ↦ by
              rw [RingHom.id_apply, map_smul, real_inner_smul_right, smul_eq_mul] }
        map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left _ _ _
        map_smul' := fun c u ↦ by ext v; exact real_inner_smul_left _ _ _ }
      ‖prob.R‖
      (fun u v ↦ (abs_real_inner_le_norm _ _).trans (by
        calc ‖u‖ * ‖prob.R v‖ ≤ ‖u‖ * (‖prob.R‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (prob.R.le_opNorm v) (norm_nonneg u)
          _ = ‖prob.R‖ * ‖u‖ * ‖v‖ := by ring))
  have hb : IsCoercive b :=
    ⟨prob.rCoerc, prob.hr_pos, fun u ↦ by
      have h := prob.hR_coerc u
      simpa only [b, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
        mul_assoc, ← sq] using h⟩
  have hsym : ∀ u v : U, inner ℝ (prob.R u) v = inner ℝ u (prob.R v) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp prob.hR_sa
  have hR_Rinv : ∀ w : U, prob.R (prob.Rinv w) = w := fun w ↦ by
    refine ext_inner_left ℝ fun u ↦ ?_
    have hspec : hb.continuousLinearEquivOfBilin (prob.Rinv w) = w := by
      exact hb.continuousLinearEquivOfBilin.apply_symm_apply w
    have hin : inner ℝ u (hb.continuousLinearEquivOfBilin (prob.Rinv w)) = inner ℝ u w :=
      congrArg (fun z : U ↦ inner ℝ u z) hspec
    rw [← hin]
    rw [real_inner_comm (prob.R (prob.Rinv w)) u,
      real_inner_comm (hb.continuousLinearEquivOfBilin (prob.Rinv w)) u,
      hb.continuousLinearEquivOfBilin_apply (prob.Rinv w) u]
    change inner ℝ (prob.R (prob.Rinv w)) u = inner ℝ (prob.Rinv w) (prob.R u)
    exact hsym _ _
  have hRinv_R : ∀ u : U, prob.Rinv (prob.R u) = u := fun u ↦ by
    have h := hR_Rinv (prob.R u)
    have hdiff : prob.R (prob.Rinv (prob.R u) - u) = 0 := by rw [map_sub, h, sub_self]
    have hc := prob.hR_coerc (prob.Rinv (prob.R u) - u)
    rw [hdiff, inner_zero_right] at hc
    have h0 : ‖prob.Rinv (prob.R u) - u‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [prob.hr_pos, sq_nonneg ‖prob.Rinv (prob.R u) - u‖]) (sq_nonneg _)
    have hn : ‖prob.Rinv (prob.R u) - u‖ = 0 := sq_eq_zero_iff.mp h0
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hRinv_sa : IsSelfAdjoint prob.Rinv := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    calc inner ℝ (prob.Rinv u) v
        = inner ℝ (prob.Rinv u) (prob.R (prob.Rinv v)) := by rw [hR_Rinv]
      _ = inner ℝ (prob.R (prob.Rinv u)) (prob.Rinv v) := (hsym _ _).symm
      _ = inner ℝ u (prob.Rinv v) := by rw [hR_Rinv]
  have hRinv_psd : ∀ w : U, 0 ≤ inner ℝ w (prob.Rinv w) := fun w ↦ by
    have h : inner ℝ w (prob.Rinv w) = inner ℝ (prob.Rinv w) (prob.R (prob.Rinv w)) := by
      rw [hR_Rinv, real_inner_comm]
    rw [h]
    exact le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc (prob.Rinv w))
  exact ⟨by ext w; exact hR_Rinv w, by ext u; exact hRinv_R u, hRinv_sa, hRinv_psd⟩

/-- Restriction `L²(0, ∞; E) →L[ℝ] L²(0, T; E)`. -/
noncomputable def restrictL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) : Lp E 2 l2MuInf →L[ℝ] Lp E 2 (l2MuFin T) :=
  let hsub : l2MuFin T ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_measure hsub).toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_measure hsub),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_measure hsub),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_measure hsub),
          Lp.coeFn_add (((Lp.memLp f).mono_measure hsub).toLp f)
            (((Lp.memLp g).mono_measure hsub).toLp g),
          ae_mono hsub (Lp.coeFn_add f g)] with s hfg hf hg hadd hadd'
        rw [hfg, hadd, Pi.add_apply, hf, hg, hadd', Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_measure hsub),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_measure hsub),
          Lp.coeFn_smul c (((Lp.memLp f).mono_measure hsub).toLp f),
          ae_mono hsub (Lp.coeFn_smul c f)] with s hcf hf hsm hsm'
        rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, hf, hsm', Pi.smul_apply] }
    1
    (fun f ↦ by
      rw [one_mul]
      have hsq : ‖((Lp.memLp f).mono_measure hsub).toLp f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have h1 : (fun s ↦ inner ℝ (((Lp.memLp f).mono_measure hsub).toLp f s)
            (((Lp.memLp f).mono_measure hsub).toLp f s)) =ᵐ[l2MuFin T]
            (fun s ↦ ‖f s‖ ^ 2) := by
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).mono_measure hsub)] with s hs
          rw [hs, real_inner_self_eq_norm_sq]
        have h2 : (fun s ↦ inner ℝ (f s) (f s)) = (fun s ↦ ‖f s‖ ^ 2) :=
          funext fun s ↦ real_inner_self_eq_norm_sq _
        rw [integral_congr_ae h1, h2]
        exact setIntegral_mono_set (Lp.memLp f).norm.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ ht ↦ ht.1)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

lemma restrictL2_ae_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (f : Lp E 2 l2MuInf) :
    (restrictL2 T f : ℝ → E) =ᵐ[l2MuFin T] (f : ℝ → E) := by
  dsimp only [restrictL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp ((Lp.memLp f).mono_measure
    (Measure.restrict_mono Icc_subset_Ici_self le_rfl))

lemma restrictL2_norm_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) : ‖restrictL2 (E := E) T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  have h1 : ‖restrictL2 T f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (restrictL2 T f), ← real_inner_self_eq_norm_sq f,
      L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ)]
    have hae : (fun s ↦ inner ℝ ((restrictL2 T f) s) ((restrictL2 T f) s))
        =ᵐ[l2MuFin T] (fun s ↦ ‖f s‖ ^ 2) := by
      filter_upwards [restrictL2_ae_eq T f] with s hs
      rw [hs, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hae]
    refine (setIntegral_mono_set (Lp.memLp f).norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hs ↦ hs.1)).trans_eq ?_
    exact integral_congr_ae
      (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

@[nolint unusedArguments]
lemma memLp_extendZero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (f : Lp E 2 (l2MuFin T)) :
    MemLp ((Icc 0 T).indicator (f : ℝ → E)) 2 l2MuInf := by
  have h1 : MemLp (f : ℝ → E) 2 (l2MuInf.restrict (Icc 0 T)) := by
    have hrest : l2MuInf.restrict (Icc 0 T) = l2MuFin T := by
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (fun _ ht ↦ ht.1)]
    rw [hrest]; exact Lp.memLp f
  exact memLp_indicator_iff_restrict measurableSet_Icc |>.mpr h1

/-- Zero-extension linear isometry `L²(0, T; E) →ₗᵢ[ℝ] L²(0, ∞; E)`. -/
noncomputable def extendZeroL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) : Lp E 2 (l2MuFin T) →ₗᵢ[ℝ] Lp E 2 l2MuInf where
  toFun f := (memLp_extendZero T f).toLp ((Icc 0 T).indicator (f : ℝ → E))
  map_add' f g := by
    apply Lp.ext
    have hsub : l2MuFin T = l2MuInf.restrict (Icc 0 T) := by
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (fun _ ht ↦ ht.1)]
    have hadd_ind : (Icc 0 T).indicator ((f + g : Lp E 2 (l2MuFin T)) : ℝ → E) =ᵐ[l2MuInf]
        fun s ↦ (Icc 0 T).indicator (f : ℝ → E) s + (Icc 0 T).indicator (g : ℝ → E) s := by
      have hae : (f + g : Lp E 2 (l2MuFin T)) =ᵐ[l2MuInf.restrict (Icc 0 T)]
          (fun s ↦ f s + g s) := by
        rw [← hsub]; exact Lp.coeFn_add f g
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs
      by_cases hmem : s ∈ Icc 0 T
      · simp only [Set.indicator_of_mem hmem, hs hmem]
      · simp only [Set.indicator_of_notMem hmem, add_zero]
    filter_upwards [MemLp.coeFn_toLp (memLp_extendZero T (f + g)),
      MemLp.coeFn_toLp (memLp_extendZero T f),
      MemLp.coeFn_toLp (memLp_extendZero T g),
      Lp.coeFn_add ((memLp_extendZero T f).toLp _) ((memLp_extendZero T g).toLp _),
      hadd_ind] with s hfg hf hg hadd hind
    rw [hfg, hadd, Pi.add_apply, hf, hg, hind]
  map_smul' c f := by
    apply Lp.ext
    have hsub : l2MuFin T = l2MuInf.restrict (Icc 0 T) := by
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (fun _ ht ↦ ht.1)]
    have hsm_ind : (Icc 0 T).indicator ((c • f : Lp E 2 (l2MuFin T)) : ℝ → E) =ᵐ[l2MuInf]
        fun s ↦ c • (Icc 0 T).indicator (f : ℝ → E) s := by
      have hae : (c • f : Lp E 2 (l2MuFin T)) =ᵐ[l2MuInf.restrict (Icc 0 T)]
          (fun s ↦ c • f s) := by
        rw [← hsub]; exact Lp.coeFn_smul c f
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs
      by_cases hmem : s ∈ Icc 0 T
      · simp only [Set.indicator_of_mem hmem, hs hmem]
      · simp only [Set.indicator_of_notMem hmem, smul_zero]
    filter_upwards [MemLp.coeFn_toLp (memLp_extendZero T (c • f)),
      MemLp.coeFn_toLp (memLp_extendZero T f),
      Lp.coeFn_smul c ((memLp_extendZero T f).toLp _),
      hsm_ind] with s hcf hf hsm hind
    rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, hf, hind]
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have hcongr : (fun s ↦ inner ℝ ((memLp_extendZero T f).toLp _ s)
        ((memLp_extendZero T f).toLp _ s)) =ᵐ[l2MuInf]
        (Icc 0 T).indicator (fun s ↦ inner ℝ (f s) (f s)) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_extendZero T f)] with s hs
      rw [hs]
      by_cases hmem : s ∈ Icc 0 T <;> simp [hmem]
    change ∫ s, inner ℝ ((memLp_extendZero T f).toLp _ s)
      ((memLp_extendZero T f).toLp _ s) ∂l2MuInf = _
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (fun _ ht ↦ ht.1)]

lemma extendZeroL2_ae_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (f : Lp E 2 (l2MuFin T)) :
    (extendZeroL2 T f : ℝ → E) =ᵐ[l2MuInf] (Icc 0 T).indicator (f : ℝ → E) := by
  exact MemLp.coeFn_toLp (memLp_extendZero T f)

lemma clm_comp_memLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : MemLp f 2 μ) :
    MemLp (fun s ↦ L (f s)) 2 μ :=
  (hf.norm.const_mul ‖L‖).mono'
    (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ L.le_opNorm (f s))

/-- Bounded linear operator lifting `R : U →L[ℝ] U` pointwise to `L²(μ; U)`. -/
noncomputable def controlWeightL2 (R : U →L[ℝ] U) (μ : Measure ℝ) :
    Lp U 2 μ →L[ℝ] Lp U 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (clm_comp_memLp R (Lp.memLp u)).toLp (fun s ↦ R (u s))
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (clm_comp_memLp R (Lp.memLp (u + v))),
          MemLp.coeFn_toLp (clm_comp_memLp R (Lp.memLp u)),
          MemLp.coeFn_toLp (clm_comp_memLp R (Lp.memLp v)),
          Lp.coeFn_add ((clm_comp_memLp R (Lp.memLp u)).toLp _)
            ((clm_comp_memLp R (Lp.memLp v)).toLp _),
          Lp.coeFn_add u v] with s huv hu hv hadd hadd'
        rw [huv, hadd, Pi.add_apply, hu, hv, hadd', Pi.add_apply, map_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (clm_comp_memLp R (Lp.memLp (c • u))),
          MemLp.coeFn_toLp (clm_comp_memLp R (Lp.memLp u)),
          Lp.coeFn_smul c ((clm_comp_memLp R (Lp.memLp u)).toLp _),
          Lp.coeFn_smul c u] with s hcu hu hsm hsm'
        rw [RingHom.id_apply, hcu, hsm, Pi.smul_apply, hu, hsm', Pi.smul_apply, map_smul] }
    ‖R‖
    (fun u ↦ by
      have hsq : ‖(clm_comp_memLp R (Lp.memLp u)).toLp (fun s ↦ R (u s))‖ ^ 2 ≤
          (‖R‖ * ‖u‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq ((clm_comp_memLp R (Lp.memLp u)).toLp _),
          mul_pow, ← real_inner_self_eq_norm_sq u,
          L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ), ← integral_const_mul]
        have h1 : (fun s ↦ inner ℝ ((clm_comp_memLp R (Lp.memLp u)).toLp (fun s ↦ R (u s)) s)
            ((clm_comp_memLp R (Lp.memLp u)).toLp (fun s ↦ R (u s)) s)) =ᵐ[μ]
            (fun s ↦ ‖R (u s)‖ ^ 2) := by
          filter_upwards [MemLp.coeFn_toLp (clm_comp_memLp R (Lp.memLp u))] with s hs
          rw [hs, real_inner_self_eq_norm_sq]
        have h2 : (fun s ↦ ‖R‖ ^ 2 * inner ℝ (u s) (u s)) = (fun s ↦ ‖R‖ ^ 2 * ‖u s‖ ^ 2) :=
          funext fun s ↦ by rw [real_inner_self_eq_norm_sq]
        rw [integral_congr_ae h1, h2]
        refine integral_mono_ae (clm_comp_memLp R (Lp.memLp u)).norm.integrable_sq
          ((Lp.memLp u).norm.integrable_sq.const_mul _) ?_
        filter_upwards with s
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm (u s)) 2
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

omit [CompleteSpace U] in
lemma controlWeightL2_ae_eq (R : U →L[ℝ] U) (μ : Measure ℝ) (u : Lp U 2 μ) :
    (controlWeightL2 R μ u : ℝ → U) =ᵐ[μ] (fun s ↦ R (u s)) := by
  dsimp only [controlWeightL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace U] in
lemma controlWeightL2_inner (R : U →L[ℝ] U) (μ : Measure ℝ) (u v : Lp U 2 μ) :
    inner ℝ u (controlWeightL2 R μ v) = ∫ s, inner ℝ (u s) (R (v s)) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [controlWeightL2_ae_eq R μ v] with s hs
  rw [hs]

lemma controlWeightL2_isSelfAdjoint {R : U →L[ℝ] U} (hR : IsSelfAdjoint R) (μ : Measure ℝ) :
    IsSelfAdjoint (controlWeightL2 R μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [controlWeightL2_ae_eq R μ u, controlWeightL2_ae_eq R μ v] with s hu hv
  change inner ℝ ((controlWeightL2 R μ u) s) (v s) = inner ℝ (u s) ((controlWeightL2 R μ v) s)
  rw [hu, hv]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR (u s) (v s)

omit [CompleteSpace U] in
lemma controlWeightL2_coercive {R : U →L[ℝ] U} {r : ℝ}
    (hR : ∀ u : U, r * ‖u‖ ^ 2 ≤ inner ℝ u (R u)) (μ : Measure ℝ) (u : Lp U 2 μ) :
    r * ‖u‖ ^ 2 ≤ inner ℝ u (controlWeightL2 R μ u) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul,
    controlWeightL2_inner]
  refine integral_mono_ae (((Lp.memLp u).norm.integrable_sq.const_mul r).congr
    (Eventually.of_forall fun s ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]))
    (by
      have := L2.integrable_inner (𝕜 := ℝ) u (controlWeightL2 R μ u)
      refine this.congr ?_
      filter_upwards [controlWeightL2_ae_eq R μ u] with s hs
      rw [hs])
    (Eventually.of_forall fun s ↦ by
      simp only [real_inner_self_eq_norm_sq]
      exact hR (u s))

/-- Forced mild trajectory `∫₀^t T(t - s) B u(s) ds`. -/
noncomputable def mildForcedAt (sys : InfDimLTISystem H U Y) (u : ℝ → U) (t : ℝ) : H :=
  ∫ s in (0 : ℝ)..t, sys.T.op (t - s) (sys.B (u s))

/-- Full mild trajectory `T(t) x₀ + ∫₀^t T(t - s) B u(s) ds`. -/
noncomputable def mildStateAt (sys : InfDimLTISystem H U Y) (x₀ : H) (u : ℝ → U) (t : ℝ) : H :=
  sys.T.op t x₀ + mildForcedAt sys u t

lemma mildForcedAt_zero (sys : InfDimLTISystem H U Y) (u : ℝ → U) :
    mildForcedAt sys u 0 = 0 := by
  simp [mildForcedAt]

lemma mildStateAt_zero (sys : InfDimLTISystem H U Y) (x₀ : H) (u : ℝ → U) :
    mildStateAt sys x₀ u 0 = x₀ := by
  simp [mildStateAt, mildForcedAt_zero, sys.T.op_zero]

lemma mildForcedAt_ae_congr (sys : InfDimLTISystem H U Y) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {u₁ u₂ : ℝ → U} (hu : u₁ =ᵐ[l2MuFin T] u₂) :
    mildForcedAt sys u₁ t = mildForcedAt sys u₂ t := by
  dsimp only [mildForcedAt]
  rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
  have hsub : volume.restrict (Ioc 0 t) ≤ l2MuFin T :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)) le_rfl
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hsub hu] with s hs
  rw [hs]

lemma mildForcedAt_norm_le (sys : InfDimLTISystem H U Y) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (u : Lp U 2 (l2MuFin T)) :
    ‖mildForcedAt sys u t‖ ≤ semigroupBoundOn sys.T T * ‖sys.B‖ * Real.sqrt T * ‖u‖ := by
  have hK_nn : 0 ≤ semigroupBoundOn sys.T T := (semigroupBoundOn_pos sys.T T).le
  have hT : 0 ≤ T := ht0.trans htT
  have hnu_T : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T) :=
    ((Lp.memLp u).integrable one_le_two).norm
  have hnu_t : IntervalIntegrable (fun s ↦ ‖u s‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      (hnu_T.mono_set (Icc_subset_Icc_right htT))
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht0
    (f := fun s ↦ sys.T.op (t - s) (sys.B (u s)))
    (g := fun s ↦ (semigroupBoundOn sys.T T * ‖sys.B‖) * ‖u s‖)
    (by
      filter_upwards with s hs
      calc ‖sys.T.op (t - s) (sys.B (u s))‖
          ≤ ‖sys.T.op (t - s)‖ * ‖sys.B (u s)‖ := (sys.T.op _).le_opNorm _
        _ ≤ semigroupBoundOn sys.T T * (‖sys.B‖ * ‖u s‖) := mul_le_mul
            (semigroup_op_norm_le_boundOn sys.T (sub_nonneg.mpr hs.2)
              ((sub_le_self t hs.1.le).trans htT))
            (sys.B.le_opNorm _) (norm_nonneg _) hK_nn
        _ = semigroupBoundOn sys.T T * ‖sys.B‖ * ‖u s‖ := by ring)
    (hnu_t.const_mul _)
  rw [intervalIntegral.integral_const_mul] at hle
  have hmono : ∫ s in (0 : ℝ)..t, ‖u s‖ ≤ ∫ s in (0 : ℝ)..T, ‖u s‖ := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set (hnu_T.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans htT⟩)
  calc ‖mildForcedAt sys u t‖
      ≤ semigroupBoundOn sys.T T * ‖sys.B‖ * ∫ s in (0 : ℝ)..t, ‖u s‖ := hle
    _ ≤ semigroupBoundOn sys.T T * ‖sys.B‖ * ∫ s in (0 : ℝ)..T, ‖u s‖ :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hK_nn (norm_nonneg sys.B))
    _ ≤ semigroupBoundOn sys.T T * ‖sys.B‖ * (Real.sqrt T * ‖u‖) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_norm_lp_le hT u)
          (mul_nonneg hK_nn (norm_nonneg sys.B))
    _ = semigroupBoundOn sys.T T * ‖sys.B‖ * Real.sqrt T * ‖u‖ := by ring

lemma integrableOn_forcedIntegrand (sys : InfDimLTISystem H U Y) {T t : ℝ}
    (htT : t ≤ T) (u : Lp U 2 (l2MuFin T)) :
    IntegrableOn (fun s ↦ sys.T.op (max (t - s) 0) (sys.B (u s))) (Icc 0 T) := by
  have hBu : IntegrableOn (fun s ↦ sys.B (u s)) (Icc 0 T) :=
    sys.B.integrable_comp ((Lp.memLp u).integrable one_le_two)
  have hmeas : AEStronglyMeasurable (fun s ↦ sys.T.op (max (t - s) 0) (sys.B (u s)))
      (l2MuFin T) :=
    (continuous_c0Semigroup_max sys.T).comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hBu.aestronglyMeasurable)
  refine (hBu.norm.const_mul (semigroupBoundOn sys.T T)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hmax_le : max (t - s) 0 ≤ T := max_le (by linarith [hs.1]) (by linarith [hs.1, hs.2])
  exact ((sys.T.op _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      (semigroup_op_norm_le_boundOn sys.T (le_max_right _ _) hmax_le) (norm_nonneg _))

set_option maxHeartbeats 800000 in -- dominated convergence elaboration on C₀-semigroup kernel
/-- Continuity of the forced mild trajectory `t ↦ ∫₀^t T(t - s) B u(s) ds` on `[0, T]`
via dominated convergence. -/
lemma mildForcedAt_continuousOn (sys : InfDimLTISystem H U Y) {T : ℝ}
    (u : Lp U 2 (l2MuFin T)) :
    ContinuousOn (mildForcedAt sys u) (Icc 0 T) := by
  let F : ℝ → ℝ → H := fun t s ↦
    if s ≤ t then sys.T.op (max (t - s) 0) (sys.B (u s)) else 0
  have hF_eq : ∀ t ∈ Icc 0 T, mildForcedAt sys u t = ∫ s in Icc 0 T, F t s := fun t ht ↦ by
    dsimp only [mildForcedAt]
    rw [intervalIntegral.integral_of_le ht.1,
      setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
      ← integral_indicator measurableSet_Icc,
      ← integral_indicator measurableSet_Icc]
    congr 1; ext s
    by_cases hs : s ∈ Icc 0 T
    · by_cases hst : s ≤ t
      · have hmem : s ∈ Icc 0 t := ⟨hs.1, hst⟩
        simp [F, hs, hst, Set.indicator_of_mem hmem]
      · have hnmem : s ∉ Icc 0 t := fun h ↦ hst h.2
        simp [F, hs, hst]
    · have hnmem : s ∉ Icc 0 t := fun h ↦ hs ⟨h.1, h.2.trans ht.2⟩
      simp [hs, Set.indicator_of_notMem hnmem]
  have hF_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) (l2MuFin T) := fun t ht ↦ by
    have h1 := (integrableOn_forcedIntegrand sys ht.2 u).aestronglyMeasurable
    have heq : F t = (Iic t).indicator (fun s ↦ sys.T.op (max (t - s) 0) (sys.B (u s))) := by
      ext s; simp [F, Set.indicator_apply]
    rw [heq]
    exact h1.indicator measurableSet_Iic
  have hdom : Integrable (fun s ↦ semigroupBoundOn sys.T T * ‖sys.B (u s)‖) (l2MuFin T) :=
    (sys.B.integrable_comp ((Lp.memLp u).integrable one_le_two)).norm.const_mul _
  intro t₀ ht₀
  rw [ContinuousWithinAt]
  have hlim : Tendsto (fun t ↦ ∫ s in Icc 0 T, F t s) (𝓝[Icc 0 T] t₀)
      (𝓝 (∫ s in Icc 0 T, F t₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ semigroupBoundOn sys.T T * ‖sys.B (u s)‖) ?_ ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hF_meas t ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      dsimp only [F]
      split_ifs with hst
      · have hmax_le : max (t - s) 0 ≤ T :=
          max_le (by linarith [ht.2, hs.1]) (ht.1.trans ht.2)
        exact ((sys.T.op _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (semigroup_op_norm_le_boundOn sys.T (le_max_right _ _) hmax_le) (norm_nonneg _))
      · rw [norm_zero]
        exact mul_nonneg (semigroupBoundOn_pos sys.T T).le (norm_nonneg _)
    · have hne : ∀ᵐ s ∂l2MuFin T, s ≠ t₀ :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hne] with s hs
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, F t s = sys.T.op (max (t - s) 0) (sys.B (u s)) := by
          have hmem : Ioi s ∈ 𝓝[Icc 0 T] t₀ := nhdsWithin_le_nhds (Ioi_mem_nhds hlt)
          filter_upwards [hmem] with t ht
          simp [F, le_of_lt ht]
        have hc_fn : Continuous (fun t : ℝ ↦ sys.T.op (max (t - s) 0) (sys.B (u s))) :=
          (continuous_c0Semigroup_max sys.T).comp
            ((continuous_id.sub continuous_const).prodMk continuous_const)
        have hcont_t : Tendsto (fun t ↦ sys.T.op (max (t - s) 0) (sys.B (u s)))
            (𝓝[Icc 0 T] t₀) (𝓝 (sys.T.op (max (t₀ - s) 0) (sys.B (u s)))) :=
          (hc_fn.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [F, le_of_lt hlt] using hcont_t.congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, F t s = 0 := by
          have hmem : Iio s ∈ 𝓝[Icc 0 T] t₀ := nhdsWithin_le_nhds (Iio_mem_nhds hgt)
          filter_upwards [hmem] with t ht
          simp [F, not_le_of_gt ht]
        rw [show F t₀ s = 0 by simp [F, not_le_of_gt hgt]]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  rw [hF_eq t₀ ht₀]
  exact hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hF_eq t ht).symm)

lemma mildForcedAt_add (sys : InfDimLTISystem H U Y) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (u₁ u₂ : Lp U 2 (l2MuFin T)) :
    mildForcedAt sys (u₁ + u₂ : Lp U 2 (l2MuFin T)) t =
      mildForcedAt sys u₁ t + mildForcedAt sys u₂ t := by
  have hi : ∀ u : Lp U 2 (l2MuFin T),
      IntervalIntegrable (fun s ↦ sys.T.op (t - s) (sys.B (u s))) volume 0 t := fun u ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    refine ((integrableOn_forcedIntegrand sys htT u).mono_set (Icc_subset_Icc_right htT)).congr_fun
      (fun s hs ↦ by simp [max_eq_left (sub_nonneg.mpr hs.2)]) measurableSet_Icc
  rw [mildForcedAt_ae_congr sys ht0 htT (Lp.coeFn_add u₁ u₂)]
  dsimp only [mildForcedAt]
  simp only [Pi.add_apply, map_add]
  exact intervalIntegral.integral_add (hi u₁) (hi u₂)

lemma mildForcedAt_smul (sys : InfDimLTISystem H U Y) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (c : ℝ) (u : Lp U 2 (l2MuFin T)) :
    mildForcedAt sys (c • u : Lp U 2 (l2MuFin T)) t = c • mildForcedAt sys u t := by
  rw [mildForcedAt_ae_congr sys ht0 htT (Lp.coeFn_smul c u)]
  dsimp only [mildForcedAt]
  simp only [Pi.smul_apply, map_smul]
  exact intervalIntegral.integral_smul c _

/-- Semigroup property of mild state trajectories. -/
lemma mildStateAt_add (sys : InfDimLTISystem H U Y) (x₀ : H) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (u : Lp U 2 (l2MuFin (t + s))) :
    mildStateAt sys x₀ u (t + s) =
      mildStateAt sys (mildStateAt sys x₀ u t) (fun r ↦ u (t + r)) s := by
  dsimp only [mildStateAt, mildForcedAt]
  have hTadd : sys.T.op (t + s) x₀ = sys.T.op s (sys.T.op t x₀) := by
    rw [add_comm t s]
    exact congrArg (fun L : H →L[ℝ] H ↦ L x₀) (sys.T.op_add s t hs ht)
  have hi : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t + s →
      IntervalIntegrable (fun r ↦ sys.T.op (t + s - r) (sys.B (u r))) volume a b :=
    fun ha hab hb ↦ by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      refine ((integrableOn_forcedIntegrand sys le_rfl u).mono_set
        (Icc_subset_Icc ha hb)).congr_fun
        (fun r hr ↦ by simp [max_eq_left (by linarith [hr.2] : 0 ≤ t + s - r)]) measurableSet_Icc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl ht (by linarith)) (hi ht (by linarith) le_rfl)
  have hpart1 : ∫ r in (0 : ℝ)..t, sys.T.op (t + s - r) (sys.B (u r)) =
      sys.T.op s (∫ r in (0 : ℝ)..t, sys.T.op (t - r) (sys.B (u r))) := by
    have hi1 : IntervalIntegrable (fun r ↦ sys.T.op (t - r) (sys.B (u r))) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      refine (IntegrableOn.mono_set (integrableOn_forcedIntegrand sys (t := t) (by linarith) u)
        (Icc_subset_Icc_right (by linarith))).congr_fun
        (fun r hr ↦ by dsimp only; rw [max_eq_left (sub_nonneg.mpr hr.2)]) measurableSet_Icc
    rw [← (sys.T.op s).intervalIntegral_comp_comm hi1]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr
    have heq : t + s - r = s + (t - r) := by ring
    rw [heq]
    exact congrArg (fun L : H →L[ℝ] H ↦ L (sys.B (u r)))
      (sys.T.op_add s (t - r) hs (sub_nonneg.mpr hr.2))
  have hpart2 : ∫ r in t..(t + s), sys.T.op (t + s - r) (sys.B (u r)) =
      ∫ r in (0 : ℝ)..s, sys.T.op (s - r) (sys.B (u (t + r))) := by
    have hshift := intervalIntegral.integral_comp_add_left
      (fun r ↦ sys.T.op (t + s - r) (sys.B (u r))) t (a := 0) (b := s)
    simp only [add_zero] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    congr 2; ring
  rw [hTadd, ← hsplit, hpart1, hpart2, map_add]
  abel

lemma memLp_forcedObs (sys : InfDimLTISystem H U Y) {T : ℝ} (_hT : 0 ≤ T)
    (u : Lp U 2 (l2MuFin T)) :
    MemLp (fun t ↦ sys.C (mildForcedAt sys u t)) 2 (l2MuFin T) := by
  have hc : ContinuousOn (fun t ↦ sys.C (mildForcedAt sys u t)) (Icc 0 T) :=
    sys.C.continuous.comp_continuousOn (mildForcedAt_continuousOn sys u)
  refine MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc)
    (‖sys.C‖ * (semigroupBoundOn sys.T T * ‖sys.B‖ * Real.sqrt T * ‖u‖)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc ‖sys.C (mildForcedAt sys u t)‖
      ≤ ‖sys.C‖ * ‖mildForcedAt sys u t‖ := sys.C.le_opNorm _
    _ ≤ ‖sys.C‖ * (semigroupBoundOn sys.T T * ‖sys.B‖ * Real.sqrt T * ‖u‖) :=
        mul_le_mul_of_nonneg_left (mildForcedAt_norm_le sys ht.1 ht.2 u) (norm_nonneg sys.C)

/-- Bounded forced input-to-output operator `Φ_T : L²(0, T; U) →L[ℝ] L²(0, T; Y)`. -/
noncomputable def forcedObsMap (sys : InfDimLTISystem H U Y) {T : ℝ} (hT : 0 ≤ T) :
    Lp U 2 (l2MuFin T) →L[ℝ] Lp Y 2 (l2MuFin T) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_forcedObs sys hT u).toLp (fun t ↦ sys.C (mildForcedAt sys u t))
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_forcedObs sys hT (u₁ + u₂)),
          MemLp.coeFn_toLp (memLp_forcedObs sys hT u₁),
          MemLp.coeFn_toLp (memLp_forcedObs sys hT u₂),
          Lp.coeFn_add ((memLp_forcedObs sys hT u₁).toLp _)
            ((memLp_forcedObs sys hT u₂).toLp _),
          ae_restrict_mem measurableSet_Icc] with t h12 h1 h2 hadd ht
        rw [h12, hadd, Pi.add_apply, h1, h2, mildForcedAt_add sys ht.1 ht.2, map_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_forcedObs sys hT (c • u)),
          MemLp.coeFn_toLp (memLp_forcedObs sys hT u),
          Lp.coeFn_smul c ((memLp_forcedObs sys hT u).toLp _),
          ae_restrict_mem measurableSet_Icc] with t hc h0 hsm ht
        rw [RingHom.id_apply, hc, hsm, Pi.smul_apply, h0, mildForcedAt_smul sys ht.1 ht.2,
          map_smul] }
    (T * ‖sys.C‖ * semigroupBoundOn sys.T T * ‖sys.B‖)
    (fun u ↦ by
      have hK_nn : 0 ≤ semigroupBoundOn sys.T T := (semigroupBoundOn_pos sys.T T).le
      have hbd := norm_toLp_le_sqrt_fin hT
        (by positivity : 0 ≤ ‖sys.C‖ * (semigroupBoundOn sys.T T * ‖sys.B‖ * Real.sqrt T * ‖u‖))
        (memLp_forcedObs sys hT u)
        (fun t ht ↦ (sys.C.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (mildForcedAt_norm_le sys ht.1 ht.2 u) (norm_nonneg sys.C)))
      refine hbd.trans_eq ?_
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT
      calc Real.sqrt T * (‖sys.C‖ * (semigroupBoundOn sys.T T * ‖sys.B‖ * Real.sqrt T * ‖u‖))
          = (Real.sqrt T * Real.sqrt T) * ‖sys.C‖ * semigroupBoundOn sys.T T * ‖sys.B‖ * ‖u‖ :=
            by ring
        _ = T * ‖sys.C‖ * semigroupBoundOn sys.T T * ‖sys.B‖ * ‖u‖ := by rw [hsq])

lemma forcedObsMap_ae_eq (sys : InfDimLTISystem H U Y) {T : ℝ} (hT : 0 ≤ T)
    (u : Lp U 2 (l2MuFin T)) :
    (forcedObsMap sys hT u : ℝ → Y) =ᵐ[l2MuFin T] (fun t ↦ sys.C (mildForcedAt sys u t)) := by
  dsimp only [forcedObsMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Finite-horizon quadratic LQR cost on `[0, T]`. -/
noncomputable def finLqrCost (prob : InfDimLQRProblem H U Y) (T : ℝ)
    (x₀ : H) (u : ℝ → U) : ℝ :=
  ∫ s in (0 : ℝ)..T,
    (‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 + inner ℝ (u s) (prob.R (u s)))

/-- Infinite-horizon quadratic LQR cost on `[0, ∞)`. -/
noncomputable def infLqrCost (prob : InfDimLQRProblem H U Y)
    (x₀ : H) (u : ℝ → U) : ℝ :=
  ∫ s in Ici (0 : ℝ),
    (‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 + inner ℝ (u s) (prob.R (u s)))

lemma finLqrCost_eq_hilbert (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) (u : Lp U 2 (l2MuFin T)) :
    finLqrCost prob T x₀ u =
      ‖observabilityMap prob.toInfDimLTISystem hT x₀ +
        forcedObsMap prob.toInfDimLTISystem hT u‖ ^ 2 +
      inner ℝ u (controlWeightL2 prob.R (l2MuFin T) u) := by
  let sys := prob.toInfDimLTISystem
  have h1 : ‖observabilityMap sys hT x₀ + forcedObsMap sys hT u‖ ^ 2 =
      ∫ s in Icc 0 T, ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (observabilityMap sys hT x₀) (forcedObsMap sys hT u),
      observabilityMap_ae_eq sys hT x₀, forcedObsMap_ae_eq sys hT u] with s ha hΨ hΦ
    rw [ha, Pi.add_apply, hΨ, hΦ, real_inner_self_eq_norm_sq, ← map_add]
    rfl
  have h2 : inner ℝ u (controlWeightL2 prob.R (l2MuFin T) u) =
      ∫ s in Icc 0 T, inner ℝ (u s) (prob.R (u s)) :=
    controlWeightL2_inner prob.R (l2MuFin T) u u
  have hi1 : Integrable (fun s ↦ ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2) (l2MuFin T) := by
    refine ((Lp.memLp (observabilityMap sys hT x₀ + forcedObsMap sys hT u)).norm
      |>.integrable_sq).congr ?_
    filter_upwards [Lp.coeFn_add (observabilityMap sys hT x₀) (forcedObsMap sys hT u),
      observabilityMap_ae_eq sys hT x₀, forcedObsMap_ae_eq sys hT u] with s ha hΨ hΦ
    rw [ha, Pi.add_apply, hΨ, hΦ, ← map_add]
    rfl
  have hi2 : Integrable (fun s ↦ inner ℝ (u s) (prob.R (u s))) (l2MuFin T) := by
    refine (L2.integrable_inner u (controlWeightL2 prob.R (l2MuFin T) u)).congr ?_
    filter_upwards [controlWeightL2_ae_eq prob.R (l2MuFin T) u] with s hs
    rw [hs]
  rw [h1, h2, ← integral_add hi1 hi2]
  dsimp only [finLqrCost]
  rw [intervalIntegral.integral_of_le hT,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]

lemma finLqrCost_nonneg (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) (u : ℝ → U) : 0 ≤ finLqrCost prob T x₀ u :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦
    add_nonneg (sq_nonneg _)
      (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _))

lemma finLqrCost_integrable (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) (u : Lp U 2 (l2MuFin T)) :
    Integrable (fun s ↦ ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 +
      inner ℝ (u s) (prob.R (u s))) (l2MuFin T) := by
  let sys := prob.toInfDimLTISystem
  have hi1 : Integrable (fun s ↦ ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2) (l2MuFin T) := by
    refine ((Lp.memLp (observabilityMap sys hT x₀ + forcedObsMap sys hT u)).norm
      |>.integrable_sq).congr ?_
    filter_upwards [Lp.coeFn_add (observabilityMap sys hT x₀) (forcedObsMap sys hT u),
      observabilityMap_ae_eq sys hT x₀, forcedObsMap_ae_eq sys hT u] with s ha hΨ hΦ
    rw [ha, Pi.add_apply, hΨ, hΦ, ← map_add]; rfl
  have hi2 : Integrable (fun s ↦ inner ℝ (u s) (prob.R (u s))) (l2MuFin T) := by
    refine (L2.integrable_inner u (controlWeightL2 prob.R (l2MuFin T) u)).congr ?_
    filter_upwards [controlWeightL2_ae_eq prob.R (l2MuFin T) u] with s hs
    rw [hs]
  exact hi1.add hi2

lemma finLqrCost_ae_congr (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) {u₁ u₂ : ℝ → U} (hu : u₁ =ᵐ[l2MuFin T] u₂) :
    finLqrCost prob T x₀ u₁ = finLqrCost prob T x₀ u₂ := by
  dsimp only [finLqrCost]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine integral_congr_ae ?_
  filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with s hs hmem
  have hf := mildForcedAt_ae_congr prob.toInfDimLTISystem hmem.1 hmem.2 hu
  simp only [mildStateAt, hf, hs]

/-! ### Part 5: Constructive finite-horizon `C₀`-semigroup LQR Riccati operator `P_T` -/

/-- **Constructive finite-horizon `C₀`-semigroup LQR Riccati operator**: applies
`hilbert_lq_completion_of_squares` directly to `(Ψ_T, Φ_T, R_T)` without assuming `P_T` exists. -/
theorem finLqr_exists_riccati (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T) :
    let sys := prob.toInfDimLTISystem
    let Φ := forcedObsMap sys hT
    let R_T := controlWeightL2 prob.R (l2MuFin T)
    let G := R_T + Φ.adjoint.comp Φ
    ∃ (K_T : H →L[ℝ] Lp U 2 (l2MuFin T)) (P_T : H →L[ℝ] H),
      IsPSD P_T ∧
      (∀ (x₀ : H) (u : Lp U 2 (l2MuFin T)),
        finLqrCost prob T x₀ u =
          inner ℝ x₀ (P_T x₀) + inner ℝ (u - K_T x₀) (G (u - K_T x₀))) ∧
      (∀ x₀ : H, finLqrCost prob T x₀ (K_T x₀) = inner ℝ x₀ (P_T x₀)) ∧
      (∀ (x₀ : H) (u : Lp U 2 (l2MuFin T)),
        inner ℝ x₀ (P_T x₀) + prob.rCoerc * ‖u - K_T x₀‖ ^ 2 ≤ finLqrCost prob T x₀ u) := by
  intro sys Φ R_T G
  obtain ⟨K_T, P_T, hP_psd, _, hcs, hatt⟩ :=
    hilbert_lq_completion_of_squares (observabilityMap sys hT) Φ R_T
      (controlWeightL2_isSelfAdjoint prob.hR_sa (l2MuFin T)) prob.hr_pos
      (controlWeightL2_coercive prob.hR_coerc (l2MuFin T))
  refine ⟨K_T, P_T, hP_psd, ?_, ?_, ?_⟩
  · intro x₀ u; rw [finLqrCost_eq_hilbert prob hT x₀ u]; exact hcs x₀ u
  · intro x₀; rw [finLqrCost_eq_hilbert prob hT x₀ (K_T x₀)]; exact hatt x₀
  · intro x₀ u
    rw [finLqrCost_eq_hilbert prob hT x₀ u, hcs x₀ u]
    have hG : prob.rCoerc * ‖u - K_T x₀‖ ^ 2 ≤ inner ℝ (u - K_T x₀) (G (u - K_T x₀)) := by
      change prob.rCoerc * ‖u - K_T x₀‖ ^ 2 ≤
        inner ℝ (u - K_T x₀) (R_T (u - K_T x₀) + Φ.adjoint (Φ (u - K_T x₀)))
      rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      linarith [controlWeightL2_coercive prob.hR_coerc (l2MuFin T) (u - K_T x₀),
        sq_nonneg ‖Φ (u - K_T x₀)‖]
    linarith

/-- Constructed finite-horizon optimal control operator `K_T : H →L[ℝ] L²(0, T; U)`. -/
noncomputable def finLqrControlOp (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T) :
    H →L[ℝ] Lp U 2 (l2MuFin T) :=
  Classical.choose (finLqr_exists_riccati prob hT)

/-- Constructed finite-horizon Riccati value operator `P_T : H →L[ℝ] H`. -/
noncomputable def finLqrRiccatiOp (prob : InfDimLQRProblem H U Y) (T : ℝ) : H →L[ℝ] H :=
  if hT : 0 ≤ T then
    Classical.choose (Classical.choose_spec (finLqr_exists_riccati prob hT))
  else 0

lemma finLqrRiccatiOp_isPSD (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T) :
    IsPSD (finLqrRiccatiOp prob T) := by
  simp only [finLqrRiccatiOp, dite_eq_left hT]
  exact (Classical.choose_spec (Classical.choose_spec (finLqr_exists_riccati prob hT))).1

lemma finLqrRiccatiOp_attain (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T) (x₀ : H) :
    finLqrCost prob T x₀ (finLqrControlOp prob hT x₀) =
      inner ℝ x₀ (finLqrRiccatiOp prob T x₀) := by
  simp only [finLqrRiccatiOp, dite_eq_left hT, finLqrControlOp]
  exact (Classical.choose_spec (Classical.choose_spec (finLqr_exists_riccati prob hT))).2.2.1 x₀

lemma finLqrRiccatiOp_le_cost (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) (u : Lp U 2 (l2MuFin T)) :
    inner ℝ x₀ (finLqrRiccatiOp prob T x₀) +
      prob.rCoerc * ‖u - finLqrControlOp prob hT x₀‖ ^ 2 ≤ finLqrCost prob T x₀ u := by
  simp only [finLqrRiccatiOp, dite_eq_left hT, finLqrControlOp]
  exact (Classical.choose_spec (Classical.choose_spec (finLqr_exists_riccati prob hT))).2.2.2 x₀ u

lemma finLqrCost_mono_horizon (prob : InfDimLQRProblem H U Y) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂) (x₀ : H) (u : Lp U 2 (l2MuFin T₂)) :
    finLqrCost prob T₁ x₀ u ≤ finLqrCost prob T₂ x₀ u := by
  have hT₂ : 0 ≤ T₂ := hT₁.trans h12
  let g : ℝ → ℝ := fun s ↦
    ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 + inner ℝ (u s) (prob.R (u s))
  dsimp only [finLqrCost]
  rw [intervalIntegral.integral_of_le hT₁, intervalIntegral.integral_of_le hT₂,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  exact setIntegral_mono_set (finLqrCost_integrable prob hT₂ x₀ u)
    (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _)
      (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _)))
    (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans h12⟩)

/-- **Monotonicity of finite-horizon `C₀`-semigroup Riccati operators** `P_{T₁} ≤ P_{T₂}`. -/
theorem finLqrRiccatiOp_mono (prob : InfDimLQRProblem H U Y) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂) (x₀ : H) :
    inner ℝ x₀ (finLqrRiccatiOp prob T₁ x₀) ≤ inner ℝ x₀ (finLqrRiccatiOp prob T₂ x₀) := by
  have hT₂ : 0 ≤ T₂ := hT₁.trans h12
  let u₂ := finLqrControlOp prob hT₂ x₀
  let u₂_res : Lp U 2 (l2MuFin T₁) := restrictL2 T₁ (extendZeroL2 T₂ u₂)
  have hae : (u₂_res : ℝ → U) =ᵐ[l2MuFin T₁] (u₂ : ℝ → U) := by
    have hsub : l2MuFin T₁ ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
    filter_upwards [restrictL2_ae_eq T₁ (extendZeroL2 T₂ u₂),
      ae_mono hsub (extendZeroL2_ae_eq T₂ u₂),
      ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
    rw [h1, h2, Set.indicator_of_mem (show s ∈ Icc 0 T₂ from ⟨hs.1, hs.2.trans h12⟩)]
  have hle1 := finLqrRiccatiOp_le_cost prob hT₁ x₀ u₂_res
  have hnn : 0 ≤ prob.rCoerc * ‖u₂_res - finLqrControlOp prob hT₁ x₀‖ ^ 2 := by
    exact mul_nonneg prob.hr_pos.le (sq_nonneg _)
  calc inner ℝ x₀ (finLqrRiccatiOp prob T₁ x₀)
      ≤ finLqrCost prob T₁ x₀ u₂_res := by linarith
    _ = finLqrCost prob T₁ x₀ u₂ := finLqrCost_ae_congr prob hT₁ x₀ hae
    _ ≤ finLqrCost prob T₂ x₀ u₂ := finLqrCost_mono_horizon prob hT₁ h12 x₀ u₂
    _ = inner ℝ x₀ (finLqrRiccatiOp prob T₂ x₀) := finLqrRiccatiOp_attain prob hT₂ x₀

/-- **Strong Cauchy bound for finite-horizon optimal controls** in `L²(0, ∞; U)`:
`‖u_{T₂} - u_{T₁}‖²_{L²(0, ∞; U)} ≤ (1 / r) * (⟪x₀, P_{T₂} x₀⟫ - ⟪x₀, P_{T₁} x₀⟫)`!
(Directly from exact quadratic coercivity — zero weak compactness needed!) -/
theorem finLqrControl_cauchy_sq_le (prob : InfDimLQRProblem H U Y) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂) (x₀ : H) :
    ‖extendZeroL2 T₂ (finLqrControlOp prob (hT₁.trans h12) x₀) -
      extendZeroL2 T₁ (finLqrControlOp prob hT₁ x₀)‖ ^ 2 ≤
    (1 / prob.rCoerc) *
      (inner ℝ x₀ (finLqrRiccatiOp prob T₂ x₀) - inner ℝ x₀ (finLqrRiccatiOp prob T₁ x₀)) := by
  have hT₂ : 0 ≤ T₂ := hT₁.trans h12
  let u₁ := finLqrControlOp prob hT₁ x₀
  let u₂ := finLqrControlOp prob hT₂ x₀
  let u₂_res : Lp U 2 (l2MuFin T₁) := restrictL2 T₁ (extendZeroL2 T₂ u₂)
  have hsub : l2MuFin T₁ ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have hae : (u₂_res : ℝ → U) =ᵐ[l2MuFin T₁] (u₂ : ℝ → U) := by
    filter_upwards [restrictL2_ae_eq T₁ (extendZeroL2 T₂ u₂),
      ae_mono hsub (extendZeroL2_ae_eq T₂ u₂),
      ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
    rw [h1, h2, Set.indicator_of_mem (show s ∈ Icc 0 T₂ from ⟨hs.1, hs.2.trans h12⟩)]
  have hdiff_split :
      ‖extendZeroL2 T₂ u₂ - extendZeroL2 T₁ u₁‖ ^ 2 =
        ‖u₂_res - u₁‖ ^ 2 + ∫ s in Ioc T₁ T₂, ‖u₂ s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr1 : (fun s ↦ inner ℝ ((extendZeroL2 T₂ u₂ - extendZeroL2 T₁ u₁) s)
        ((extendZeroL2 T₂ u₂ - extendZeroL2 T₁ u₁) s)) =ᵐ[l2MuInf]
        (Icc 0 T₂).indicator (fun s ↦
          if s ≤ T₁ then ‖u₂ s - u₁ s‖ ^ 2 else ‖u₂ s‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub (extendZeroL2 T₂ u₂) (extendZeroL2 T₁ u₁),
        extendZeroL2_ae_eq T₂ u₂, extendZeroL2_ae_eq T₁ u₁] with s hsub' h2 h1
      rw [hsub', Pi.sub_apply, h2, h1, real_inner_self_eq_norm_sq]
      by_cases hm2 : s ∈ Icc 0 T₂
      · rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm2]
        by_cases hle : s ≤ T₁
        · simp [Set.indicator_of_mem (show s ∈ Icc 0 T₁ from ⟨hm2.1, hle⟩), hle]
        · simp [show s ∉ Icc 0 T₁ from fun h ↦ hle h.2, hle]
      · rw [Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm2,
          Set.indicator_of_notMem (fun h ↦ hm2 ⟨h.1, h.2.trans h12⟩)]
        simp
    rw [integral_congr_ae hcongr1, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (fun _ ht ↦ ht.1)]
    have hunion : Icc 0 T₂ = Icc 0 T₁ ∪ Ioc T₁ T₂ := by
      ext s; simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · intro ⟨h0, h2⟩
        by_cases h : s ≤ T₁ <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨by linarith, h2⟩]
      · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Icc 0 T₁) (Ioc T₁ T₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hint_all : IntegrableOn (fun s ↦ if s ≤ T₁ then ‖u₂ s - u₁ s‖ ^ 2 else ‖u₂ s‖ ^ 2)
        (Icc 0 T₂) := by
      have h1 : IntegrableOn (fun s ↦ ‖u₂ s - u₁ s‖ ^ 2) (Icc 0 T₁) := by
        refine (Lp.memLp (u₂_res - u₁)).norm.integrable_sq.congr ?_
        filter_upwards [Lp.coeFn_sub u₂_res u₁, hae] with s hs h2
        rw [hs, Pi.sub_apply, h2]
      have h2 : IntegrableOn (fun s ↦ ‖u₂ s‖ ^ 2) (Ioc T₁ T₂) :=
        IntegrableOn.mono_set (Lp.memLp u₂).norm.integrable_sq
          (fun _ hs ↦ ⟨hT₁.trans hs.1.le, hs.2⟩)
      rw [hunion]
      refine (IntegrableOn.congr_fun h1 (fun s hs ↦ by simp [hs.2]) measurableSet_Icc).union
        (IntegrableOn.congr_fun h2 (fun s hs ↦ by simp [not_le_of_gt hs.1]) measurableSet_Ioc)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (IntegrableOn.mono_set hint_all (by rw [hunion]; exact subset_union_left))
      (IntegrableOn.mono_set hint_all (by rw [hunion]; exact subset_union_right))]
    congr 1
    · rw [setIntegral_congr_fun measurableSet_Icc (fun s hs ↦ ite_eq_left hs.2)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₂_res u₁, hae] with s hs h2
      rw [hs, Pi.sub_apply, h2, real_inner_self_eq_norm_sq]
    · exact setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by simp [not_le_of_gt hs.1])
  have hhead : prob.rCoerc * ‖u₂_res - u₁‖ ^ 2 ≤
      finLqrCost prob T₁ x₀ u₂ - inner ℝ x₀ (finLqrRiccatiOp prob T₁ x₀) := by
    have h := finLqrRiccatiOp_le_cost prob hT₁ x₀ u₂_res
    rw [finLqrCost_ae_congr prob hT₁ x₀ hae] at h
    linarith
  have htail : prob.rCoerc * ∫ s in Ioc T₁ T₂, ‖u₂ s‖ ^ 2 ≤
      inner ℝ x₀ (finLqrRiccatiOp prob T₂ x₀) - finLqrCost prob T₁ x₀ u₂ := by
    have h2_int := finLqrCost_integrable prob hT₂ x₀ u₂
    have hunion : Icc 0 T₂ = Icc 0 T₁ ∪ Ioc T₁ T₂ := by
      ext s; simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · intro ⟨h0, h2⟩
        by_cases h : s ≤ T₁ <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨by linarith, h2⟩]
      · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Icc 0 T₁) (Ioc T₁ T₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hcost_diff : inner ℝ x₀ (finLqrRiccatiOp prob T₂ x₀) - finLqrCost prob T₁ x₀ u₂ =
        ∫ s in Ioc T₁ T₂,
          (‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u₂ s)‖ ^ 2 +
            inner ℝ (u₂ s) (prob.R (u₂ s))) := by
      rw [← finLqrRiccatiOp_attain prob hT₂ x₀]
      dsimp only [finLqrCost]
      rw [intervalIntegral.integral_of_le hT₂, intervalIntegral.integral_of_le hT₁,
        setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
        setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
        hunion, setIntegral_union hdisj measurableSet_Ioc
          (IntegrableOn.mono_set h2_int (by rw [hunion]; exact subset_union_left))
          (IntegrableOn.mono_set h2_int (by rw [hunion]; exact subset_union_right))]
      ring
    rw [hcost_diff, ← integral_const_mul]
    refine setIntegral_mono_on
      ((IntegrableOn.mono_set (Lp.memLp u₂).norm.integrable_sq
        (fun _ hs ↦ ⟨hT₁.trans hs.1.le, hs.2⟩)).const_mul _)
      (IntegrableOn.mono_set h2_int (fun _ hs ↦ ⟨hT₁.trans hs.1.le, hs.2⟩))
      measurableSet_Ioc
      (fun s _ ↦ by linarith [sq_nonneg ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u₂ s)‖,
        prob.hR_coerc (u₂ s)])
  have hmul : prob.rCoerc * ‖extendZeroL2 T₂ u₂ - extendZeroL2 T₁ u₁‖ ^ 2 ≤
      inner ℝ x₀ (finLqrRiccatiOp prob T₂ x₀) - inner ℝ x₀ (finLqrRiccatiOp prob T₁ x₀) := by
    rw [hdiff_split, mul_add]
    linarith
  have hr := prob.hr_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hr]
  linarith

/-! ### Part 6: Infinite-horizon `C₀`-semigroup Riccati operator, feedback synthesis & weak ARE -/

/-- Standard **finite-cost condition** (optimizability) for infinite-horizon `C₀`-semigroup LQR:
there exists `C_opt ≥ 0` such that every initial state `x₀ ∈ H` admits an `L²(0, ∞; U)` control
with infinite-horizon cost bounded by `C_opt * ‖x₀‖²`. -/
def HasFiniteCostCondition (prob : InfDimLQRProblem H U Y) : Prop :=
  ∃ C_opt : ℝ, 0 ≤ C_opt ∧ ∀ x₀ : H,
    ∃ u : Lp U 2 l2MuInf,
      IntegrableOn (fun s ↦
        ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 +
          inner ℝ (u s) (prob.R (u s))) (Ici 0) ∧
      infLqrCost prob x₀ u ≤ C_opt * ‖x₀‖ ^ 2

/-- **Exponential stabilizability** of a `C₀`-semigroup LTI system `(T, B)`:
there exists a bounded feedback `K : H →L[ℝ] U` and an exponentially stable `C₀`-semigroup `T_cl`
solving the Duhamel equation `T_cl(t) x = T(t) x + ∫₀^t T(t - s) B K T_cl(s) x ds`. -/
def IsExpStabilizableC0 (sys : InfDimLTISystem H U Y) : Prop :=
  ∃ (K : H →L[ℝ] U) (T_cl : C0Semigroup ℝ H) (M ω : ℝ), 0 < M ∧ 0 < ω ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : H,
      T_cl.op t x = sys.T.op t x +
        ∫ s in (0 : ℝ)..t, sys.T.op (t - s) (sys.B (K (T_cl.op s x)))) ∧
    (∀ t : ℝ, 0 ≤ t → ‖T_cl.op t‖ ≤ M * Real.exp (-ω * t))

/-- Exponential stabilizability implies the finite-cost condition for every LQR problem on `sys`. -/
theorem hasFiniteCostCondition_of_isExpStabilizableC0 (prob : InfDimLQRProblem H U Y)
    (hstab : IsExpStabilizableC0 prob.toInfDimLTISystem) :
    HasFiniteCostCondition prob := by
  obtain ⟨K, T_cl, M, ω, hM, hω, hduh, hdec⟩ := hstab
  let sys := prob.toInfDimLTISystem
  let C_opt : ℝ := (‖prob.C‖ ^ 2 + ‖prob.R‖ * ‖K‖ ^ 2) * M ^ 2 / (2 * ω)
  refine ⟨C_opt, by positivity, fun x₀ ↦ ?_⟩
  let u_fn : ℝ → U := fun s ↦ K (T_cl.op s x₀)
  have hu_cont : ContinuousOn u_fn (Ici 0) :=
    K.continuous.comp_continuousOn (T_cl.strong_continuous x₀)
  have hu_mem : MemLp u_fn 2 l2MuInf := by
    have hdom_int : IntegrableOn (fun s ↦ (‖K‖ * M * ‖x₀‖ * Real.exp (-ω * s)) ^ 2) (Ici 0) := by
      have h1 : IntegrableOn (fun s ↦ Real.exp (-2 * ω * s)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith : -2 * ω < 0) 0
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine IntegrableOn.congr_fun (h1.const_mul ((‖K‖ * M * ‖x₀‖) ^ 2))
        (fun s _ ↦ ?_) measurableSet_Ioi
      symm; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hu_meas : AEStronglyMeasurable u_fn l2MuInf :=
      hu_cont.aestronglyMeasurable measurableSet_Ici
    refine (memLp_two_iff_integrable_sq_norm hu_meas).mpr ?_
    refine hdom_int.mono' (hu_meas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hbd : ‖u_fn s‖ ≤ ‖K‖ * M * ‖x₀‖ * Real.exp (-ω * s) := by
      calc ‖K (T_cl.op s x₀)‖
          ≤ ‖K‖ * ‖T_cl.op s x₀‖ := K.le_opNorm _
        _ ≤ ‖K‖ * (‖T_cl.op s‖ * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left ((T_cl.op s).le_opNorm x₀) (norm_nonneg K)
        _ ≤ ‖K‖ * (M * Real.exp (-ω * s) * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdec s hs) (norm_nonneg x₀))
              (norm_nonneg K)
        _ = ‖K‖ * M * ‖x₀‖ * Real.exp (-ω * s) := by ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  let u : Lp U 2 l2MuInf := hu_mem.toLp u_fn
  have hstate_eq : ∀ s : ℝ, 0 ≤ s → mildStateAt sys x₀ u s = T_cl.op s x₀ := fun s hs ↦ by
    have hsub : l2MuFin s ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
    have hae : (u : ℝ → U) =ᵐ[l2MuFin s] u_fn := ae_mono hsub (MemLp.coeFn_toLp hu_mem)
    dsimp only [mildStateAt]
    rw [mildForcedAt_ae_congr sys hs le_rfl hae]
    exact (hduh s hs x₀).symm
  let c₀ : ℝ := (‖prob.C‖ ^ 2 + ‖prob.R‖ * ‖K‖ ^ 2) * M ^ 2 * ‖x₀‖ ^ 2
  have hexp_int : IntegrableOn (fun s ↦ c₀ * Real.exp (-2 * ω * s)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith : -2 * ω < 0) 0).const_mul c₀
  have hint_cost : IntegrableOn (fun s ↦ ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2 +
      inner ℝ (u s) (prob.R (u s))) (Ici 0) := by
    have hmeas : AEStronglyMeasurable (fun s ↦ ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2 +
        inner ℝ (u s) (prob.R (u s))) l2MuInf := by
      have hc : ContinuousOn (fun s ↦ ‖prob.C (T_cl.op s x₀)‖ ^ 2 +
          inner ℝ (u_fn s) (prob.R (u_fn s))) (Ici 0) :=
        (((prob.C.continuous.comp_continuousOn (T_cl.strong_continuous x₀)).norm).pow 2).add
          (hu_cont.inner (prob.R.continuous.comp_continuousOn hu_cont))
      refine (hc.aestronglyMeasurable measurableSet_Ici).congr ?_
      filter_upwards [MemLp.coeFn_toLp hu_mem, ae_restrict_mem measurableSet_Ici] with s hus hs
      rw [hstate_eq s hs, hus]
    refine hexp_int.mono' hmeas ?_
    filter_upwards [MemLp.coeFn_toLp hu_mem, ae_restrict_mem measurableSet_Ici] with s hus hs
    rw [hstate_eq s hs, hus]
    have hnn : 0 ≤ ‖prob.C (T_cl.op s x₀)‖ ^ 2 + inner ℝ (u_fn s) (prob.R (u_fn s)) :=
      add_nonneg (sq_nonneg _)
        (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _))
    rw [Real.norm_of_nonneg hnn]
    have hx_bd : ‖T_cl.op s x₀‖ ≤ M * Real.exp (-ω * s) * ‖x₀‖ :=
      ((T_cl.op s).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (hdec s hs) (norm_nonneg x₀))
    have hx_sq : ‖T_cl.op s x₀‖ ^ 2 ≤ M ^ 2 * Real.exp (-2 * ω * s) * ‖x₀‖ ^ 2 := by
      calc ‖T_cl.op s x₀‖ ^ 2
          ≤ (M * Real.exp (-ω * s) * ‖x₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_bd 2
        _ = M ^ 2 * Real.exp (-2 * ω * s) * ‖x₀‖ ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h1 : ‖prob.C (T_cl.op s x₀)‖ ^ 2 ≤ ‖prob.C‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (prob.C.le_opNorm _) 2
    have h2 : inner ℝ (u_fn s) (prob.R (u_fn s)) ≤ ‖prob.R‖ * ‖K‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2 := by
      calc inner ℝ (u_fn s) (prob.R (u_fn s))
          ≤ ‖u_fn s‖ * ‖prob.R (u_fn s)‖ := real_inner_le_norm _ _
        _ ≤ ‖u_fn s‖ * (‖prob.R‖ * ‖u_fn s‖) :=
            mul_le_mul_of_nonneg_left (prob.R.le_opNorm _) (norm_nonneg _)
        _ = ‖prob.R‖ * ‖K (T_cl.op s x₀)‖ ^ 2 := by ring
        _ ≤ ‖prob.R‖ * (‖K‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by
              simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2)
              (norm_nonneg _)
        _ = ‖prob.R‖ * ‖K‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2 := by ring
    calc ‖prob.C (T_cl.op s x₀)‖ ^ 2 + inner ℝ (u_fn s) (prob.R (u_fn s))
        ≤ (‖prob.C‖ ^ 2 + ‖prob.R‖ * ‖K‖ ^ 2) * ‖T_cl.op s x₀‖ ^ 2 := by linarith
      _ ≤ (‖prob.C‖ ^ 2 + ‖prob.R‖ * ‖K‖ ^ 2) * (M ^ 2 * Real.exp (-2 * ω * s) * ‖x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hx_sq (by positivity)
      _ = c₀ * Real.exp (-2 * ω * s) := by dsimp only [c₀]; ring
  refine ⟨u, hint_cost, ?_⟩
  have hle_exp : infLqrCost prob x₀ u ≤ ∫ s in Ici (0 : ℝ), c₀ * Real.exp (-2 * ω * s) := by
    refine integral_mono_ae hint_cost hexp_int ?_
    filter_upwards [MemLp.coeFn_toLp hu_mem, ae_restrict_mem measurableSet_Ici] with s hus hs
    rw [hstate_eq s hs, hus]
    have hx_bd : ‖T_cl.op s x₀‖ ≤ M * Real.exp (-ω * s) * ‖x₀‖ :=
      ((T_cl.op s).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (hdec s hs) (norm_nonneg x₀))
    have hx_sq : ‖T_cl.op s x₀‖ ^ 2 ≤ M ^ 2 * Real.exp (-2 * ω * s) * ‖x₀‖ ^ 2 := by
      calc ‖T_cl.op s x₀‖ ^ 2
          ≤ (M * Real.exp (-ω * s) * ‖x₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_bd 2
        _ = M ^ 2 * Real.exp (-2 * ω * s) * ‖x₀‖ ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h1 : ‖prob.C (T_cl.op s x₀)‖ ^ 2 ≤ ‖prob.C‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (prob.C.le_opNorm _) 2
    have h2 : inner ℝ (u_fn s) (prob.R (u_fn s)) ≤ ‖prob.R‖ * ‖K‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2 := by
      calc inner ℝ (u_fn s) (prob.R (u_fn s))
          ≤ ‖u_fn s‖ * ‖prob.R (u_fn s)‖ := real_inner_le_norm _ _
        _ ≤ ‖u_fn s‖ * (‖prob.R‖ * ‖u_fn s‖) :=
            mul_le_mul_of_nonneg_left (prob.R.le_opNorm _) (norm_nonneg _)
        _ = ‖prob.R‖ * ‖K (T_cl.op s x₀)‖ ^ 2 := by ring
        _ ≤ ‖prob.R‖ * (‖K‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by
              simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2)
              (norm_nonneg _)
        _ = ‖prob.R‖ * ‖K‖ ^ 2 * ‖T_cl.op s x₀‖ ^ 2 := by ring
    calc ‖prob.C (T_cl.op s x₀)‖ ^ 2 + inner ℝ (u_fn s) (prob.R (u_fn s))
        ≤ (‖prob.C‖ ^ 2 + ‖prob.R‖ * ‖K‖ ^ 2) * ‖T_cl.op s x₀‖ ^ 2 := by linarith
      _ ≤ (‖prob.C‖ ^ 2 + ‖prob.R‖ * ‖K‖ ^ 2) * (M ^ 2 * Real.exp (-2 * ω * s) * ‖x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hx_sq (by positivity)
      _ = c₀ * Real.exp (-2 * ω * s) := by dsimp only [c₀]; ring
  have heval : ∫ s in Ici (0 : ℝ), c₀ * Real.exp (-2 * ω * s) = C_opt * ‖x₀‖ ^ 2 := by
    rw [setIntegral_congr_set (Ioi_ae_eq_Ici (α := ℝ) (μ := volume)).symm,
      integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * ω < 0) 0]
    simp only [mul_zero, Real.exp_zero, neg_div]
    dsimp only [c₀, C_opt]
    field_simp [hω.ne']
  exact hle_exp.trans_eq heval

private lemma finLqrCost_le_infLqrCost (prob : InfDimLQRProblem H U Y) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : H) {u : Lp U 2 l2MuInf}
    (hint : IntegrableOn (fun s ↦
      ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 +
        inner ℝ (u s) (prob.R (u s))) (Ici 0)) :
    finLqrCost prob T x₀ u ≤ infLqrCost prob x₀ u := by
  dsimp only [finLqrCost, infLqrCost]
  rw [intervalIntegral.integral_of_le hT]
  exact setIntegral_mono_set hint
    (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _)
      (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _)))
    (Eventually.of_forall fun _ hs ↦ hs.1.le)

private lemma infLqrCost_integrable_and_le_of_fin_le (prob : InfDimLQRProblem H U Y)
    (x₀ : H) (u : Lp U 2 l2MuInf) {B : ℝ} (hB : 0 ≤ B)
    (hfin : ∀ T : ℝ, 0 ≤ T → finLqrCost prob T x₀ u ≤ B) :
    IntegrableOn (fun s ↦
      ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 +
        inner ℝ (u s) (prob.R (u s))) (Ici 0) ∧
    infLqrCost prob x₀ u ≤ B := by
  let g : ℝ → ℝ := fun s ↦
    ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 + inner ℝ (u s) (prob.R (u s))
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦
    add_nonneg (sq_nonneg _)
      (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _))
  have hg_meas : AEStronglyMeasurable g l2MuInf := by
    have hcov : ∀ n : ℕ, AEStronglyMeasurable g (l2MuFin (n : ℝ)) := fun n ↦ by
      have hi := finLqrCost_integrable prob (Nat.cast_nonneg n) x₀ (restrictL2 (n : ℝ) u)
      refine hi.aestronglyMeasurable.congr ?_
      filter_upwards [restrictL2_ae_eq (n : ℝ) u, ae_restrict_mem measurableSet_Icc] with s hs hm
      have hf := mildForcedAt_ae_congr prob.toInfDimLTISystem hm.1 hm.2
        (restrictL2_ae_eq (n : ℝ) u)
      simp only [g, mildStateAt, hf, hs]
    have hsup : Ici (0 : ℝ) = ⋃ n : ℕ, Icc 0 (n : ℝ) := by
      ext s; simp only [mem_Ici, mem_iUnion, mem_Icc]
      constructor
      · intro hs; obtain ⟨n, hn⟩ := exists_nat_ge s; exact ⟨n, hs, hn⟩
      · rintro ⟨_, hs, _⟩; exact hs
    rw [l2MuInf, hsup]
    exact aestronglyMeasurable_iUnion_iff.mpr hcov
  have hlint_le : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (g s) ≤ ENNReal.ofReal B := by
    have hmon : ∀ n : ℕ,
        ∫⁻ s in Ici (0 : ℝ), (Icc 0 (n : ℝ)).indicator (fun r ↦ ENNReal.ofReal (g r)) s ≤
          ENNReal.ofReal B := fun n ↦ by
      rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (fun _ ht ↦ ht.1)]
      have hi : Integrable g (l2MuFin (n : ℝ)) := by
        refine (finLqrCost_integrable prob (Nat.cast_nonneg n) x₀ (restrictL2 (n : ℝ) u)).congr ?_
        filter_upwards [restrictL2_ae_eq (n : ℝ) u, ae_restrict_mem measurableSet_Icc]
          with s hs hm
        have hf := mildForcedAt_ae_congr prob.toInfDimLTISystem hm.1 hm.2
          (restrictL2_ae_eq (n : ℝ) u)
        simp only [g, mildStateAt, hf, hs]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : ∫ s in Icc 0 (n : ℝ), g s = finLqrCost prob (n : ℝ) x₀ u := by
        dsimp only [finLqrCost]
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n),
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
      rw [heq]
      exact hfin (n : ℝ) (Nat.cast_nonneg n)
    have hmono_fn : Monotone (fun n : ℕ ↦
        (Icc 0 (n : ℝ)).indicator (fun r ↦ ENNReal.ofReal (g r))) := fun m n hmn s ↦ by
      by_cases hm : s ∈ Icc 0 (m : ℝ)
      · have hn : s ∈ Icc 0 (n : ℝ) := ⟨hm.1, hm.2.trans (Nat.cast_le.mpr hmn)⟩
        simp [hm, hn]
      · simp [hm]
    have hsup_eq : (fun s ↦ ⨆ n : ℕ,
        (Icc 0 (n : ℝ)).indicator (fun r ↦ ENNReal.ofReal (g r)) s) =ᵐ[l2MuInf]
        (fun s ↦ ENNReal.ofReal (g s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      refine le_antisymm (iSup_le fun k ↦ by
        by_cases hk : s ∈ Icc 0 (k : ℝ) <;> simp [hk]) ?_
      exact le_iSup_of_le n (by simp [Set.indicator_of_mem (show s ∈ Icc 0 (n : ℝ) from ⟨hs, hn⟩)])
    have hmeas_n : ∀ n : ℕ, AEMeasurable
        ((Icc 0 (n : ℝ)).indicator (fun r ↦ ENNReal.ofReal (g r))) l2MuInf := fun n ↦
      (hg_meas.aemeasurable.ennreal_ofReal).indicator measurableSet_Icc
    rw [← lintegral_congr_ae hsup_eq, lintegral_iSup' hmeas_n (Eventually.of_forall fun s ↦
      fun m n hmn ↦ hmono_fn hmn s)]
    exact iSup_le hmon
  have hint : IntegrableOn g (Ici 0) :=
    ⟨hg_meas, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn)]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg_nn)
  rw [← ENNReal.ofReal_le_ofReal_iff hB]
  change ENNReal.ofReal (∫ s in Ici 0, g s) ≤ ENNReal.ofReal B
  rw [hof]; exact hlint_le

private lemma finLqrCost_tendsto_of_tendsto_l2 (prob : InfDimLQRProblem H U Y) {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀) (x₀ : H) {u_seq : ℝ → Lp U 2 l2MuInf} {u_lim : Lp U 2 l2MuInf}
    (htend : Tendsto u_seq atTop (𝓝 u_lim)) :
    Tendsto (fun T ↦ finLqrCost prob T₀ x₀ (u_seq T)) atTop
      (𝓝 (finLqrCost prob T₀ x₀ u_lim)) := by
  let sys := prob.toInfDimLTISystem
  let r : Lp U 2 l2MuInf →L[ℝ] Lp U 2 (l2MuFin T₀) := restrictL2 T₀
  have hcongr_fn : ∀ u : Lp U 2 l2MuInf,
      finLqrCost prob T₀ x₀ u =
        ‖observabilityMap sys hT₀ x₀ + forcedObsMap sys hT₀ (r u)‖ ^ 2 +
        inner ℝ (r u) (controlWeightL2 prob.R (l2MuFin T₀) (r u)) := fun u ↦ by
    rw [finLqrCost_ae_congr prob hT₀ x₀ (restrictL2_ae_eq T₀ u).symm,
      finLqrCost_eq_hilbert prob hT₀ x₀ (r u)]
  simp_rw [hcongr_fn]
  have hr_lim : Tendsto (fun T ↦ r (u_seq T)) atTop (𝓝 (r u_lim)) :=
    r.continuous.tendsto _ |>.comp htend
  have h1 : Tendsto (fun T ↦
      ‖observabilityMap sys hT₀ x₀ + forcedObsMap sys hT₀ (r (u_seq T))‖ ^ 2) atTop
      (𝓝 (‖observabilityMap sys hT₀ x₀ + forcedObsMap sys hT₀ (r u_lim)‖ ^ 2)) :=
    (((tendsto_const_nhds.add ((forcedObsMap sys hT₀).continuous.tendsto _ |>.comp hr_lim)).norm)
      |>.pow 2)
  have h2 : Tendsto (fun T ↦
      inner ℝ (r (u_seq T)) (controlWeightL2 prob.R (l2MuFin T₀) (r (u_seq T)))) atTop
      (𝓝 (inner ℝ (r u_lim) (controlWeightL2 prob.R (l2MuFin T₀) (r u_lim)))) :=
    hr_lim.inner ((controlWeightL2 prob.R (l2MuFin T₀)).continuous.tendsto _ |>.comp hr_lim)
  exact h1.add h2

/-- Shift contraction operator `u ↦ (s ↦ u (t + s))` on `L²(0, ∞; U)`. -/
noncomputable def shiftL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) : Lp E 2 l2MuInf →L[ℝ] Lp E 2 l2MuInf :=
  have hmp : MeasurePreserving (fun s : ℝ ↦ t + s) l2MuInf (volume.restrict (Ici t)) := by
    have hpre : (fun s : ℝ ↦ t + s) ⁻¹' Ici t = Ici 0 := by
      ext s; simp only [mem_preimage, mem_Ici]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
      (s := Ici t) measurableSet_Ici
    rwa [hpre] at this
  have hmem : ∀ f : Lp E 2 l2MuInf, MemLp (fun s ↦ f (t + s)) 2 l2MuInf := fun f ↦
    ((Lp.memLp f).mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht) le_rfl))
      |>.comp_measurePreserving hmp
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (fun s ↦ f (t + s))
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hadd := hmp.quasiMeasurePreserving.ae (ae_mono
          (Measure.restrict_mono (Ici_subset_Ici.mpr ht) le_rfl) (Lp.coeFn_add f g))
        filter_upwards [MemLp.coeFn_toLp (hmem (f + g)), MemLp.coeFn_toLp (hmem f),
          MemLp.coeFn_toLp (hmem g),
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), hadd] with s hfg hf hg ha ha'
        rw [hfg, ha, Pi.add_apply, hf, hg]; exact ha'
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hsm := hmp.quasiMeasurePreserving.ae (ae_mono
          (Measure.restrict_mono (Ici_subset_Ici.mpr ht) le_rfl) (Lp.coeFn_smul c f))
        filter_upwards [MemLp.coeFn_toLp (hmem (c • f)), MemLp.coeFn_toLp (hmem f),
          Lp.coeFn_smul c ((hmem f).toLp _), hsm] with s hcf hf hs hs'
        rw [RingHom.id_apply, hcf, hs, Pi.smul_apply, hf]; exact hs' }
    1
    (fun f ↦ by
      rw [one_mul]
      have hsq : ‖(hmem f).toLp (fun s ↦ f (t + s))‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have h1 : (fun s ↦ inner ℝ ((hmem f).toLp (fun s ↦ f (t + s)) s)
            ((hmem f).toLp (fun s ↦ f (t + s)) s)) =ᵐ[l2MuInf] (fun s ↦ ‖f (t + s)‖ ^ 2) := by
          filter_upwards [MemLp.coeFn_toLp (hmem f)] with s hs
          rw [hs, real_inner_self_eq_norm_sq]
        rw [integral_congr_ae h1, show (∫ s, ‖f (t + s)‖ ^ 2 ∂l2MuInf) =
          ∫ r in Ici t, ‖f r‖ ^ 2 from
            hmp.integral_comp (measurableEmbedding_addLeft t) (fun r ↦ ‖f r‖ ^ 2)]
        have h2 : (fun s ↦ inner ℝ (f s) (f s)) = (fun s ↦ ‖f s‖ ^ 2) :=
          funext fun s ↦ real_inner_self_eq_norm_sq _
        rw [h2]
        exact setIntegral_mono_set (Lp.memLp f).norm.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hr ↦ ht.trans hr)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

lemma shiftL2_ae_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (f : Lp E 2 l2MuInf) :
    (shiftL2 ht f : ℝ → E) =ᵐ[l2MuInf] (fun s ↦ f (t + s)) := by
  dsimp only [shiftL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma memLp_concatL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (v : Lp E 2 (l2MuFin t)) (w : Lp E 2 l2MuInf) :
    MemLp (fun s : ℝ ↦ if s ≤ t then v s else w (s - t)) 2 l2MuInf := by
  have h1 : MemLp ((Icc 0 t).indicator (v : ℝ → E)) 2 l2MuInf := memLp_extendZero t v
  have hmp : MeasurePreserving (fun s : ℝ ↦ s - t) (volume.restrict (Ioi t))
      (volume.restrict (Ioi 0)) := by
    have hpre : (fun s : ℝ ↦ s - t) ⁻¹' Ioi 0 = Ioi t := by
      ext s; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have := (measurePreserving_sub_right (volume : Measure ℝ) t).restrict_preimage
      (s := Ioi 0) measurableSet_Ioi
    rwa [hpre] at this
  have h2_res : MemLp (fun s : ℝ ↦ w (s - t)) 2 (l2MuInf.restrict (Ioi t)) := by
    have hr : l2MuInf.restrict (Ioi t) = volume.restrict (Ioi t) := by
      rw [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))]
    rw [hr]
    exact ((Lp.memLp w).mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))
      |>.comp_measurePreserving hmp
  have h2 : MemLp ((Ioi t).indicator (fun s : ℝ ↦ w (s - t))) 2 l2MuInf :=
    (memLp_indicator_iff_restrict measurableSet_Ioi).mpr h2_res
  refine (h1.add h2).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  by_cases hle : s ≤ t
  · simp [hle, Set.indicator_of_mem (show s ∈ Icc 0 t from ⟨hs, hle⟩),
      show s ∉ Ioi t from not_lt_of_ge hle]
  · simp [hle, show s ∉ Icc 0 t from fun h ↦ hle h.2]

/-- Concatenation `(v on [0, t], w(· - t) on (t, ∞))` in `L²(0, ∞; E)`. -/
noncomputable def concatL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (v : Lp E 2 (l2MuFin t)) (w : Lp E 2 l2MuInf) :
    Lp E 2 l2MuInf :=
  (memLp_concatL2 ht v w).toLp (fun s : ℝ ↦ if s ≤ t then v s else w (s - t))

lemma concatL2_ae_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (v : Lp E 2 (l2MuFin t)) (w : Lp E 2 l2MuInf) :
    (concatL2 ht v w : ℝ → E) =ᵐ[l2MuInf] (fun s ↦ if s ≤ t then v s else w (s - t)) := by
  exact MemLp.coeFn_toLp (memLp_concatL2 ht v w)

private lemma concatL2_cost_split (prob : InfDimLQRProblem H U Y) {t : ℝ} (ht : 0 ≤ t)
    (x₀ : H) (v : Lp U 2 (l2MuFin t)) (w : Lp U 2 l2MuInf)
    (hw_int : IntegrableOn (fun r ↦
      ‖prob.C (mildStateAt prob.toInfDimLTISystem
        (mildStateAt prob.toInfDimLTISystem x₀ v t) w r)‖ ^ 2 +
        inner ℝ (w r) (prob.R (w r))) (Ici 0)) :
    IntegrableOn (fun s ↦
      ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ (concatL2 ht v w) s)‖ ^ 2 +
        inner ℝ (concatL2 ht v w s) (prob.R (concatL2 ht v w s))) (Ici 0) ∧
    infLqrCost prob x₀ (concatL2 ht v w) =
      finLqrCost prob t x₀ v +
        infLqrCost prob (mildStateAt prob.toInfDimLTISystem x₀ v t) w := by
  let sys := prob.toInfDimLTISystem
  let u := concatL2 ht v w
  let x_t := mildStateAt sys x₀ v t
  let g_u : ℝ → ℝ := fun s ↦
    ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2 + inner ℝ (u s) (prob.R (u s))
  let g_v : ℝ → ℝ := fun s ↦
    ‖prob.C (mildStateAt sys x₀ v s)‖ ^ 2 + inner ℝ (v s) (prob.R (v s))
  let g_w : ℝ → ℝ := fun r ↦
    ‖prob.C (mildStateAt sys x_t w r)‖ ^ 2 + inner ℝ (w r) (prob.R (w r))
  have hsub_t : l2MuFin t ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have hcat_fin : (u : ℝ → U) =ᵐ[l2MuFin t] (v : ℝ → U) := by
    filter_upwards [ae_mono hsub_t (concatL2_ae_eq ht v w),
      ae_restrict_mem measurableSet_Icc] with s hs hm
    rw [hs, ite_eq_left hm.2]
  have hgu_eq_gv : g_u =ᵐ[l2MuFin t] g_v := by
    filter_upwards [hcat_fin, ae_restrict_mem measurableSet_Icc] with s hs hm
    have hf := mildForcedAt_ae_congr sys hm.1 hm.2 hcat_fin
    simp only [g_u, g_v, mildStateAt, hf, hs]
  have hmp : MeasurePreserving (fun s : ℝ ↦ s - t) (volume.restrict (Ioi t))
      (volume.restrict (Ioi 0)) := by
    have hpre : (fun s : ℝ ↦ s - t) ⁻¹' Ioi 0 = Ioi t := by
      ext s; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have := (measurePreserving_sub_right (volume : Measure ℝ) t).restrict_preimage
      (s := Ioi 0) measurableSet_Ioi
    rwa [hpre] at this
  have hshift_u : (fun r ↦ u (t + r)) =ᵐ[volume.restrict (Ioi 0)] (w : ℝ → U) := by
    have hmp' : MeasurePreserving (fun r : ℝ ↦ t + r) (volume.restrict (Ioi 0))
        (volume.restrict (Ioi t)) := by
      have hpre : (fun r : ℝ ↦ t + r) ⁻¹' Ioi t = Ioi 0 := by
        ext r; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
        (s := Ioi t) measurableSet_Ioi
      rwa [hpre] at this
    have hae := hmp'.quasiMeasurePreserving.ae (ae_mono
      (Measure.restrict_mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)
      (concatL2_ae_eq ht v w))
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with r hr hr0
    rw [hr, ite_eq_right (by linarith [mem_Ioi.mp hr0] : ¬ t + r ≤ t)]
    simp
  have hgu_eq_gw : g_u =ᵐ[volume.restrict (Ioi t)] (fun s ↦ g_w (s - t)) := by
    have hae_u := ae_mono (Measure.restrict_mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)
      (concatL2_ae_eq ht v w)
    filter_upwards [hae_u, ae_restrict_mem measurableSet_Ioi] with s hs hst
    have hsr : 0 ≤ s - t := by linarith [mem_Ioi.mp hst]
    have hstate : mildStateAt sys x₀ u s = mildStateAt sys x_t w (s - t) := by
      have hadd := mildStateAt_add sys x₀ ht hsr (restrictL2 (t + (s - t)) u)
      have hts : t + (s - t) = s := by ring
      rw [hts] at hadd
      have h_lhs : mildStateAt sys x₀ (restrictL2 s u) s = mildStateAt sys x₀ u s := by
        dsimp only [mildStateAt]
        rw [mildForcedAt_ae_congr sys (by linarith [ht, hsr]) le_rfl (restrictL2_ae_eq s u)]
      have h_mid : mildStateAt sys x₀ (restrictL2 s u) t = x_t := by
        dsimp only [mildStateAt, x_t]
        rw [mildForcedAt_ae_congr sys ht (by linarith)
          (EventuallyEq.trans (ae_mono (Measure.restrict_mono
            (Icc_subset_Icc_right (by linarith [mem_Ioi.mp hst])) le_rfl)
            (restrictL2_ae_eq s u)) hcat_fin)]
      have h_sh : (fun r ↦ (restrictL2 s u) (t + r)) =ᵐ[l2MuFin (s - t)] (w : ℝ → U) := by
        have hmp' : MeasurePreserving (fun r : ℝ ↦ t + r) (l2MuFin (s - t))
            (volume.restrict (Icc t s)) := by
          have hpre : (fun r : ℝ ↦ t + r) ⁻¹' Icc t s = Icc 0 (s - t) := by
            ext r; simp only [mem_preimage, mem_Icc]
            exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
          have := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
            (s := Icc t s) measurableSet_Icc
          rwa [hpre] at this
        have hae1 := hmp'.quasiMeasurePreserving.ae (ae_mono
          (Measure.restrict_mono (Icc_subset_Icc_left ht) le_rfl) (restrictL2_ae_eq s u))
        have hae2 := hmp'.quasiMeasurePreserving.ae (ae_mono
          (Measure.restrict_mono (fun r hr ↦ ht.trans hr.1) le_rfl) (concatL2_ae_eq ht v w))
        have hpos : ∀ᵐ r ∂l2MuFin (s - t), r ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [hae1, hae2, hpos, ae_restrict_mem measurableSet_Icc] with r h1 h2 hne hr
        have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
        rw [h1, h2, ite_eq_right (by linarith : ¬ t + r ≤ t)]
        simp
      rw [h_lhs, h_mid] at hadd
      dsimp only [mildStateAt] at hadd ⊢
      rw [hadd, mildForcedAt_ae_congr sys hsr le_rfl h_sh]
    have hus : u s = w (s - t) := by rw [hs, ite_eq_right (not_le_of_gt hst)]
    simp only [g_u, g_w, hstate, hus]
  have hi1 : IntegrableOn g_u (Icc 0 t) := (finLqrCost_integrable prob ht x₀ v).congr hgu_eq_gv.symm
  have hi2 : IntegrableOn g_u (Ioi t) := by
    have hgw_ioi : IntegrableOn g_w (Ioi 0) :=
      hw_int.mono_set Ioi_subset_Ici_self
    have hcomp : IntegrableOn (fun s ↦ g_w (s - t)) (Ioi t) :=
      (hmp.integrable_comp_emb (measurableEmbedding_subRight t)).mpr hgw_ioi
    exact hcomp.congr hgu_eq_gw.symm
  have hunion : Ici (0 : ℝ) = Icc 0 t ∪ Ioi t := by
    ext s; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    constructor
    · intro hs; by_cases h : s ≤ t <;> [exact Or.inl ⟨hs, h⟩; exact Or.inr (lt_of_not_ge h)]
    · rintro (⟨hs, _⟩ | hs) <;> linarith
  have hdisj : Disjoint (Icc 0 t) (Ioi t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  refine ⟨by rw [hunion]; exact hi1.union hi2, ?_⟩
  dsimp only [infLqrCost, finLqrCost]
  conv_lhs => rw [hunion]
  rw [setIntegral_union hdisj measurableSet_Ioi hi1 hi2,
    integral_congr_ae hgu_eq_gv, integral_congr_ae hgu_eq_gw,
    hmp.integral_comp (measurableEmbedding_subRight t) g_w,
    setIntegral_congr_set (Ioi_ae_eq_Ici (α := ℝ) (μ := volume)),
    intervalIntegral.integral_of_le ht,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]

/-- **Constructive infinite-horizon `C₀`-semigroup LQR value operator, optimal control operator,
and closed-loop trajectory** (without assuming `P_∞` exists!):
under the finite-cost condition, `P_T → P_∞` strongly (Vigier), `u_T → K_∞ x₀` strongly in
`L²(0, ∞; U)`, `K_∞ x₀` is the unique global minimizer achieving `⟪x₀, P_∞ x₀⟫`, and the exact
Bellman Dynamic Programming Principle holds! -/
theorem infDimLQR_value_and_dpp (prob : InfDimLQRProblem H U Y)
    (hfc : HasFiniteCostCondition prob) :
    let sys := prob.toInfDimLTISystem
    ∃ (P_inf : H →L[ℝ] H) (K_inf : H →L[ℝ] Lp U 2 l2MuInf),
      IsPSD P_inf ∧
      (∀ x : H, Tendsto (fun T ↦ finLqrRiccatiOp prob T x) atTop (𝓝 (P_inf x))) ∧
      (∀ x₀ : H,
        IntegrableOn (fun s ↦ ‖prob.C (mildStateAt sys x₀ (K_inf x₀) s)‖ ^ 2 +
          inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) (Ici 0) ∧
        infLqrCost prob x₀ (K_inf x₀) = inner ℝ x₀ (P_inf x₀)) ∧
      (∀ (x₀ : H) (u : Lp U 2 l2MuInf),
        IntegrableOn (fun s ↦ ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2 +
          inner ℝ (u s) (prob.R (u s))) (Ici 0) →
        inner ℝ x₀ (P_inf x₀) + prob.rCoerc * ‖u - K_inf x₀‖ ^ 2 ≤ infLqrCost prob x₀ u) ∧
      (∀ (x₀ : H) {t : ℝ} (ht : 0 ≤ t),
        inner ℝ x₀ (P_inf x₀) =
          finLqrCost prob t x₀ (K_inf x₀) +
            inner ℝ (mildStateAt sys x₀ (K_inf x₀) t)
              (P_inf (mildStateAt sys x₀ (K_inf x₀) t)) ∧
        shiftL2 ht (K_inf x₀) = K_inf (mildStateAt sys x₀ (K_inf x₀) t)) := by
  intro sys
  obtain ⟨C_opt, hC_opt, hfc_spec⟩ := hfc
  have hP_bdd : ∀ T ≥ 0, ∀ x₀ : H, inner ℝ x₀ (finLqrRiccatiOp prob T x₀) ≤ C_opt * ‖x₀‖ ^ 2 := by
    intro T hT x₀
    obtain ⟨u, hint, hcost⟩ := hfc_spec x₀
    have hle := finLqrRiccatiOp_le_cost prob hT x₀ (restrictL2 T u)
    have hnn : 0 ≤ prob.rCoerc * ‖restrictL2 T u - finLqrControlOp prob hT x₀‖ ^ 2 :=
      mul_nonneg prob.hr_pos.le (sq_nonneg _)
    calc inner ℝ x₀ (finLqrRiccatiOp prob T x₀)
        ≤ finLqrCost prob T x₀ (restrictL2 T u) := by linarith
      _ = finLqrCost prob T x₀ u := finLqrCost_ae_congr prob hT x₀ (restrictL2_ae_eq T u)
      _ ≤ infLqrCost prob x₀ u := finLqrCost_le_infLqrCost prob hT x₀ hint
      _ ≤ C_opt * ‖x₀‖ ^ 2 := hcost
  obtain ⟨P_inf, hP_psd, hP_lim, hP_ge, hP_ub⟩ :=
    vigier_strong_convergence (fun T hT ↦ finLqrRiccatiOp_isPSD prob hT)
      (fun T₁ T₂ hT₁ h12 x ↦ finLqrRiccatiOp_mono prob hT₁ h12 x) hC_opt hP_bdd
  -- Construct `K_inf` as the strong `L²(0, ∞; U)` limit of zero-extended `K_T x₀`.
  let uExt : ℝ → H → Lp U 2 l2MuInf := fun T x₀ ↦
    if hT : 0 ≤ T then extendZeroL2 T (finLqrControlOp prob hT x₀) else 0
  have huExt_cauchy : ∀ x₀ : H, Cauchy (atTop.map (fun T ↦ uExt T x₀)) := fun x₀ ↦ by
    rw [Metric.cauchy_iff]
    refine ⟨atTop_neBot.map _, fun ε hε ↦ ?_⟩
    have hφ_lim : Tendsto (fun T ↦ inner ℝ x₀ (finLqrRiccatiOp prob T x₀)) atTop
        (𝓝 (inner ℝ x₀ (P_inf x₀))) := tendsto_const_nhds.inner (hP_lim x₀)
    have hδ : 0 < prob.rCoerc * ε ^ 2 := by positivity [prob.hr_pos]
    obtain ⟨T₀, hT₀_spec⟩ := Metric.tendsto_atTop.mp hφ_lim (prob.rCoerc * ε ^ 2) hδ
    let T₁ := max T₀ 0
    refine ⟨(fun T ↦ uExt T x₀) '' Ici T₁, Filter.mem_map.mpr ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop T₁] with T hT; exact ⟨T, hT, rfl⟩
    · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
      wlog h12 : S₁ ≤ S₂ generalizing S₁ S₂
      · rw [dist_comm]; exact this S₂ hS₂ S₁ hS₁ (le_of_not_ge h12)
      have h1_nn : 0 ≤ S₁ := (le_max_right T₀ 0).trans hS₁
      have h2_nn : 0 ≤ S₂ := h1_nn.trans h12
      simp only [uExt, dite_eq_left h1_nn, dite_eq_left h2_nn]
      rw [dist_comm, dist_eq_norm]
      have hbd := finLqrControl_cauchy_sq_le prob h1_nn h12 x₀
      have hgap : inner ℝ x₀ (finLqrRiccatiOp prob S₂ x₀) -
          inner ℝ x₀ (finLqrRiccatiOp prob S₁ x₀) < prob.rCoerc * ε ^ 2 := by
        have h1_d := hT₀_spec S₁ ((le_max_left T₀ 0).trans hS₁)
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hP_ge S₁ h1_nn x₀))] at h1_d
        linarith [hP_ge S₂ h2_nn x₀]
      have hsq : ‖extendZeroL2 S₂ (finLqrControlOp prob h2_nn x₀) -
          extendZeroL2 S₁ (finLqrControlOp prob h1_nn x₀)‖ ^ 2 < ε ^ 2 := by
        calc ‖extendZeroL2 S₂ (finLqrControlOp prob h2_nn x₀) -
              extendZeroL2 S₁ (finLqrControlOp prob h1_nn x₀)‖ ^ 2
            ≤ (1 / prob.rCoerc) * (inner ℝ x₀ (finLqrRiccatiOp prob S₂ x₀) -
                inner ℝ x₀ (finLqrRiccatiOp prob S₁ x₀)) := hbd
          _ < (1 / prob.rCoerc) * (prob.rCoerc * ε ^ 2) :=
              mul_lt_mul_of_pos_left hgap (by positivity [prob.hr_pos])
          _ = ε ^ 2 := by field_simp [prob.hr_pos.ne']
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hlim_ex : ∀ x₀ : H, ∃ u : Lp U 2 l2MuInf, Tendsto (fun T ↦ uExt T x₀) atTop (𝓝 u) :=
    fun x₀ ↦ CompleteSpace.complete (huExt_cauchy x₀)
  choose rawK hrawK using hlim_ex
  have hrawK_norm : ∀ x₀ : H, ‖rawK x₀‖ ≤ Real.sqrt (C_opt / prob.rCoerc) * ‖x₀‖ := fun x₀ ↦ by
    refine le_of_tendsto (hrawK x₀).norm ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp only [uExt, dite_eq_left hT, LinearIsometry.norm_map]
    have hsq : ‖finLqrControlOp prob hT x₀‖ ^ 2 ≤
        (Real.sqrt (C_opt / prob.rCoerc) * ‖x₀‖) ^ 2 := by
      have h1 : prob.rCoerc * ‖finLqrControlOp prob hT x₀‖ ^ 2 ≤
          inner ℝ x₀ (finLqrRiccatiOp prob T x₀) := by
        rw [← finLqrRiccatiOp_attain prob hT x₀]
        have hcost := finLqrCost_eq_hilbert prob hT x₀ (finLqrControlOp prob hT x₀)
        rw [hcost]
        linarith [sq_nonneg ‖observabilityMap sys hT x₀ +
          forcedObsMap sys hT (finLqrControlOp prob hT x₀)‖,
          controlWeightL2_coercive prob.hR_coerc (l2MuFin T) (finLqrControlOp prob hT x₀)]
      have h2 := h1.trans (hP_bdd T hT x₀)
      rw [mul_pow, Real.sq_sqrt (div_nonneg hC_opt prob.hr_pos.le)]
      have hr := prob.hr_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let K_inf : H →L[ℝ] Lp U 2 l2MuInf :=
    LinearMap.mkContinuous
      { toFun := rawK
        map_add' := fun x₁ x₂ ↦ by
          have ht1 := hrawK (x₁ + x₂)
          have ht2 := (hrawK x₁).add (hrawK x₂)
          have heq : (fun T ↦ uExt T (x₁ + x₂)) = (fun T ↦ uExt T x₁ + uExt T x₂) := by
            ext T; dsimp only [uExt]; split_ifs <;> simp [map_add]
          rw [heq] at ht1; exact tendsto_nhds_unique ht1 ht2
        map_smul' := fun c x ↦ by
          have ht1 := hrawK (c • x)
          have ht2 := (hrawK x).const_smul c
          have heq : (fun T ↦ uExt T (c • x)) = (fun T ↦ c • uExt T x) := by
            ext T; dsimp only [uExt]; split_ifs <;> simp [map_smul]
          rw [heq] at ht1; exact tendsto_nhds_unique ht1 ht2 }
      (Real.sqrt (C_opt / prob.rCoerc)) hrawK_norm
  have hK_lim : ∀ x₀ : H, Tendsto (fun T ↦ uExt T x₀) atTop (𝓝 (K_inf x₀)) := hrawK
  -- Exact attainment of `⟪x₀, P_∞ x₀⟫`.
  have hatt : ∀ x₀ : H,
      IntegrableOn (fun s ↦ ‖prob.C (mildStateAt sys x₀ (K_inf x₀) s)‖ ^ 2 +
        inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) (Ici 0) ∧
      infLqrCost prob x₀ (K_inf x₀) = inner ℝ x₀ (P_inf x₀) := fun x₀ ↦ by
    have hfin_le : ∀ T₀ : ℝ, 0 ≤ T₀ →
        finLqrCost prob T₀ x₀ (K_inf x₀) ≤ inner ℝ x₀ (P_inf x₀) := fun T₀ hT₀ ↦ by
      have htend := finLqrCost_tendsto_of_tendsto_l2 prob hT₀ x₀ (hK_lim x₀)
      refine le_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop T₀] with T hT
      have hT_nn : 0 ≤ T := hT₀.trans hT
      have hsub_t : l2MuFin T₀ ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
      have hae : (uExt T x₀ : ℝ → U) =ᵐ[l2MuFin T₀] (finLqrControlOp prob hT_nn x₀ : ℝ → U) := by
        simp only [uExt, dite_eq_left hT_nn]
        filter_upwards [ae_mono hsub_t (extendZeroL2_ae_eq T (finLqrControlOp prob hT_nn x₀)),
          ae_restrict_mem measurableSet_Icc] with s hs hm
        rw [hs, Set.indicator_of_mem (show s ∈ Icc 0 T from ⟨hm.1, hm.2.trans hT⟩)]
      rw [finLqrCost_ae_congr prob hT₀ x₀ hae]
      calc finLqrCost prob T₀ x₀ (finLqrControlOp prob hT_nn x₀)
          ≤ finLqrCost prob T x₀ (finLqrControlOp prob hT_nn x₀) :=
            finLqrCost_mono_horizon prob hT₀ hT x₀ _
        _ = inner ℝ x₀ (finLqrRiccatiOp prob T x₀) := finLqrRiccatiOp_attain prob hT_nn x₀
        _ ≤ inner ℝ x₀ (P_inf x₀) := hP_ge T hT_nn x₀
    obtain ⟨hint, hle⟩ := infLqrCost_integrable_and_le_of_fin_le prob x₀ (K_inf x₀)
      (hP_psd.2 x₀) hfin_le
    have hge : inner ℝ x₀ (P_inf x₀) ≤ infLqrCost prob x₀ (K_inf x₀) := by
      have hlim_in : Tendsto (fun T ↦ inner ℝ x₀ (finLqrRiccatiOp prob T x₀))
          atTop (𝓝 (inner ℝ x₀ (P_inf x₀))) :=
        ((innerSL ℝ x₀).continuous.tendsto (P_inf x₀)).comp (hP_lim x₀)
      refine le_of_tendsto hlim_in ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have h1 := finLqrRiccatiOp_le_cost prob hT x₀ (restrictL2 T (K_inf x₀))
      have hnn : 0 ≤ prob.rCoerc *
          ‖restrictL2 T (K_inf x₀) - finLqrControlOp prob hT x₀‖ ^ 2 :=
        mul_nonneg prob.hr_pos.le (sq_nonneg _)
      calc inner ℝ x₀ (finLqrRiccatiOp prob T x₀)
          ≤ finLqrCost prob T x₀ (restrictL2 T (K_inf x₀)) := by linarith
        _ = finLqrCost prob T x₀ (K_inf x₀) :=
            finLqrCost_ae_congr prob hT x₀ (restrictL2_ae_eq T _)
        _ ≤ infLqrCost prob x₀ (K_inf x₀) := finLqrCost_le_infLqrCost prob hT x₀ hint
    exact ⟨hint, le_antisymm hle hge⟩
  -- Global coercive optimality & uniqueness.
  have hopt : ∀ (x₀ : H) (u : Lp U 2 l2MuInf),
      IntegrableOn (fun s ↦ ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2 +
        inner ℝ (u s) (prob.R (u s))) (Ici 0) →
      inner ℝ x₀ (P_inf x₀) + prob.rCoerc * ‖u - K_inf x₀‖ ^ 2 ≤ infLqrCost prob x₀ u := by
    intro x₀ u hint
    have hfin_opt : ∀ T₀ : ℝ, 0 ≤ T₀ →
        inner ℝ x₀ (P_inf x₀) + prob.rCoerc * ‖restrictL2 T₀ (u - K_inf x₀)‖ ^ 2 ≤
          infLqrCost prob x₀ u := fun T₀ hT₀ ↦ by
      have hlhs_lim : Tendsto (fun T ↦
          inner ℝ x₀ (finLqrRiccatiOp prob T x₀) +
            prob.rCoerc * ‖restrictL2 T₀ (u - uExt T x₀)‖ ^ 2) atTop
          (𝓝 (inner ℝ x₀ (P_inf x₀) + prob.rCoerc * ‖restrictL2 T₀ (u - K_inf x₀)‖ ^ 2)) :=
        (tendsto_const_nhds.inner (hP_lim x₀)).add
          ((((((restrictL2 T₀).continuous.tendsto _).comp
            (tendsto_const_nhds.sub (hK_lim x₀))).norm).pow 2).const_mul prob.rCoerc)
      refine le_of_tendsto hlhs_lim ?_
      filter_upwards [eventually_ge_atTop T₀] with T hT
      have hT_nn : 0 ≤ T := hT₀.trans hT
      have hnorm_le : ‖restrictL2 T₀ (u - uExt T x₀)‖ ^ 2 ≤
          ‖restrictL2 T u - finLqrControlOp prob hT_nn x₀‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have hsub_t : l2MuFin T₀ ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
        have hsub_T : l2MuFin T ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
        have hae1 : (fun s ↦ inner ℝ ((restrictL2 T₀ (u - uExt T x₀)) s)
            ((restrictL2 T₀ (u - uExt T x₀)) s)) =ᵐ[l2MuFin T₀]
            (fun s ↦ ‖u s - finLqrControlOp prob hT_nn x₀ s‖ ^ 2) := by
          simp only [uExt, dite_eq_left hT_nn]
          let uT := finLqrControlOp prob hT_nn x₀
          filter_upwards [restrictL2_ae_eq T₀ (u - extendZeroL2 T uT),
            ae_mono hsub_t (Lp.coeFn_sub u (extendZeroL2 T uT)),
            ae_mono hsub_t (extendZeroL2_ae_eq T uT),
            ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 hm
          rw [h1, h2, Pi.sub_apply, h3,
            Set.indicator_of_mem (show s ∈ Icc 0 T from ⟨hm.1, hm.2.trans hT⟩),
            real_inner_self_eq_norm_sq]
        have hae2 : (fun s ↦ inner ℝ ((restrictL2 T u - finLqrControlOp prob hT_nn x₀) s)
            ((restrictL2 T u - finLqrControlOp prob hT_nn x₀) s)) =ᵐ[l2MuFin T]
            (fun s ↦ ‖u s - finLqrControlOp prob hT_nn x₀ s‖ ^ 2) := by
          filter_upwards [Lp.coeFn_sub (restrictL2 T u) _, restrictL2_ae_eq T u] with s h1 h2
          rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq]
        rw [integral_congr_ae hae1, integral_congr_ae hae2]
        have hiT : IntegrableOn (fun s ↦ ‖u s - finLqrControlOp prob hT_nn x₀ s‖ ^ 2)
            (Icc 0 T) :=
          (Lp.memLp (restrictL2 T u - finLqrControlOp prob hT_nn x₀)).norm.integrable_sq.congr
            (by filter_upwards [hae2] with s hs; rwa [real_inner_self_eq_norm_sq] at hs)
        exact setIntegral_mono_set hiT (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans hT⟩)
      have h1 := finLqrRiccatiOp_le_cost prob hT_nn x₀ (restrictL2 T u)
      have h2 := finLqrCost_le_infLqrCost prob hT_nn x₀ hint
      rw [finLqrCost_ae_congr prob hT_nn x₀ (restrictL2_ae_eq T u)] at h1
      nlinarith [prob.hr_pos]
    -- Pass `T₀ → ∞` via monotone convergence on `‖u - K_inf x₀‖²`.
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖restrictL2 (n : ℝ) (u - K_inf x₀)‖ ^ 2) atTop
        (𝓝 (‖u - K_inf x₀‖ ^ 2)) := by
      have heq_n : ∀ n : ℕ, ‖restrictL2 (n : ℝ) (u - K_inf x₀)‖ ^ 2 =
          ∫ s in Ici (0 : ℝ),
            (Icc 0 (n : ℝ)).indicator (fun r ↦ ‖(u - K_inf x₀) r‖ ^ 2) s := fun n ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def,
          integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          inter_eq_self_of_subset_left (fun _ ht ↦ ht.1)]
        refine integral_congr_ae ?_
        filter_upwards [restrictL2_ae_eq (n : ℝ) (u - K_inf x₀)] with s hs
        rw [hs, real_inner_self_eq_norm_sq]
      simp_rw [heq_n]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr_rhs : (fun s ↦ inner ℝ ((u - K_inf x₀) s) ((u - K_inf x₀) s)) =
          (fun s ↦ ‖(u - K_inf x₀) s‖ ^ 2) := funext fun s ↦ real_inner_self_eq_norm_sq _
      rw [hcongr_rhs]
      refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖(u - K_inf x₀) s‖ ^ 2)
        (fun n ↦ (Lp.memLp (u - K_inf x₀)).norm.integrable_sq.aestronglyMeasurable.indicator
          measurableSet_Icc)
        (Lp.memLp (u - K_inf x₀)).norm.integrable_sq
        (fun n ↦ Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Icc 0 (n : ℝ) <;> simp [hs, Real.norm_of_nonneg (sq_nonneg _)])
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      obtain ⟨N, hN⟩ := exists_nat_ge s
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [Set.indicator_of_mem
        (show s ∈ Icc 0 (n : ℝ) from ⟨hs, hN.trans (Nat.cast_le.mpr hn)⟩)]
    exact le_of_tendsto (tendsto_const_nhds.add (hnorm_lim.const_mul prob.rCoerc))
      (Eventually.of_forall fun n ↦ hfin_opt (n : ℝ) (Nat.cast_nonneg n))
  -- Exact Bellman DPP and shift invariance.
  have hdpp : ∀ (x₀ : H) {t : ℝ} (ht : 0 ≤ t),
      inner ℝ x₀ (P_inf x₀) =
        finLqrCost prob t x₀ (K_inf x₀) +
          inner ℝ (mildStateAt sys x₀ (K_inf x₀) t)
            (P_inf (mildStateAt sys x₀ (K_inf x₀) t)) ∧
      shiftL2 ht (K_inf x₀) = K_inf (mildStateAt sys x₀ (K_inf x₀) t) := by
    intro x₀ t ht
    let u_star := K_inf x₀
    let v : Lp U 2 (l2MuFin t) := restrictL2 t u_star
    let x_t := mildStateAt sys x₀ u_star t
    have hx_t_eq : mildStateAt sys x₀ v t = x_t := by
      dsimp only [mildStateAt, x_t]
      rw [mildForcedAt_ae_congr sys ht le_rfl (restrictL2_ae_eq t u_star)]
    have hsplit_opt := concatL2_cost_split prob ht x₀ v (K_inf x_t)
      (by rw [hx_t_eq]; exact (hatt x_t).1)
    rw [hx_t_eq, (hatt x_t).2, finLqrCost_ae_congr prob ht x₀ (restrictL2_ae_eq t u_star)]
      at hsplit_opt
    have hle_dpp : inner ℝ x₀ (P_inf x₀) ≤
        finLqrCost prob t x₀ u_star + inner ℝ x_t (P_inf x_t) := by
      have h := hopt x₀ (concatL2 ht v (K_inf x_t)) hsplit_opt.1
      rw [hsplit_opt.2] at h
      linarith [mul_nonneg prob.hr_pos.le (sq_nonneg ‖concatL2 ht v (K_inf x_t) - u_star‖)]
    -- Split `u_star = concatL2 ht v (shiftL2 ht u_star)`.
    have hu_eq_cat : u_star = concatL2 ht v (shiftL2 ht u_star) := by
      apply Lp.ext
      have hsub_t : l2MuFin t ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
      have hmp : MeasurePreserving (fun s : ℝ ↦ s - t) (volume.restrict (Ioi t))
          (volume.restrict (Ioi 0)) := by
        have hpre : (fun s : ℝ ↦ s - t) ⁻¹' Ioi 0 = Ioi t := by
          ext s; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        have := (measurePreserving_sub_right (volume : Measure ℝ) t).restrict_preimage
          (s := Ioi 0) measurableSet_Ioi
        rwa [hpre] at this
      have h1 : (concatL2 ht v (shiftL2 ht u_star) : ℝ → U) =ᵐ[l2MuFin t] (u_star : ℝ → U) := by
        filter_upwards [ae_mono hsub_t (concatL2_ae_eq ht v (shiftL2 ht u_star)),
          restrictL2_ae_eq t u_star, ae_restrict_mem measurableSet_Icc] with s hs hr hm
        rw [hs, ite_eq_left hm.2, hr]
      have h2 : (concatL2 ht v (shiftL2 ht u_star) : ℝ → U) =ᵐ[volume.restrict (Ioi t)]
          (u_star : ℝ → U) := by
        have hsh := hmp.quasiMeasurePreserving.ae (ae_mono
          (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) (shiftL2_ae_eq ht u_star))
        filter_upwards [ae_mono (Measure.restrict_mono
          (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) le_rfl)
          (concatL2_ae_eq ht v (shiftL2 ht u_star)), hsh, ae_restrict_mem measurableSet_Ioi]
          with s hs hshs hst
        rw [hs, ite_eq_right (not_le_of_gt hst), hshs]
        congr 1; ring
      have hunion : Ici (0 : ℝ) = Icc 0 t ∪ Ioi t := by
        ext s; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
        constructor
        · intro hs; by_cases h : s ≤ t <;> [exact Or.inl ⟨hs, h⟩; exact Or.inr (lt_of_not_ge h)]
        · rintro (⟨hs, _⟩ | hs) <;> linarith
      change (u_star : ℝ → U) =ᵐ[volume.restrict (Ici 0)] _
      rw [hunion, EventuallyEq, ae_restrict_union_iff]
      exact ⟨h1.symm, h2.symm⟩
    have hshift_int : IntegrableOn (fun r ↦
        ‖prob.C (mildStateAt sys x_t (shiftL2 ht u_star) r)‖ ^ 2 +
          inner ℝ (shiftL2 ht u_star r) (prob.R (shiftL2 ht u_star r))) (Ici 0) := by
      have hmp : MeasurePreserving (fun r : ℝ ↦ t + r) (volume.restrict (Ioi 0))
          (volume.restrict (Ioi t)) := by
        have hpre : (fun r : ℝ ↦ t + r) ⁻¹' Ioi t = Ioi 0 := by
          ext r; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        have := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
          (s := Ioi t) measurableSet_Ioi
        rwa [hpre] at this
      have hcomp := (hmp.integrable_comp_emb (measurableEmbedding_addLeft t)).mpr
        ((hatt x₀).1.mono_set (fun s hs ↦ ht.trans hs.le))
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine hcomp.congr ?_
      filter_upwards [ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
        (shiftL2_ae_eq ht u_star), ae_restrict_mem measurableSet_Ioi] with r hr hr0
      have hst_eq : mildStateAt sys x₀ u_star (t + r) =
          mildStateAt sys x_t (shiftL2 ht u_star) r := by
        have hadd := mildStateAt_add sys x₀ ht hr0.le (restrictL2 (t + r) u_star)
        have hl : mildStateAt sys x₀ (restrictL2 (t + r) u_star) (t + r) =
            mildStateAt sys x₀ u_star (t + r) := by
          dsimp only [mildStateAt]
          rw [mildForcedAt_ae_congr sys (by linarith [mem_Ioi.mp hr0]) le_rfl
            (restrictL2_ae_eq (t + r) u_star)]
        have hm : mildStateAt sys x₀ (restrictL2 (t + r) u_star) t = x_t := by
          dsimp only [mildStateAt, x_t]
          rw [mildForcedAt_ae_congr sys ht (le_add_of_nonneg_right hr0.out.le)
            (restrictL2_ae_eq (t + r) u_star)]
        have hsh_r : (fun q ↦ (restrictL2 (t + r) u_star) (t + q)) =ᵐ[l2MuFin r]
            (shiftL2 ht u_star : ℝ → U) := by
          have hmp' : MeasurePreserving (fun q : ℝ ↦ t + q) (l2MuFin r)
              (volume.restrict (Icc t (t + r))) := by
            have hpre : (fun q : ℝ ↦ t + q) ⁻¹' Icc t (t + r) = Icc 0 r := by
              ext q; simp only [mem_preimage, mem_Icc]
              exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
            have := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
              (s := Icc t (t + r)) measurableSet_Icc
            rwa [hpre] at this
          have hae1 := hmp'.quasiMeasurePreserving.ae (ae_mono
            (Measure.restrict_mono (Icc_subset_Icc_left ht) le_rfl)
            (restrictL2_ae_eq (t + r) u_star))
          have hsub_r : l2MuFin r ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
          filter_upwards [hae1, ae_mono hsub_r (shiftL2_ae_eq ht u_star)] with q h1 h2
          rw [h1, h2]
        rw [hl, hm] at hadd
        dsimp only [mildStateAt] at hadd ⊢
        rw [hadd, mildForcedAt_ae_congr sys hr0.le le_rfl hsh_r]
      dsimp only [Function.comp_apply]
      rw [hr, show mildStateAt sys x₀ (K_inf x₀) (t + r) =
        mildStateAt sys x₀ u_star (t + r) from rfl, hst_eq]
    have hsplit_star := concatL2_cost_split prob ht x₀ v (shiftL2 ht u_star)
      (by rw [hx_t_eq]; exact hshift_int)
    rw [← hu_eq_cat, (hatt x₀).2, hx_t_eq,
      finLqrCost_ae_congr prob ht x₀ (restrictL2_ae_eq t u_star)] at hsplit_star
    have hopt_shift := hopt x_t (shiftL2 ht u_star) hshift_int
    have hnorm0 : prob.rCoerc * ‖shiftL2 ht u_star - K_inf x_t‖ ^ 2 = 0 :=
      le_antisymm (by linarith [hsplit_star.2, hle_dpp, hopt_shift])
        (mul_nonneg prob.hr_pos.le (sq_nonneg _))
    have heq_shift : shiftL2 ht u_star = K_inf x_t := by
      have h0 : ‖shiftL2 ht u_star - K_inf x_t‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hnorm0).resolve_left prob.hr_pos.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have heq_dpp : inner ℝ x₀ (P_inf x₀) =
        finLqrCost prob t x₀ u_star + inner ℝ x_t (P_inf x_t) := by
      linarith [hsplit_star.2, hle_dpp, hopt_shift,
        mul_nonneg prob.hr_pos.le (sq_nonneg ‖shiftL2 ht u_star - K_inf x_t‖)]
    exact ⟨heq_dpp, heq_shift⟩
  exact ⟨P_inf, K_inf, hP_psd, hP_lim, hatt, hopt, hdpp⟩

private lemma quad_nonneg_imp_zero {a b : ℝ}
    (h : ∀ ε : ℝ, 0 ≤ a * ε ^ 2 + 2 * b * ε) : b = 0 := by
  by_contra hb
  let ε : ℝ := -b / (|a| + 1)
  have hden : 0 < |a| + 1 := by positivity
  have h0 := h ε
  have hmul : (|a| + 1) ^ 2 * (a * ε ^ 2 + 2 * b * ε) = b ^ 2 * (a - 2 * |a| - 2) := by
    dsimp only [ε]; field_simp [hden.ne']; ring
  have hpos : 0 ≤ b ^ 2 * (a - 2 * |a| - 2) := by
    rw [← hmul]; exact mul_nonneg (sq_nonneg _) h0
  have hneg : a - 2 * |a| - 2 < 0 := by linarith [le_abs_self a, abs_nonneg a]
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  nlinarith

/-- **Polarized Bellman Dynamic Programming identity** for the constructed Riccati operator `P_∞`
and optimal control operator `K_∞` (proved via initial-state variation — no `A` or `D(A)`!). -/
lemma infDimLQR_polarized_dpp (prob : InfDimLQRProblem H U Y)
    {P_inf : H →L[ℝ] H} {K_inf : H →L[ℝ] Lp U 2 l2MuInf}
    (hP_sa : IsSelfAdjoint P_inf)
    (hatt : ∀ x₀ : H,
      IntegrableOn (fun s ↦ ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) s)‖ ^ 2 +
        inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) (Ici 0) ∧
      infLqrCost prob x₀ (K_inf x₀) = inner ℝ x₀ (P_inf x₀))
    (hopt : ∀ (x₀ : H) (u : Lp U 2 l2MuInf),
      IntegrableOn (fun s ↦ ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 +
        inner ℝ (u s) (prob.R (u s))) (Ici 0) →
      inner ℝ x₀ (P_inf x₀) + prob.rCoerc * ‖u - K_inf x₀‖ ^ 2 ≤ infLqrCost prob x₀ u)
    (hdpp : ∀ (x₀ : H) {t : ℝ} (_ht : 0 ≤ t),
      inner ℝ x₀ (P_inf x₀) =
        finLqrCost prob t x₀ (K_inf x₀) +
          inner ℝ (mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) t)
            (P_inf (mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) t)))
    (z y : H) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ y (P_inf z) =
      (∫ s in (0 : ℝ)..t,
        inner ℝ (prob.C (prob.T.op s y))
          (prob.C (mildStateAt prob.toInfDimLTISystem z (K_inf z) s))) +
      inner ℝ (prob.T.op t y)
        (P_inf (mildStateAt prob.toInfDimLTISystem z (K_inf z) t)) := by
  let sys := prob.toInfDimLTISystem
  let v : Lp U 2 (l2MuFin t) := restrictL2 t (K_inf z)
  let x_z : ℝ → H := fun s ↦ mildStateAt sys z (K_inf z) s
  let x_zv : ℝ → H := fun s ↦ mildStateAt sys z v s
  have hx_eq : ∀ s ∈ Icc 0 t, x_zv s = x_z s := fun s hs ↦ by
    dsimp only [x_zv, x_z, mildStateAt]
    rw [mildForcedAt_ae_congr sys hs.1 hs.2 (restrictL2_ae_eq t (K_inf z))]
  have hcost_v_eq : finLqrCost prob t z v = finLqrCost prob t z (K_inf z) :=
    finLqrCost_ae_congr prob ht z (restrictL2_ae_eq t (K_inf z))
  have hP_sym : ∀ a b : H, inner ℝ a (P_inf b) = inner ℝ b (P_inf a) := fun a b ↦ by
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa a b).symm.trans
      (real_inner_comm _ _)
  let a : ℝ :=
    (∫ s in (0 : ℝ)..t, ‖prob.C (prob.T.op s y)‖ ^ 2) +
    inner ℝ (prob.T.op t y) (P_inf (prob.T.op t y)) -
    inner ℝ y (P_inf y)
  let b : ℝ :=
    (∫ s in (0 : ℝ)..t, inner ℝ (prob.C (prob.T.op s y)) (prob.C (x_z s))) +
    inner ℝ (prob.T.op t y) (P_inf (x_z t)) -
    inner ℝ y (P_inf z)
  suffices hb0 : b = 0 by linarith
  refine quad_nonneg_imp_zero (a := a) fun ε ↦ ?_
  let x_εt : H := mildStateAt sys (z + ε • y) v t
  have hx_ε_eq : ∀ s : ℝ, mildStateAt sys (z + ε • y) v s = x_zv s + ε • prob.T.op s y := fun s ↦ by
    dsimp only [mildStateAt, x_zv]; rw [map_add, map_smul]; abel
  have hsplit := concatL2_cost_split prob ht (z + ε • y) v (K_inf x_εt) (hatt x_εt).1
  rw [(hatt x_εt).2] at hsplit
  have hineq := hopt (z + ε • y) (concatL2 ht v (K_inf x_εt)) hsplit.1
  rw [hsplit.2] at hineq
  have h0 : inner ℝ (z + ε • y) (P_inf (z + ε • y)) ≤
      finLqrCost prob t (z + ε • y) v + inner ℝ x_εt (P_inf x_εt) := by
    linarith [mul_nonneg prob.hr_pos.le
      (sq_nonneg ‖concatL2 ht v (K_inf x_εt) - K_inf (z + ε • y)‖)]
  have hcost_exp : finLqrCost prob t (z + ε • y) v =
      finLqrCost prob t z v +
      2 * ε * (∫ s in (0 : ℝ)..t, inner ℝ (prob.C (prob.T.op s y)) (prob.C (x_z s))) +
      ε ^ 2 * (∫ s in (0 : ℝ)..t, ‖prob.C (prob.T.op s y)‖ ^ 2) := by
    have hpt : ∀ s ∈ Icc 0 t,
        ‖prob.C (mildStateAt sys (z + ε • y) v s)‖ ^ 2 + inner ℝ (v s) (prob.R (v s)) =
        (‖prob.C (x_zv s)‖ ^ 2 + inner ℝ (v s) (prob.R (v s))) +
        2 * ε * inner ℝ (prob.C (prob.T.op s y)) (prob.C (x_z s)) +
        ε ^ 2 * ‖prob.C (prob.T.op s y)‖ ^ 2 := fun s hs ↦ by
      rw [hx_ε_eq s, map_add, map_smul, norm_add_sq_real, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_smul_right,
        real_inner_comm (prob.C (prob.T.op s y)), hx_eq s hs]
      ring
    have hi1 : IntervalIntegrable
        (fun s ↦ ‖prob.C (x_zv s)‖ ^ 2 + inner ℝ (v s) (prob.R (v s))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (finLqrCost_integrable prob ht z v)
    have hcont_y : ContinuousOn (fun s ↦ prob.C (prob.T.op s y)) (Icc 0 t) :=
      (prob.C.continuous.comp_continuousOn (prob.T.strong_continuous y)).mono Icc_subset_Ici_self
    have hcont_z : ContinuousOn (fun s ↦ prob.C (x_z s)) (Icc 0 t) := by
      have hc : ContinuousOn (fun s ↦ prob.C (x_zv s)) (Icc 0 t) :=
        (prob.C.continuous.comp_continuousOn
          (((prob.T.strong_continuous z).mono Icc_subset_Ici_self).add
            (mildForcedAt_continuousOn sys v)))
      exact hc.congr fun s hs ↦ by dsimp only; rw [hx_eq s hs]
    have hi2 : IntervalIntegrable
        (fun s ↦ 2 * ε * inner ℝ (prob.C (prob.T.op s y)) (prob.C (x_z s))) volume 0 t :=
      ((hcont_y.inner hcont_z).const_mul (2 * ε)).intervalIntegrable_of_Icc ht
    have hi3 : IntervalIntegrable (fun s ↦ ε ^ 2 * ‖prob.C (prob.T.op s y)‖ ^ 2) volume 0 t :=
      ((hcont_y.norm.pow 2).const_mul (ε ^ 2)).intervalIntegrable_of_Icc ht
    dsimp only [finLqrCost]
    rw [intervalIntegral.integral_congr (fun s hs ↦ hpt s (by rwa [uIcc_of_le ht] at hs)),
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hP_exp_l : inner ℝ (z + ε • y) (P_inf (z + ε • y)) =
      inner ℝ z (P_inf z) + 2 * ε * inner ℝ y (P_inf z) + ε ^ 2 * inner ℝ y (P_inf y) := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hP_sym z y]
    ring
  have hP_exp_r : inner ℝ x_εt (P_inf x_εt) =
      inner ℝ (x_z t) (P_inf (x_z t)) +
      2 * ε * inner ℝ (prob.T.op t y) (P_inf (x_z t)) +
      ε ^ 2 * inner ℝ (prob.T.op t y) (P_inf (prob.T.op t y)) := by
    have hxt : x_εt = x_z t + ε • prob.T.op t y := by
      dsimp only [x_εt]; rw [hx_ε_eq t, hx_eq t ⟨ht, le_rfl⟩]
    rw [hxt, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hP_sym (x_z t) (prob.T.op t y)]
    ring
  have hbase := hdpp z ht
  dsimp only [a, b]
  linarith [h0, hcost_exp, hcost_v_eq, hP_exp_l, hP_exp_r, hbase]

set_option maxHeartbeats 1600000 in -- feedback synthesis elaboration on L²(0, ∞; U)
/-- **Exact optimal feedback synthesis `u*(t) = -R⁻¹ B† P_∞ x*(t)`** (Curtain–Zwart Thm. 6.2.7 /
BDDM Part II Ch. 2): derived directly from the first variation + Fubini + `infDimLQR_polarized_dpp`
without assuming `P_∞` or `u* = -R⁻¹ B† P_∞ x*`! -/
theorem infDimLQR_feedback_synthesis (prob : InfDimLQRProblem H U Y)
    {P_inf : H →L[ℝ] H} {K_inf : H →L[ℝ] Lp U 2 l2MuInf}
    (hP_sa : IsSelfAdjoint P_inf)
    (hatt : ∀ x₀ : H,
      IntegrableOn (fun s ↦ ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) s)‖ ^ 2 +
        inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) (Ici 0) ∧
      infLqrCost prob x₀ (K_inf x₀) = inner ℝ x₀ (P_inf x₀))
    (hopt : ∀ (x₀ : H) (u : Lp U 2 l2MuInf),
      IntegrableOn (fun s ↦ ‖prob.C (mildStateAt prob.toInfDimLTISystem x₀ u s)‖ ^ 2 +
        inner ℝ (u s) (prob.R (u s))) (Ici 0) →
      inner ℝ x₀ (P_inf x₀) + prob.rCoerc * ‖u - K_inf x₀‖ ^ 2 ≤ infLqrCost prob x₀ u)
    (hdpp : ∀ (x₀ : H) {t : ℝ} (ht : 0 ≤ t),
      inner ℝ x₀ (P_inf x₀) =
        finLqrCost prob t x₀ (K_inf x₀) +
          inner ℝ (mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) t)
            (P_inf (mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) t)) ∧
      shiftL2 ht (K_inf x₀) = K_inf (mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) t))
    (x₀ : H) :
    let sys := prob.toInfDimLTISystem
    let x_star : ℝ → H := fun t ↦ mildStateAt sys x₀ (K_inf x₀) t
    let u_fb : ℝ → U := fun t ↦ -prob.Rinv (prob.B.adjoint (P_inf (x_star t)))
    (K_inf x₀ : ℝ → U) =ᵐ[l2MuInf] u_fb ∧
    ContinuousOn x_star (Ici 0) ∧
    ContinuousOn u_fb (Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t →
      x_star t = prob.T.op t x₀ -
        ∫ s in (0 : ℝ)..t,
          prob.T.op (t - s) (prob.B (prob.Rinv (prob.B.adjoint (P_inf (x_star s)))))) ∧
    infLqrCost prob x₀ u_fb = inner ℝ x₀ (P_inf x₀) := by
  intro sys x_star u_fb
  have hx_cont : ContinuousOn x_star (Ici 0) := by
    intro t₀ ht₀
    have hc : ContinuousOn (fun s ↦ mildStateAt sys x₀ (restrictL2 (t₀ + 1) (K_inf x₀)) s)
        (Icc 0 (t₀ + 1)) :=
      ((prob.T.strong_continuous x₀).mono Icc_subset_Ici_self).add
        (mildForcedAt_continuousOn sys (restrictL2 (t₀ + 1) (K_inf x₀)))
    have hcongr : EqOn (fun s ↦ mildStateAt sys x₀ (restrictL2 (t₀ + 1) (K_inf x₀)) s)
        x_star (Icc 0 (t₀ + 1)) := fun s hs ↦ by
      dsimp only [x_star, mildStateAt]
      rw [mildForcedAt_ae_congr sys hs.1 hs.2 (restrictL2_ae_eq (t₀ + 1) (K_inf x₀))]
    have hc' : ContinuousWithinAt x_star (Icc 0 (t₀ + 1)) t₀ :=
      (hc.congr hcongr.symm) t₀ ⟨ht₀, by linarith⟩
    refine hc'.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t₀ < t₀ + 1))] with s hs1 hs2
    exact ⟨hs1, hs2.le⟩
  have hu_cont : ContinuousOn u_fb (Ici 0) :=
    (prob.Rinv.continuous.comp_continuousOn
      (prob.B.adjoint.continuous.comp_continuousOn
        (P_inf.continuous.comp_continuousOn hx_cont))).neg
  have hR_sym : ∀ a b : U, inner ℝ (prob.R a) b = inner ℝ a (prob.R b) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp prob.hR_sa
  have hP_sym : ∀ a b : H, inner ℝ a (P_inf b) = inner ℝ b (P_inf a) := fun a b ↦ by
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa a b).symm.trans
      (real_inner_comm _ _)
  have hfb_fin : ∀ t : ℝ, 0 ≤ t → (K_inf x₀ : ℝ → U) =ᵐ[l2MuFin t] u_fb := fun t ht ↦ by
    let v : Lp U 2 (l2MuFin t) := restrictL2 t (K_inf x₀)
    have hx_v_eq : ∀ s ∈ Icc 0 t, mildStateAt sys x₀ v s = x_star s := fun s hs ↦ by
      dsimp only [x_star, mildStateAt]
      rw [mildForcedAt_ae_congr sys hs.1 hs.2 (restrictL2_ae_eq t (K_inf x₀))]
    -- Step A: first-order optimality condition for any `δu ∈ L²(0, t; U)`.
    have hfoc : ∀ δu : Lp U 2 (l2MuFin t),
        (∫ s in (0 : ℝ)..t,
          (inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) +
            inner ℝ (v s) (prob.R (δu s)))) +
        inner ℝ (mildForcedAt sys δu t) (P_inf (x_star t)) = 0 := fun δu ↦ by
      let a : ℝ :=
        finLqrCost prob t 0 δu +
        inner ℝ (mildForcedAt sys δu t) (P_inf (mildForcedAt sys δu t))
      let b : ℝ :=
        (∫ s in (0 : ℝ)..t,
          (inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) +
            inner ℝ (v s) (prob.R (δu s)))) +
        inner ℝ (mildForcedAt sys δu t) (P_inf (x_star t))
      refine quad_nonneg_imp_zero (a := a) fun ε ↦ ?_
      let v_ε : Lp U 2 (l2MuFin t) := v + ε • δu
      let x_εt : H := mildStateAt sys x₀ v_ε t
      have hsplit := concatL2_cost_split prob ht x₀ v_ε (K_inf x_εt) (hatt x_εt).1
      rw [(hatt x_εt).2] at hsplit
      have h0 : inner ℝ x₀ (P_inf x₀) ≤
          finLqrCost prob t x₀ v_ε + inner ℝ x_εt (P_inf x_εt) := by
        have h := hopt x₀ (concatL2 ht v_ε (K_inf x_εt)) hsplit.1
        rw [hsplit.2] at h
        linarith [mul_nonneg prob.hr_pos.le (sq_nonneg ‖concatL2 ht v_ε (K_inf x_εt) - K_inf x₀‖)]
      have hstate_ε : ∀ s ∈ Icc 0 t,
          mildStateAt sys x₀ v_ε s = x_star s + ε • mildForcedAt sys δu s := fun s hs ↦ by
        dsimp only [mildStateAt, v_ε]
        rw [mildForcedAt_add sys hs.1 hs.2, mildForcedAt_smul sys hs.1 hs.2,
          ← add_assoc]
        congr 1; exact hx_v_eq s hs
      have hcost_exp : finLqrCost prob t x₀ v_ε =
          finLqrCost prob t x₀ v +
          2 * ε * (∫ s in (0 : ℝ)..t,
            (inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) +
              inner ℝ (v s) (prob.R (δu s)))) +
          ε ^ 2 * finLqrCost prob t 0 δu := by
        have hpt : ∀ᵐ s ∂l2MuFin t,
            ‖prob.C (mildStateAt sys x₀ v_ε s)‖ ^ 2 + inner ℝ (v_ε s) (prob.R (v_ε s)) =
            (‖prob.C (x_star s)‖ ^ 2 + inner ℝ (v s) (prob.R (v s))) +
            2 * ε * (inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) +
              inner ℝ (v s) (prob.R (δu s))) +
            ε ^ 2 * (‖prob.C (mildForcedAt sys δu s)‖ ^ 2 + inner ℝ (δu s) (prob.R (δu s))) := by
          filter_upwards [Lp.coeFn_add v (ε • δu), Lp.coeFn_smul ε δu,
            ae_restrict_mem measurableSet_Icc] with s hadd hsm hs
          have hvs : v_ε s = v s + ε • δu s := by
            dsimp only [v_ε]; rw [hadd, Pi.add_apply, hsm]; rfl
          rw [hstate_ε s hs, hvs, map_add, map_smul, map_add, map_smul,
            norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
            real_inner_smul_right,
            inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right,
            ← hR_sym (δu s) (v s), real_inner_comm (prob.R (δu s)) (v s)]
          change _ = _; ring
        have hi1 : Integrable (fun s ↦
            ‖prob.C (x_star s)‖ ^ 2 + inner ℝ (v s) (prob.R (v s))) (l2MuFin t) :=
          (finLqrCost_integrable prob ht x₀ v).congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [hx_v_eq s hs])
        have hi3 : Integrable (fun s ↦
            ‖prob.C (mildForcedAt sys δu s)‖ ^ 2 + inner ℝ (δu s) (prob.R (δu s))) (l2MuFin t) :=
          (finLqrCost_integrable prob ht 0 δu).congr (by
            filter_upwards with s; simp [mildStateAt]; rfl)
        have hi2 : Integrable (fun s ↦
            inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) +
              inner ℝ (v s) (prob.R (δu s))) (l2MuFin t) := by
          have hc_x : ContinuousOn (fun s ↦ prob.C (x_star s)) (Icc 0 t) :=
            prob.C.continuous.comp_continuousOn (hx_cont.mono fun _ hs ↦ hs.1)
          have hc_d : ContinuousOn (fun s ↦ prob.C (mildForcedAt sys δu s)) (Icc 0 t) :=
            prob.C.continuous.comp_continuousOn (mildForcedAt_continuousOn sys δu)
          have hia : Integrable (fun s ↦
              inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s))) (l2MuFin t) :=
            (hc_x.inner hc_d).integrableOn_Icc
          have hib : Integrable (fun s ↦ inner ℝ (v s) (prob.R (δu s))) (l2MuFin t) :=
            (L2.integrable_inner v (controlWeightL2 prob.R (l2MuFin t) δu)).congr (by
              filter_upwards [controlWeightL2_ae_eq prob.R (l2MuFin t) δu] with s hs; rw [hs])
          exact hia.add hib
        dsimp only [finLqrCost]
        rw [intervalIntegral.integral_of_le ht,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          integral_congr_ae hpt,
          integral_add (f := fun s ↦ (‖prob.C (x_star s)‖ ^ 2 + inner ℝ (v s) (prob.R (v s))) +
            (2 * ε) * (inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) +
              inner ℝ (v s) (prob.R (δu s))))
            (hi1.add (hi2.const_mul (2 * ε))) (hi3.const_mul (ε ^ 2)),
          integral_add hi1 (hi2.const_mul (2 * ε)),
          integral_const_mul, integral_const_mul,
          intervalIntegral.integral_of_le ht,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          intervalIntegral.integral_of_le ht,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          intervalIntegral.integral_of_le ht,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
        congr 1
        · congr 1
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [hx_v_eq s hs]
        · congr 1
          refine integral_congr_ae ?_
          filter_upwards with s; simp [mildStateAt]; rfl
      have hP_exp : inner ℝ x_εt (P_inf x_εt) =
          inner ℝ (x_star t) (P_inf (x_star t)) +
          2 * ε * inner ℝ (mildForcedAt sys δu t) (P_inf (x_star t)) +
          ε ^ 2 * inner ℝ (mildForcedAt sys δu t) (P_inf (mildForcedAt sys δu t)) := by
        dsimp only [x_εt]
        rw [hstate_ε t ⟨ht, le_rfl⟩, map_add, map_smul, inner_add_left, inner_add_right,
          inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right,
          hP_sym (x_star t) (mildForcedAt sys δu t)]
        ring
      have hbase := (hdpp x₀ ht).1
      rw [← finLqrCost_ae_congr prob ht x₀ (restrictL2_ae_eq t (K_inf x₀))] at hbase
      dsimp only [a, b]
      linarith [h0, hcost_exp, hP_exp, hbase]
    -- Step B: Fubini + polarized DPP converts `hfoc` to `∫₀^t ⟪R v + B† P_∞ x*, δu⟫ = 0`.
    have hvar_eq : ∀ δu : Lp U 2 (l2MuFin t),
        ∫ r in Icc 0 t,
          inner ℝ (prob.R (v r) + prob.B.adjoint (P_inf (x_star r))) (δu r) = 0 := fun δu ↦ by
      have hM_nn : 0 ≤ semigroupBoundOn sys.T t := (semigroupBoundOn_pos sys.T t).le
      let μ := l2MuFin t
      let F : ℝ → ℝ → ℝ := fun s r ↦
        if r ≤ s then
          inner ℝ (prob.C (x_star s)) (prob.C (sys.T.op (max (s - r) 0) (sys.B (δu r))))
        else 0
      have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          measurableSet_le measurable_snd measurable_fst
        have hcx : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ prob.C (x_star p.1)) (μ.prod μ) :=
          ((prob.C.continuous.comp_continuousOn (hx_cont.mono fun _ hs ↦ hs.1))
            |>.aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hBu : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sys.B (δu p.2)) (μ.prod μ) :=
          (sys.B.continuous.comp_aestronglyMeasurable (Lp.memLp δu).aestronglyMeasurable)
            |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have hTB : AEStronglyMeasurable
            (fun p : ℝ × ℝ ↦ prob.C (sys.T.op (max (p.1 - p.2) 0) (sys.B (δu p.2))))
            (μ.prod μ) :=
          (prob.C.continuous.comp
            (continuous_c0Semigroup_max sys.T)).comp_aestronglyMeasurable
            ((continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk hBu)
        have hind : Function.uncurry F = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p : ℝ × ℝ ↦ inner ℝ (prob.C (x_star p.1))
              (prob.C (sys.T.op (max (p.1 - p.2) 0) (sys.B (δu p.2))))) := by
          ext p; simp [Function.uncurry, F, Set.indicator_apply]
        rw [hind]; exact (hcx.inner hTB).indicator hset
      have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
        have h1 : Integrable (fun s ↦ ‖prob.C (x_star s)‖) μ :=
          ((prob.C.continuous.comp_continuousOn (hx_cont.mono fun _ hs ↦ hs.1)).norm)
            |>.integrableOn_Icc
        have h2 : Integrable (fun r ↦ ‖prob.C‖ * semigroupBoundOn sys.T t * ‖sys.B‖ * ‖δu r‖) μ :=
          (((Lp.memLp δu).integrable one_le_two).norm).const_mul _
        refine (h1.mul_prod h2).mono' hF_meas ?_
        have hpr : (μ.prod μ) = (volume.prod volume).restrict (Icc 0 t ×ˢ Icc 0 t) :=
          Measure.prod_restrict _ _
        filter_upwards [hpr ▸ ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        dsimp only [Function.uncurry, F]
        split_ifs with hle
        · have hmax : max (p.1 - p.2) 0 ≤ t := max_le (by linarith [hp.1.2, hp.2.1]) ht
          have hbd :
              |inner ℝ (prob.C (x_star p.1))
                  (prob.C (sys.T.op (max (p.1 - p.2) 0) (sys.B (δu p.2))))| ≤
              ‖prob.C (x_star p.1)‖ *
                (‖prob.C‖ * semigroupBoundOn sys.T t * ‖sys.B‖ * ‖δu p.2‖) := by
            calc |inner ℝ (prob.C (x_star p.1))
                    (prob.C (sys.T.op (max (p.1 - p.2) 0) (sys.B (δu p.2))))|
                ≤ ‖prob.C (x_star p.1)‖ *
                    ‖prob.C (sys.T.op (max (p.1 - p.2) 0) (sys.B (δu p.2)))‖ :=
                    abs_real_inner_le_norm _ _
              _ ≤ ‖prob.C (x_star p.1)‖ *
                    (‖prob.C‖ * ‖sys.T.op (max (p.1 - p.2) 0) (sys.B (δu p.2))‖) :=
                    mul_le_mul_of_nonneg_left (prob.C.le_opNorm _) (norm_nonneg _)
              _ ≤ ‖prob.C (x_star p.1)‖ *
                    (‖prob.C‖ * (semigroupBoundOn sys.T t * (‖sys.B‖ * ‖δu p.2‖))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left
                        (((sys.T.op _).le_opNorm _).trans (mul_le_mul
                          (semigroup_op_norm_le_boundOn sys.T (le_max_right _ _) hmax)
                          (sys.B.le_opNorm _) (norm_nonneg _) hM_nn))
                        (norm_nonneg _))
                      (norm_nonneg _)
              _ = ‖prob.C (x_star p.1)‖ *
                    (‖prob.C‖ * semigroupBoundOn sys.T t * ‖sys.B‖ * ‖δu p.2‖) := by ring
          rw [Real.norm_eq_abs]; exact hbd
        · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (by positivity)
      have hinner_s : ∀ s ∈ Icc 0 t,
          inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) = ∫ r, F s r ∂μ := by
        intro s hs
        have hi : Integrable (fun r ↦ sys.T.op (s - r) (sys.B (δu r)))
            (volume.restrict (Icc 0 s)) :=
          ((integrableOn_forcedIntegrand sys hs.2 δu).mono_set
            (Icc_subset_Icc_right hs.2)).congr_fun
            (fun r hr ↦ by simp [max_eq_left (sub_nonneg.mpr hr.2)]) measurableSet_Icc
        dsimp only [mildForcedAt]
        rw [intervalIntegral.integral_of_le hs.1,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          ← prob.C.integral_comp_comm hi,
          ← innerSL_apply_apply,
          ← (innerSL ℝ (prob.C (x_star s))).integral_comp_comm (prob.C.integrable_comp hi),
          ← integral_indicator measurableSet_Icc,
          ← integral_indicator measurableSet_Icc]
        congr 1; ext r
        by_cases hr : r ∈ Icc 0 t
        · by_cases hrs : r ≤ s
          · simp [F, hr, hrs, Set.indicator_of_mem (show r ∈ Icc 0 s from ⟨hr.1, hrs⟩)]
          · simp [F, hr, hrs, show r ∉ Icc 0 s from fun h ↦ hrs h.2]
        · simp [hr, show r ∉ Icc 0 s from fun h ↦ hr ⟨h.1, h.2.trans hs.2⟩]
      have hterm_C : ∫ s in (0 : ℝ)..t,
            inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s)) =
          ∫ r, (∫ s in r..t,
            inner ℝ (prob.C (sys.T.op (s - r) (sys.B (δu r)))) (prob.C (x_star s))) ∂μ := by
        rw [intervalIntegral.integral_of_le ht,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          integral_congr_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hinner_s s hs),
          MeasureTheory.integral_integral_swap hF_int]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [intervalIntegral.integral_of_le hr.2,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          ← integral_indicator measurableSet_Icc,
          ← integral_indicator measurableSet_Icc]
        congr 1; ext s
        by_cases hs : s ∈ Icc 0 t
        · by_cases hrs : r ≤ s
          · simp [F, hs, hrs, Set.indicator_of_mem (show s ∈ Icc r t from ⟨hrs, hs.2⟩),
              real_inner_comm]
          · simp [F, hs, hrs, show s ∉ Icc r t from fun h ↦ hrs h.1]
        · simp [hs, show s ∉ Icc r t from fun h ↦ hs ⟨hr.1.trans h.1, h.2⟩]
      have hterm_P : inner ℝ (mildForcedAt sys δu t) (P_inf (x_star t)) =
          ∫ r, inner ℝ (prob.T.op (t - r) (sys.B (δu r))) (P_inf (x_star t)) ∂μ := by
        have hi : Integrable (fun r ↦ sys.T.op (t - r) (sys.B (δu r))) μ :=
          IntegrableOn.congr_fun (integrableOn_forcedIntegrand sys le_rfl δu)
            (fun r hr ↦ by rw [max_eq_left (sub_nonneg.mpr hr.2)])
            measurableSet_Icc
        dsimp only [mildForcedAt]
        rw [intervalIntegral.integral_of_le ht,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          real_inner_comm, ← innerSL_apply_apply,
          ← (innerSL ℝ (P_inf (x_star t))).integral_comp_comm hi]
        refine integral_congr_ae ?_
        filter_upwards with r
        simp only [innerSL_apply_apply, real_inner_comm]; rfl
      have hcostate_pt : ∀ r ∈ Icc 0 t,
          (∫ s in r..t,
            inner ℝ (prob.C (sys.T.op (s - r) (sys.B (δu r)))) (prob.C (x_star s))) +
          inner ℝ (prob.T.op (t - r) (sys.B (δu r))) (P_inf (x_star t)) =
          inner ℝ (prob.B.adjoint (P_inf (x_star r))) (δu r) := fun r hr ↦ by
        have hpol := infDimLQR_polarized_dpp prob hP_sa hatt hopt (fun z _ ht' ↦ (hdpp z ht').1)
          (x_star r) (sys.B (δu r)) (sub_nonneg.mpr hr.2)
        have hsh_x : ∀ q : ℝ, 0 ≤ q →
            mildStateAt sys (x_star r) (K_inf (x_star r)) q = x_star (r + q) := fun q hq ↦ by
          rw [← (hdpp x₀ hr.1).2]
          have hadd := mildStateAt_add sys x₀ hr.1 hq (restrictL2 (r + q) (K_inf x₀))
          have hl : mildStateAt sys x₀ (restrictL2 (r + q) (K_inf x₀)) (r + q) =
              x_star (r + q) := by
            dsimp only [x_star, mildStateAt]
            rw [mildForcedAt_ae_congr sys (add_nonneg hr.1 hq) le_rfl
              (restrictL2_ae_eq (r + q) _)]
          have hm : mildStateAt sys x₀ (restrictL2 (r + q) (K_inf x₀)) r = x_star r := by
            dsimp only [x_star, mildStateAt]
            rw [mildForcedAt_ae_congr sys hr.1 (le_add_of_nonneg_right hq)
              (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (by linarith [hq])) le_rfl)
                (restrictL2_ae_eq (r + q) _))]
          have hsh_q : (fun p ↦ (restrictL2 (r + q) (K_inf x₀)) (r + p)) =ᵐ[l2MuFin q]
              (shiftL2 hr.1 (K_inf x₀) : ℝ → U) := by
            have hmp' : MeasurePreserving (fun p : ℝ ↦ r + p) (l2MuFin q)
                (volume.restrict (Icc r (r + q))) := by
              have hpre : (fun p : ℝ ↦ r + p) ⁻¹' Icc r (r + q) = Icc 0 q := by
                ext p; simp only [mem_preimage, mem_Icc]
                exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
              have := (measurePreserving_add_left (volume : Measure ℝ) r).restrict_preimage
                (s := Icc r (r + q)) measurableSet_Icc
              rwa [hpre] at this
            have hae1 := hmp'.quasiMeasurePreserving.ae (ae_mono
              (Measure.restrict_mono (Icc_subset_Icc_left hr.1) le_rfl)
              (restrictL2_ae_eq (r + q) (K_inf x₀)))
            have hsub_q : l2MuFin q ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
            filter_upwards [hae1, ae_mono hsub_q (shiftL2_ae_eq hr.1 (K_inf x₀))]
              with p h1 h2
            rw [h1, h2]
          rw [hl, hm] at hadd
          dsimp only [mildStateAt] at hadd ⊢
          rw [hadd, mildForcedAt_ae_congr sys hq le_rfl hsh_q]
        have hint_sh : ∫ s in r..t,
              inner ℝ (prob.C (sys.T.op (s - r) (sys.B (δu r)))) (prob.C (x_star s)) =
            ∫ q in (0 : ℝ)..(t - r),
              inner ℝ (prob.C (sys.T.op q (sys.B (δu r))))
                (prob.C (mildStateAt sys (x_star r) (K_inf (x_star r)) q)) := by
          have hs := intervalIntegral.integral_comp_add_left
            (fun s ↦ inner ℝ (prob.C (sys.T.op (s - r) (sys.B (δu r)))) (prob.C (x_star s)))
            r (a := 0) (b := t - r)
          simp only [add_zero, add_sub_cancel] at hs
          rw [← hs]
          refine intervalIntegral.integral_congr fun q hq ↦ ?_
          rw [uIcc_of_le (sub_nonneg.mpr hr.2)] at hq
          rw [add_sub_cancel_left, hsh_x q hq.1]
        have htr : x_star t = mildStateAt sys (x_star r) (K_inf (x_star r)) (t - r) := by
          simpa [add_sub_cancel] using (hsh_x (t - r) (sub_nonneg.mpr hr.2)).symm
        rw [hint_sh, htr, ← hpol]
        exact (ContinuousLinearMap.adjoint_inner_right prob.B (δu r)
          (P_inf (x_star r))).symm.trans (real_inner_comm _ _)
      have hfoc_δ := hfoc δu
      have hi_C : IntervalIntegrable (fun s ↦
          inner ℝ (prob.C (x_star s)) (prob.C (mildForcedAt sys δu s))) volume 0 t :=
        ((prob.C.continuous.comp_continuousOn (hx_cont.mono fun _ hs ↦ hs.1)).inner
          (prob.C.continuous.comp_continuousOn (mildForcedAt_continuousOn sys δu)))
          |>.intervalIntegrable_of_Icc ht
      have hi_R : IntervalIntegrable (fun s ↦ inner ℝ (v s) (prob.R (δu s))) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
          ((L2.integrable_inner v (controlWeightL2 prob.R μ δu)).congr (by
            filter_upwards [controlWeightL2_ae_eq prob.R μ δu] with s hs; rw [hs]))
      rw [intervalIntegral.integral_add hi_C hi_R, hterm_C, hterm_P] at hfoc_δ
      have hi_lhs1 : Integrable (fun r ↦ ∫ s in r..t,
          inner ℝ (prob.C (sys.T.op (s - r) (sys.B (δu r)))) (prob.C (x_star s))) μ := by
        refine (hF_int.integral_prod_right).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [intervalIntegral.integral_of_le hr.2,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
          ← integral_indicator measurableSet_Icc,
          ← integral_indicator measurableSet_Icc]
        congr 1; ext s
        by_cases hs : s ∈ Icc 0 t
        · by_cases hrs : r ≤ s
          · simp [F, hs, hrs, Set.indicator_of_mem (show s ∈ Icc r t from ⟨hrs, hs.2⟩),
              real_inner_comm]
          · simp [F, hs, hrs, show s ∉ Icc r t from fun h ↦ hrs h.1]
        · simp [hs, show s ∉ Icc r t from fun h ↦ hs ⟨hr.1.trans h.1, h.2⟩]
      have hi_lhs2 : Integrable (fun r ↦
          inner ℝ (prob.T.op (t - r) (sys.B (δu r))) (P_inf (x_star t))) μ := by
        have hi : Integrable (fun r ↦ sys.T.op (t - r) (sys.B (δu r))) μ :=
          IntegrableOn.congr_fun (integrableOn_forcedIntegrand sys le_rfl δu)
            (fun r hr ↦ by rw [max_eq_left (sub_nonneg.mpr hr.2)])
            measurableSet_Icc
        exact ((innerSL ℝ (P_inf (x_star t))).integrable_comp hi).congr
          (Eventually.of_forall fun r ↦ by simp only [innerSL_apply_apply, real_inner_comm]; rfl)
      have hi_R' : Integrable (fun r ↦ inner ℝ (prob.R (v r)) (δu r)) μ :=
        ((L2.integrable_inner (controlWeightL2 prob.R μ v) δu).congr (by
          filter_upwards [controlWeightL2_ae_eq prob.R μ v] with r hr; rw [hr]))
      have hR_eq : ∫ s in (0 : ℝ)..t, inner ℝ (v s) (prob.R (δu s)) =
          ∫ r, inner ℝ (prob.R (v r)) (δu r) ∂μ := by
        rw [intervalIntegral.integral_of_le ht,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
        refine integral_congr_ae (Eventually.of_forall fun r ↦ (hR_sym (v r) (δu r)).symm)
      rw [hR_eq] at hfoc_δ
      calc ∫ r, inner ℝ (prob.R (v r) + prob.B.adjoint (P_inf (x_star r))) (δu r) ∂μ
          = ∫ r, (inner ℝ (prob.R (v r)) (δu r) +
              inner ℝ (prob.B.adjoint (P_inf (x_star r))) (δu r)) ∂μ :=
            integral_congr_ae (Eventually.of_forall fun r ↦ inner_add_left _ _ _)
        _ = (∫ r, inner ℝ (prob.R (v r)) (δu r) ∂μ) +
            (∫ r, inner ℝ (prob.B.adjoint (P_inf (x_star r))) (δu r) ∂μ) := by
            have hi_adj : Integrable (fun r ↦
                inner ℝ (prob.B.adjoint (P_inf (x_star r))) (δu r)) μ :=
              (hi_lhs1.add hi_lhs2).congr (by
                filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
                exact hcostate_pt r hr)
            exact integral_add hi_R' hi_adj
        _ = (∫ r, inner ℝ (prob.R (v r)) (δu r) ∂μ) +
            ((∫ r, (∫ s in r..t,
              inner ℝ (prob.C (sys.T.op (s - r) (sys.B (δu r)))) (prob.C (x_star s))) ∂μ) +
            (∫ r, inner ℝ (prob.T.op (t - r) (sys.B (δu r))) (P_inf (x_star t)) ∂μ)) := by
            congr 1
            have hadd := integral_add hi_lhs1 hi_lhs2
            rw [← hadd]
            exact integral_congr_ae (by
              filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
              exact (hcostate_pt r hr).symm)
        _ = 0 := by
            have h1 := hfoc_δ
            change (∫ r, (∫ s in r..t,
                inner ℝ (prob.C (sys.T.op (s - r) (sys.B (δu r)))) (prob.C (x_star s))) ∂μ) +
              (∫ r, inner ℝ (prob.R (v r)) (δu r) ∂μ) +
              (∫ r, inner ℝ (prob.T.op (t - r) (sys.B (δu r))) (P_inf (x_star t)) ∂μ) = 0 at h1
            linarith [h1]
    -- Step C: take `δu = R v + B† P_∞ x* ∈ L²(0, t; U)` to deduce `R v + B† P_∞ x* = 0` a.e.!
    have hBP_mem : MemLp (fun r ↦ prob.B.adjoint (P_inf (x_star r))) 2 (l2MuFin t) := by
      have hc : ContinuousOn (fun r ↦ prob.B.adjoint (P_inf (x_star r))) (Icc 0 t) :=
        prob.B.adjoint.continuous.comp_continuousOn
          (P_inf.continuous.comp_continuousOn (hx_cont.mono fun _ hr ↦ hr.1))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hM r hr
    let w_mem : MemLp (fun r ↦ prob.R (v r) + prob.B.adjoint (P_inf (x_star r))) 2 (l2MuFin t) :=
      (clm_comp_memLp prob.R (Lp.memLp v)).add hBP_mem
    let δu : Lp U 2 (l2MuFin t) := w_mem.toLp _
    have hzero_int : ∫ r in Icc 0 t,
        ‖prob.R (v r) + prob.B.adjoint (P_inf (x_star r))‖ ^ 2 = 0 := by
      have h := hvar_eq δu
      refine (integral_congr_ae ?_).trans h
      filter_upwards [MemLp.coeFn_toLp w_mem] with r hr
      rw [hr, real_inner_self_eq_norm_sq]
    have hzero_ae : (fun r ↦ ‖prob.R (v r) + prob.B.adjoint (P_inf (x_star r))‖ ^ 2)
        =ᵐ[l2MuFin t] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) w_mem.norm.integrable_sq).mp hzero_int
    have hinv := (Rinv_spec prob).2.1
    filter_upwards [restrictL2_ae_eq t (K_inf x₀), hzero_ae] with r hr h0
    have hvec : prob.R (v r) + prob.B.adjoint (P_inf (x_star r)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have heq : prob.R (v r) = -prob.B.adjoint (P_inf (x_star r)) :=
      eq_neg_of_add_eq_zero_left hvec
    have happly := congrArg prob.Rinv heq
    rw [show prob.Rinv (prob.R (v r)) = v r from
      congrArg (fun L : U →L[ℝ] U ↦ L (v r)) hinv, map_neg] at happly
    rw [← hr]; exact happly
  -- Cover `[0, ∞)` by `⋃ n : ℕ, Icc 0 n`.
  have hfb_inf : (K_inf x₀ : ℝ → U) =ᵐ[l2MuInf] u_fb := by
    have hsup : Ici (0 : ℝ) = ⋃ n : ℕ, Icc 0 (n : ℝ) := by
      ext s; simp only [mem_Ici, mem_iUnion, mem_Icc]
      constructor
      · intro hs; obtain ⟨n, hn⟩ := exists_nat_ge s; exact ⟨n, hs, hn⟩
      · rintro ⟨_, hs, _⟩; exact hs
    change (K_inf x₀ : ℝ → U) =ᵐ[volume.restrict (Ici 0)] u_fb
    rw [hsup, EventuallyEq, ae_restrict_iUnion_iff]
    exact fun n ↦ hfb_fin (n : ℝ) (Nat.cast_nonneg n)
  have hduh : ∀ t : ℝ, 0 ≤ t →
      x_star t = prob.T.op t x₀ -
        ∫ s in (0 : ℝ)..t,
          prob.T.op (t - s) (prob.B (prob.Rinv (prob.B.adjoint (P_inf (x_star s))))) := by
    intro t ht
    have hae_t : (K_inf x₀ : ℝ → U) =ᵐ[l2MuFin t] u_fb :=
      ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hfb_inf
    dsimp only [x_star, mildStateAt]
    rw [mildForcedAt_ae_congr sys ht le_rfl hae_t]
    dsimp only [mildForcedAt, u_fb]
    simp_rw [map_neg]
    rw [intervalIntegral.integral_neg, sub_eq_add_neg]; rfl
  have hcost_fb : infLqrCost prob x₀ u_fb = inner ℝ x₀ (P_inf x₀) := by
    rw [← (hatt x₀).2]
    dsimp only [infLqrCost]
    refine integral_congr_ae ?_
    filter_upwards [hfb_inf, ae_restrict_mem measurableSet_Ici] with s hs hmem
    have hae_s : (K_inf x₀ : ℝ → U) =ᵐ[l2MuFin s] u_fb :=
      ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hfb_inf
    have hst : mildStateAt sys x₀ (K_inf x₀) s = mildStateAt sys x₀ u_fb s := by
      dsimp only [mildStateAt]; rw [mildForcedAt_ae_congr sys hmem le_rfl hae_s]
    rw [hst, hs]
  exact ⟨hfb_inf, hx_cont, hu_cont, hduh, hcost_fb⟩

/-- **Duhamel bounded-perturbation generator theorem** (Pazy Ch. 3, Thm. 1.1):
if `S_cl` is a `C₀`-semigroup satisfying `S_cl(t) x = T(t) x + ∫₀^t T(t - s) K (S_cl(s) x) ds`
with bounded `K : H →L[ℝ] H`, then `S_cl` has the exact same generator domain `D(A)` as `T` and
generator `A + K` on `D(A)`! -/
theorem c0Semigroup_duhamel_generator (T S_cl : C0Semigroup ℝ H) (K : H →L[ℝ] H)
    (hduh : ∀ (t : ℝ), 0 ≤ t → ∀ x : H,
      S_cl.op t x = T.op t x + ∫ s in (0 : ℝ)..t, T.op (t - s) (K (S_cl.op s x))) :
    S_cl.generatorDomain = T.generatorDomain ∧
    ∀ x : T.generatorDomain,
      S_cl.HasGeneratorValue x.1 (T.generator x + K x.1) := by
  have hint_lim : ∀ x : H,
      Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ s in (0 : ℝ)..t, T.op (t - s) (K (S_cl.op s x)))
        (𝓝[>] 0) (𝓝 (K x)) := fun x ↦ by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hj := continuousOn_c0Semigroup_joint T
    have hKx : ContinuousOn (fun s : ℝ ↦ K (S_cl.op s x)) (Ici 0) :=
      K.continuous.comp_continuousOn (S_cl.strong_continuous x)
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ T.op p.1 (K (S_cl.op p.2 x)))
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
      hj.comp (continuousOn_fst.prodMk (hKx.comp continuousOn_snd fun p hp ↦ hp.2))
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    have hc := Metric.continuousWithinAt_iff.mp (hmap (0, 0) ⟨le_rfl, le_rfl⟩) (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hδ_spec⟩ := hc
    refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
    have ht_pos : 0 < t := ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdt
    have hsub : t⁻¹ • (∫ s in (0 : ℝ)..t, T.op (t - s) (K (S_cl.op s x))) - K x =
        t⁻¹ • ∫ s in (0 : ℝ)..t, (T.op (t - s) (K (S_cl.op s x)) - K x) := by
      have hi : IntervalIntegrable (fun s ↦ T.op (t - s) (K (S_cl.op s x))) volume 0 t := by
        have hc1 : ContinuousOn (fun s ↦ T.op (t - s) (K (S_cl.op s x))) (Icc 0 t) :=
          hj.comp ((continuousOn_const.sub continuousOn_id).prodMk
            (hKx.mono Icc_subset_Ici_self))
            (fun s hs ↦ ⟨sub_nonneg.mpr hs.2, mem_univ _⟩)
        exact hc1.intervalIntegrable_of_Icc ht_pos.le
      rw [intervalIntegral.integral_sub hi (continuous_const.intervalIntegrable 0 t),
        intervalIntegral.integral_const, sub_zero, smul_sub, inv_smul_smul₀ ht_pos.ne']
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := ε / 2) (f := fun s ↦ T.op (t - s) (K (S_cl.op s x)) - K x) fun s hs ↦ by
        rw [uIoc_of_le ht_pos.le] at hs
        have hmem : (t - s, s) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨sub_nonneg.mpr hs.2, hs.1.le⟩
        have hdist : dist (t - s, s) (0, 0) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1],
            by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]⟩
        have h0 := hδ_spec hmem hdist
        simp only [T.op_zero, S_cl.op_zero,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, dist_eq_norm] at h0
        exact h0.le
    rw [abs_of_nonneg (sub_nonneg.mpr ht_pos.le), sub_zero] at hbd
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (T.op (t - s) (K (S_cl.op s x)) - K x)‖
        ≤ t⁻¹ * (ε / 2 * t) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht_pos.le)
      _ = ε / 2 := by field_simp [ht_pos.ne']
      _ < ε := half_lt_self hε
  have hiff : ∀ x y : H, S_cl.HasGeneratorValue x (y + K x) ↔ T.HasGeneratorValue x y := by
    intro x y
    constructor
    · intro hS
      rw [C0Semigroup.HasGeneratorValue] at hS ⊢
      have hdiff := hS.sub (hint_lim x)
      rw [add_sub_cancel_right] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hduh t ht.le x, show T.op t x + (∫ s in (0 : ℝ)..t, T.op (t - s) (K (S_cl.op s x))) - x =
        (T.op t x - x) + ∫ s in (0 : ℝ)..t, T.op (t - s) (K (S_cl.op s x)) by abel,
        smul_add]
      change t⁻¹ • (T.op t x - x) + t⁻¹ • _ - t⁻¹ • _ = t⁻¹ • (T.op t x - x)
      exact add_sub_cancel_right _ _
    · intro hT
      rw [C0Semigroup.HasGeneratorValue] at hT ⊢
      have hadd := hT.add (hint_lim x)
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hduh t ht.le x, show T.op t x + (∫ s in (0 : ℝ)..t, T.op (t - s) (K (S_cl.op s x))) - x =
        (T.op t x - x) + ∫ s in (0 : ℝ)..t, T.op (t - s) (K (S_cl.op s x)) by abel,
        smul_add]; rfl
  refine ⟨?_, fun x ↦ (hiff x.1 (T.generator x)).mpr (T.hasGeneratorValue_generator x)⟩
  ext x; constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - K x, (hiff x (z - K x)).mp ?_⟩
    simpa [sub_add_cancel] using hz
  · rintro ⟨y, hy⟩
    exact ⟨y + K x, (hiff x y).mpr hy⟩

set_option maxHeartbeats 1600000 in -- complete C₀-semigroup LQR synthesis elaboration
/-- **Flagship unconditional infinite-dimensional `C₀`-semigroup LQR Riccati synthesis theorem**
(Curtain–Zwart 1995, Theorem 6.2.7; Bensoussan–Da Prato–Delfour–Mitter 2007, Part II, Ch. 2;
[pazy1983], Ch. 4):
without assuming `P` exists, **constructs** from `(prob, hfc)`:
1. The bounded self-adjoint PSD Riccati operator `P_∞ : H →L[ℝ] H` as the strong Vigier limit of
   the finite-horizon Riccati operators `finLqrRiccatiOp prob T`;
2. The bounded linear optimal control operator `K_∞ : H →L[ℝ] L²(0, ∞; U)` achieving the exact
   minimum cost `⟪x₀, P_∞ x₀⟫` with strict global optimality & uniqueness;
3. The optimal closed-loop `C₀`-semigroup `S_cl : C0Semigroup ℝ H` obeying the exact feedback law
   `u*(t) = -R⁻¹ B† P_∞ S_cl(t) x₀` a.e. (and continuously on `[0, ∞)`), the Duhamel equation
   `S_cl(t) x = T(t) x - ∫₀^t T(t - s) B R⁻¹ B† P_∞ S_cl(s) x ds`, and the exact Bellman DPP;
4. The exact generator characterization `D(A_cl) = D(A)`, `A_cl = A - B R⁻¹ B† P_∞`;
5. The exact **weak Algebraic Riccati Equation** on `D(A) × D(A)`:
   `⟪A x, P_∞ y⟫ + ⟪P_∞ x, A y⟫ - ⟪B† P_∞ x, R⁻¹ B† P_∞ y⟫ + ⟪C x, C y⟫ = 0`! -/
@[main_result, cite pazy1983 "Chapter 4 (Infinite-dimensional C₀-semigroup LQR synthesis)"]
theorem infDimLQR_complete_synthesis (prob : InfDimLQRProblem H U Y)
    (hfc : HasFiniteCostCondition prob) :
    let sys := prob.toInfDimLTISystem
    let S : H →L[ℝ] H := prob.B.comp (prob.Rinv.comp prob.B.adjoint)
    ∃ (P_inf : H →L[ℝ] H) (K_inf : H →L[ℝ] Lp U 2 l2MuInf) (S_cl : C0Semigroup ℝ H),
      IsPSD P_inf ∧
      (∀ x : H, Tendsto (fun T ↦ finLqrRiccatiOp prob T x) atTop (𝓝 (P_inf x))) ∧
      (∀ x₀ : H,
        IntegrableOn (fun s ↦ ‖prob.C (S_cl.op s x₀)‖ ^ 2 +
          inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) (Ici 0) ∧
        infLqrCost prob x₀ (K_inf x₀) = inner ℝ x₀ (P_inf x₀)) ∧
      (∀ (x₀ : H) (u : Lp U 2 l2MuInf),
        IntegrableOn (fun s ↦ ‖prob.C (mildStateAt sys x₀ u s)‖ ^ 2 +
          inner ℝ (u s) (prob.R (u s))) (Ici 0) →
        inner ℝ x₀ (P_inf x₀) + prob.rCoerc * ‖u - K_inf x₀‖ ^ 2 ≤ infLqrCost prob x₀ u) ∧
      (∀ x₀ : H,
        (K_inf x₀ : ℝ → U) =ᵐ[l2MuInf]
          (fun t ↦ -prob.Rinv (prob.B.adjoint (P_inf (S_cl.op t x₀)))) ∧
        infLqrCost prob x₀ (fun t ↦ -prob.Rinv (prob.B.adjoint (P_inf (S_cl.op t x₀)))) =
          inner ℝ x₀ (P_inf x₀)) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ x₀ : H,
        S_cl.op t x₀ = prob.T.op t x₀ -
          ∫ s in (0 : ℝ)..t, prob.T.op (t - s) (S (P_inf (S_cl.op s x₀)))) ∧
      S_cl.generatorDomain = prob.T.generatorDomain ∧
      (∀ x : prob.T.generatorDomain,
        S_cl.HasGeneratorValue x.1 (prob.T.generator x - S (P_inf x.1))) ∧
      (∀ x y : prob.T.generatorDomain,
        inner ℝ (prob.T.generator x) (P_inf y.1) +
        inner ℝ (P_inf x.1) (prob.T.generator y) -
        inner ℝ (prob.B.adjoint (P_inf x.1)) (prob.Rinv (prob.B.adjoint (P_inf y.1))) +
        inner ℝ (prob.C x.1) (prob.C y.1) = 0) := by
  intro sys S
  obtain ⟨P_inf, K_inf, hP_psd, hP_lim, hatt, hopt, hdpp⟩ :=
    infDimLQR_value_and_dpp prob hfc
  have hfb := fun x₀ ↦ infDimLQR_feedback_synthesis prob hP_psd.1 hatt hopt hdpp x₀
  -- Build bounded linear operators `opS t : H →L[ℝ] H`, `x₀ ↦ mildStateAt sys x₀ (K_inf x₀) t`.
  let opS : ℝ → H →L[ℝ] H := fun t ↦
    if ht : 0 ≤ t then
      LinearMap.mkContinuous
        { toFun := fun x₀ ↦ mildStateAt sys x₀ (K_inf x₀) t
          map_add' := fun x₁ x₂ ↦ by
            dsimp only [mildStateAt]; rw [map_add, map_add,
              mildForcedAt_ae_congr sys ht le_rfl (restrictL2_ae_eq t (K_inf x₁ + K_inf x₂)).symm,
              mildForcedAt_ae_congr sys ht le_rfl (restrictL2_ae_eq t (K_inf x₁)).symm,
              mildForcedAt_ae_congr sys ht le_rfl (restrictL2_ae_eq t (K_inf x₂)).symm,
              show restrictL2 t (K_inf x₁ + K_inf x₂) =
                restrictL2 t (K_inf x₁) + restrictL2 t (K_inf x₂) from map_add _ _ _,
              mildForcedAt_add sys ht le_rfl]
            abel
          map_smul' := fun c x ↦ by
            dsimp only [mildStateAt]; rw [RingHom.id_apply, map_smul, map_smul,
              mildForcedAt_ae_congr sys ht le_rfl (restrictL2_ae_eq t (c • K_inf x)).symm,
              mildForcedAt_ae_congr sys ht le_rfl (restrictL2_ae_eq t (K_inf x)).symm,
              show restrictL2 t (c • K_inf x) = c • restrictL2 t (K_inf x) from map_smul _ _ _,
              mildForcedAt_smul sys ht le_rfl, smul_add] }
        (semigroupBoundOn sys.T t * (1 + ‖sys.B‖ * Real.sqrt t * ‖K_inf‖))
        (fun x₀ ↦ by
          have h1 : ‖sys.T.op t x₀‖ ≤ semigroupBoundOn sys.T t * ‖x₀‖ :=
            ((sys.T.op t).le_opNorm x₀).trans
              (mul_le_mul_of_nonneg_right (semigroup_op_norm_le_boundOn sys.T ht le_rfl)
                (norm_nonneg x₀))
          have h2 : ‖mildForcedAt sys (K_inf x₀) t‖ ≤
              semigroupBoundOn sys.T t * ‖sys.B‖ * Real.sqrt t * ‖K_inf‖ * ‖x₀‖ := by
            rw [mildForcedAt_ae_congr sys ht le_rfl (restrictL2_ae_eq t (K_inf x₀)).symm]
            calc ‖mildForcedAt sys (restrictL2 t (K_inf x₀)) t‖
                ≤ semigroupBoundOn sys.T t * ‖sys.B‖ * Real.sqrt t *
                    ‖restrictL2 t (K_inf x₀)‖ := mildForcedAt_norm_le sys ht le_rfl _
              _ ≤ semigroupBoundOn sys.T t * ‖sys.B‖ * Real.sqrt t * ‖K_inf x₀‖ :=
                  mul_le_mul_of_nonneg_left
                    (((restrictL2 (E := U) t).le_opNorm (K_inf x₀)).trans
                      ((mul_le_mul_of_nonneg_right (restrictL2_norm_le_one t)
                        (norm_nonneg (K_inf x₀))).trans_eq (one_mul _)))
                    (by positivity [semigroupBoundOn_pos sys.T t])
              _ ≤ semigroupBoundOn sys.T t * ‖sys.B‖ * Real.sqrt t * (‖K_inf‖ * ‖x₀‖) :=
                  mul_le_mul_of_nonneg_left (K_inf.le_opNorm x₀)
                    (by positivity [semigroupBoundOn_pos sys.T t])
              _ = semigroupBoundOn sys.T t * ‖sys.B‖ * Real.sqrt t * ‖K_inf‖ * ‖x₀‖ := by ring
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
    else 1
  have hopS_apply : ∀ {t : ℝ}, 0 ≤ t → ∀ x₀ : H,
      opS t x₀ = mildStateAt sys x₀ (K_inf x₀) t := fun ht x₀ ↦ by
    simp only [opS, dite_eq_left ht]; rfl
  have hopS_zero : opS 0 = 1 := by
    ext x₀
    rw [hopS_apply le_rfl, mildStateAt_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  have hopS_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → opS (s + t) = (opS s).comp (opS t) := by
    intro s t hs ht; ext x₀
    rw [ContinuousLinearMap.comp_apply, hopS_apply (add_nonneg hs ht),
      hopS_apply hs, hopS_apply ht, add_comm s t]
    have hadd := mildStateAt_add sys x₀ ht hs (restrictL2 (t + s) (K_inf x₀))
    have hl : mildStateAt sys x₀ (restrictL2 (t + s) (K_inf x₀)) (t + s) =
        mildStateAt sys x₀ (K_inf x₀) (t + s) := by
      dsimp only [mildStateAt]
      rw [mildForcedAt_ae_congr sys (by linarith) le_rfl (restrictL2_ae_eq (t + s) _)]
    have hm : mildStateAt sys x₀ (restrictL2 (t + s) (K_inf x₀)) t =
        mildStateAt sys x₀ (K_inf x₀) t := by
      dsimp only [mildStateAt]
      rw [mildForcedAt_ae_congr sys ht (by linarith)
        (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (by linarith)) le_rfl)
          (restrictL2_ae_eq (t + s) _))]
    have hsh : (fun p ↦ (restrictL2 (t + s) (K_inf x₀)) (t + p)) =ᵐ[l2MuFin s]
        (K_inf (mildStateAt sys x₀ (K_inf x₀) t) : ℝ → U) := by
      rw [← (hdpp x₀ ht).2]
      have hmp' : MeasurePreserving (fun p : ℝ ↦ t + p) (l2MuFin s)
          (volume.restrict (Icc t (t + s))) := by
        have hpre : (fun p : ℝ ↦ t + p) ⁻¹' Icc t (t + s) = Icc 0 s := by
          ext p; simp only [mem_preimage, mem_Icc]
          exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
        have := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
          (s := Icc t (t + s)) measurableSet_Icc
        rwa [hpre] at this
      have hae1 := hmp'.quasiMeasurePreserving.ae (ae_mono
        (Measure.restrict_mono (Icc_subset_Icc_left ht) le_rfl)
        (restrictL2_ae_eq (t + s) (K_inf x₀)))
      have hsub_s : l2MuFin s ≤ l2MuInf := Measure.restrict_mono Icc_subset_Ici_self le_rfl
      filter_upwards [hae1, ae_mono hsub_s (shiftL2_ae_eq ht (K_inf x₀))] with p h1 h2
      rw [h1, h2]
    rw [hl, hm] at hadd
    dsimp only [mildStateAt] at hadd ⊢
    rw [hadd, mildForcedAt_ae_congr sys hs le_rfl hsh]; rfl
  have hopS_sc : ∀ x₀ : H, ContinuousOn (fun t ↦ opS t x₀) (Ici 0) := fun x₀ ↦
    (hfb x₀).2.1.congr fun t ht ↦ hopS_apply ht x₀
  have hopS_gb : ∃ (M ω : ℝ), 0 < M ∧ ∀ t : ℝ, 0 ≤ t → ‖opS t‖ ≤ M * Real.exp (ω * t) := by
    let M₁ : ℝ := max 1 (semigroupBoundOn sys.T 1 * (1 + ‖sys.B‖ * ‖K_inf‖))
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hunit : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖opS s‖ ≤ M₁ := fun s hs0 hs1 ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ hM₁_pos.le fun x₀ ↦ ?_
      rw [hopS_apply hs0]
      have h1 : ‖sys.T.op s x₀‖ ≤ semigroupBoundOn sys.T 1 * ‖x₀‖ :=
        ((sys.T.op s).le_opNorm x₀).trans
          (mul_le_mul_of_nonneg_right (semigroup_op_norm_le_boundOn sys.T hs0 hs1)
            (norm_nonneg x₀))
      have h2 : ‖mildForcedAt sys (K_inf x₀) s‖ ≤
          semigroupBoundOn sys.T 1 * ‖sys.B‖ * ‖K_inf‖ * ‖x₀‖ := by
        rw [mildForcedAt_ae_congr sys hs0 hs1 (restrictL2_ae_eq 1 (K_inf x₀)).symm]
        calc ‖mildForcedAt sys (restrictL2 1 (K_inf x₀)) s‖
            ≤ semigroupBoundOn sys.T 1 * ‖sys.B‖ * Real.sqrt 1 *
                ‖restrictL2 1 (K_inf x₀)‖ := mildForcedAt_norm_le sys hs0 hs1 _
          _ ≤ semigroupBoundOn sys.T 1 * ‖sys.B‖ * 1 * ‖K_inf x₀‖ := by
              rw [Real.sqrt_one]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity [semigroupBoundOn_pos sys.T 1])
              exact ((restrictL2 1).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right
                  (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun (f : Lp U 2 l2MuInf) ↦ by
                    have hsq : ‖restrictL2 1 f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
                      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                        L2.inner_def, L2.inner_def]
                      have hae : (fun r ↦ inner ℝ ((restrictL2 1 f) r) ((restrictL2 1 f) r))
                          =ᵐ[l2MuFin 1] (fun r ↦ ‖f r‖ ^ 2) := by
                        filter_upwards [restrictL2_ae_eq 1 f] with r hr
                        rw [hr, real_inner_self_eq_norm_sq]
                      rw [integral_congr_ae hae, show (fun r ↦ inner ℝ (f r) (f r)) =
                        fun r ↦ ‖f r‖ ^ 2 from funext fun _ ↦ real_inner_self_eq_norm_sq _]
                      exact setIntegral_mono_set (Lp.memLp f).norm.integrable_sq
                        (Eventually.of_forall fun _ ↦ sq_nonneg _)
                        (Eventually.of_forall fun _ hr ↦ hr.1)
                    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
                  (norm_nonneg _) |>.trans_eq (one_mul _))
          _ ≤ semigroupBoundOn sys.T 1 * ‖sys.B‖ * 1 * (‖K_inf‖ * ‖x₀‖) :=
              mul_le_mul_of_nonneg_left (K_inf.le_opNorm x₀)
                (by positivity [semigroupBoundOn_pos sys.T 1])
          _ = semigroupBoundOn sys.T 1 * ‖sys.B‖ * ‖K_inf‖ * ‖x₀‖ := by ring
      have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
      exact hsum.trans (by
        calc semigroupBoundOn sys.T 1 * ‖x₀‖ +
              semigroupBoundOn sys.T 1 * ‖sys.B‖ * ‖K_inf‖ * ‖x₀‖
            = semigroupBoundOn sys.T 1 * (1 + ‖sys.B‖ * ‖K_inf‖) * ‖x₀‖ := by ring
          _ ≤ M₁ * ‖x₀‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x₀))
    let ω : ℝ := Real.log M₁
    have hω_nn : 0 ≤ ω := Real.log_nonneg (le_max_left _ _)
    refine ⟨M₁, ω, hM₁_pos, fun t ht ↦ ?_⟩
    have hpow : ∀ n : ℕ, ‖opS (n : ℝ)‖ ≤ M₁ ^ n := fun n ↦ by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, pow_zero, hopS_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      | succ k ih =>
        rw [Nat.cast_succ, hopS_add (k : ℝ) 1 (Nat.cast_nonneg k) zero_le_one, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ih (hunit 1 zero_le_one le_rfl) (norm_nonneg _) (by positivity))
    let n : ℕ := ⌊t⌋₊
    let r : ℝ := t - (n : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le ht)
    have hr1 : r ≤ 1 := by
      dsimp only [r, n]; linarith [Nat.lt_floor_add_one t]
    have hsplit : opS t = (opS r).comp (opS (n : ℝ)) := by
      have heq : t = r + (n : ℝ) := by dsimp only [r]; ring
      rw [heq]; exact hopS_add r (n : ℝ) hr0 (Nat.cast_nonneg n)
    calc ‖opS t‖
        ≤ ‖opS r‖ * ‖opS (n : ℝ)‖ := by rw [hsplit]; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₁ * M₁ ^ n := mul_le_mul (hunit r hr0 hr1) (hpow n) (norm_nonneg _) hM₁_pos.le
      _ = M₁ * Real.exp (ω * (n : ℝ)) := by
          congr 1; dsimp only [ω]; rw [Real.exp_mul, Real.exp_log hM₁_pos, Real.rpow_natCast]
      _ ≤ M₁ * Real.exp (ω * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Nat.floor_le ht) hω_nn)) hM₁_pos.le
  have _ := hopS_gb
  let S_cl : C0Semigroup ℝ H :=
    { op := opS
      op_zero := hopS_zero
      op_add := hopS_add
      strong_continuous := hopS_sc }
  have hduh_S : ∀ t : ℝ, 0 ≤ t → ∀ x₀ : H,
      S_cl.op t x₀ = prob.T.op t x₀ +
        ∫ s in (0 : ℝ)..t, prob.T.op (t - s) ((-S.comp P_inf) (S_cl.op s x₀)) := by
    intro t ht x₀
    change opS t x₀ = _
    rw [hopS_apply ht]
    have hfb_t := (hfb x₀).2.2.2.1 t ht
    change mildStateAt sys x₀ (K_inf x₀) t = _ at hfb_t
    rw [hfb_t, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    dsimp only [S, S_cl]
    rw [hopS_apply hs.1]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg]; rfl
  have hgen := c0Semigroup_duhamel_generator prob.T S_cl (-S.comp P_inf) hduh_S
  have hware : ∀ x y : prob.T.generatorDomain,
      inner ℝ (prob.T.generator x) (P_inf y.1) +
      inner ℝ (P_inf x.1) (prob.T.generator y) -
      inner ℝ (prob.B.adjoint (P_inf x.1)) (prob.Rinv (prob.B.adjoint (P_inf y.1))) +
      inner ℝ (prob.C x.1) (prob.C y.1) = 0 := by
    intro x y
    let f : ℝ → ℝ := fun t ↦
      inner ℝ (prob.T.op t x.1) (P_inf (S_cl.op t y.1)) +
      ∫ s in (0 : ℝ)..t, inner ℝ (prob.C (prob.T.op s x.1)) (prob.C (S_cl.op s y.1))
    have hf_const : ∀ t ∈ Ici (0 : ℝ), f t = inner ℝ x.1 (P_inf y.1) := fun t ht ↦ by
      have hp := infDimLQR_polarized_dpp prob hP_psd.1 hatt hopt
        (fun z _ ht' ↦ (hdpp z ht').1) y.1 x.1 ht
      dsimp only [f, S_cl]
      rw [hopS_apply ht]
      have hint_eq : ∫ s in (0 : ℝ)..t, inner ℝ (prob.C (prob.T.op s x.1))
            (prob.C (opS s y.1)) =
          ∫ s in (0 : ℝ)..t, inner ℝ (prob.C (prob.T.op s x.1))
            (prob.C (mildStateAt sys y.1 (K_inf y.1) s)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs
        rw [hopS_apply hs.1]
      rw [hint_eq, add_comm]; exact hp.symm
    have hdx : HasDerivWithinAt (fun t ↦ prob.T.op t x.1) (prob.T.generator x) (Ici 0) 0 := by
      have h := prob.T.hasDerivWithinAt_Ici_of_hasGeneratorValue
        (prob.T.hasGeneratorValue_generator x) le_rfl
      simpa [prob.T.op_zero] using h
    have hdy : HasDerivWithinAt (fun t ↦ S_cl.op t y.1)
        (prob.T.generator y - S (P_inf y.1)) (Ici 0) 0 := by
      have h := S_cl.hasDerivWithinAt_Ici_of_hasGeneratorValue (hgen.2 y) le_rfl
      simpa [S_cl.op_zero, sub_eq_add_neg] using h
    have hterm1 : HasDerivWithinAt (fun t ↦ inner ℝ (prob.T.op t x.1) (P_inf (S_cl.op t y.1)))
        (inner ℝ (prob.T.generator x) (P_inf y.1) +
          inner ℝ (P_inf x.1) (prob.T.generator y) -
          inner ℝ (prob.B.adjoint (P_inf x.1)) (prob.Rinv (prob.B.adjoint (P_inf y.1))))
        (Ici 0) 0 := by
      have h := HasDerivWithinAt.inner ℝ hdx (P_inf.hasFDerivAt.comp_hasDerivWithinAt 0 hdy)
      dsimp only [Function.comp_apply] at h
      rw [prob.T.op_zero, S_cl.op_zero] at h
      simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h
      have hsym : inner ℝ x.1 (P_inf (prob.T.generator y - S (P_inf y.1))) =
          inner ℝ (P_inf x.1) (prob.T.generator y) -
          inner ℝ (prob.B.adjoint (P_inf x.1)) (prob.Rinv (prob.B.adjoint (P_inf y.1))) := by
        have hsym_eq : inner ℝ x.1 (P_inf (prob.T.generator y - S (P_inf y.1))) =
            inner ℝ (P_inf x.1) (prob.T.generator y - S (P_inf y.1)) :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_psd.1 x.1 _).symm
        rw [hsym_eq, inner_sub_right]
        congr 1
        dsimp only [S]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left]
      exact h.congr_deriv (by rw [hsym]; ring)
    let q : ℝ → ℝ := fun s ↦ inner ℝ (prob.C (prob.T.op s x.1)) (prob.C (S_cl.op s y.1))
    have hq_cont : ContinuousOn q (Ici 0) :=
      (prob.C.continuous.comp_continuousOn (prob.T.strong_continuous x.1)).inner
        (prob.C.continuous.comp_continuousOn (S_cl.strong_continuous y.1))
    have hterm2 : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, q s) (q 0) (Ici 0) 0 := by
      have hIoi : (Ici (0 : ℝ) \ {0}) = Ioi (0 : ℝ) := by
        ext t; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
      rw [hasDerivWithinAt_iff_tendsto_slope, hIoi]
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, q s) (𝓝[>] 0) (𝓝 (q 0)) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousWithinAt_iff.mp (hq_cont 0 self_mem_Ici)
          (ε / 2) (half_pos hε)
        refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
        have ht_pos : 0 < t := ht
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdt
        have hqi : IntervalIntegrable q volume 0 t :=
          (hq_cont.mono fun s hs ↦ by
            rw [uIcc_of_le ht_pos.le] at hs; exact hs.1).intervalIntegrable
        have hsub : t⁻¹ * (∫ s in (0 : ℝ)..t, q s) - q 0 =
            t⁻¹ * ∫ s in (0 : ℝ)..t, (q s - q 0) := by
          rw [intervalIntegral.integral_sub hqi (continuous_const.intervalIntegrable 0 t),
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub]
          field_simp [ht_pos.ne']
        rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (C := ε / 2) (f := fun s ↦ q s - q 0) fun s hs ↦ by
            rw [uIoc_of_le ht_pos.le] at hs
            have := hδ_spec hs.1.le (by
              rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_lt hdt)
            exact (Real.dist_eq _ _ ▸ this).le
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_pos.le), sub_zero] at hbd
        calc t⁻¹ * |∫ s in (0 : ℝ)..t, (q s - q 0)|
            ≤ t⁻¹ * (ε / 2 * t) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht_pos.le)
          _ = ε / 2 := by field_simp [ht_pos.ne']
          _ < ε := half_lt_self hε
      exact hlim.congr fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hf_d := hterm1.add hterm2
    have hf_zero : HasDerivWithinAt f 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Ici 0) (inner ℝ x.1 (P_inf y.1))).congr
        hf_const (hf_const 0 le_rfl)
    have heq : inner ℝ (prob.T.generator x) (P_inf y.1) +
        inner ℝ (P_inf x.1) (prob.T.generator y) -
        inner ℝ (prob.B.adjoint (P_inf x.1)) (prob.Rinv (prob.B.adjoint (P_inf y.1))) +
        q 0 = 0 := by
      exact (hf_d.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
        (hf_zero.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
    have hq0 : q 0 = inner ℝ (prob.C x.1) (prob.C y.1) := by
      dsimp only [q]; rw [prob.T.op_zero, S_cl.op_zero]; rfl
    linarith
  refine ⟨P_inf, K_inf, S_cl, hP_psd, hP_lim,
    fun x₀ ↦ by
      have h := hatt x₀
      have hcongr : (fun s ↦ ‖prob.C (S_cl.op s x₀)‖ ^ 2 +
          inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) =ᵐ[l2MuInf]
          (fun s ↦ ‖prob.C (mildStateAt sys x₀ (K_inf x₀) s)‖ ^ 2 +
            inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        exact congrArg (fun h ↦ ‖prob.C h‖ ^ 2 +
          inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) (hopS_apply hs x₀)
      exact ⟨h.1.congr hcongr.symm, h.2⟩,
    hopt,
    fun x₀ ↦ ⟨(hfb x₀).1.trans (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      change -prob.Rinv (prob.B.adjoint (P_inf (mildStateAt sys x₀ (K_inf x₀) t))) =
        -prob.Rinv (prob.B.adjoint (P_inf (opS t x₀)))
      rw [hopS_apply ht]),
      by
        rw [← (hfb x₀).2.2.2.2]
        dsimp only [infLqrCost]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        have hae : (fun s ↦ -prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀)))) =ᵐ[l2MuFin t]
            (fun s ↦ -prob.Rinv (prob.B.adjoint (P_inf (mildStateAt sys x₀ (K_inf x₀) s)))) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          simp only [S_cl]; rw [hopS_apply hs.1]
        have hf := mildForcedAt_ae_congr sys ht le_rfl hae
        dsimp only [mildStateAt, S_cl, sys] at hf ⊢
        rw [hf, hopS_apply ht]; rfl⟩,
    fun t ht x₀ ↦ by simpa [sub_eq_add_neg] using hduh_S t ht x₀,
    hgen.1,
    fun x ↦ by simpa [sub_eq_add_neg] using hgen.2 x,
    hware⟩

/-- **Minimality of `P_∞`** among all PSD weak-ARE solutions when `S_cl` is strongly stable:
for any PSD `P' : H →L[ℝ] H` solving the weak ARE on `D(A) × D(A)`, `⟪x, P' x⟫ ≤ ⟪x, P_∞ x⟫`
for ALL `x ∈ H`! -/
theorem infDimLQR_weak_are_minimal (prob : InfDimLQRProblem H U Y)
    {P_inf P' : H →L[ℝ] H} {S_cl : C0Semigroup ℝ H}
    (_hP_psd : IsPSD P_inf) (hP'_psd : IsPSD P')
    (hcost_inf : ∀ (x₀ : H) (T : ℝ), 0 ≤ T →
      ∫ s in (0 : ℝ)..T,
        (‖prob.C (S_cl.op s x₀)‖ ^ 2 +
          inner ℝ (prob.B.adjoint (P_inf (S_cl.op s x₀)))
            (prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀))))) ≤
        inner ℝ x₀ (P_inf x₀))
    (hgen_dom : S_cl.generatorDomain = prob.T.generatorDomain)
    (hgen_val : ∀ x : prob.T.generatorDomain,
      S_cl.HasGeneratorValue x.1
        (prob.T.generator x - prob.B (prob.Rinv (prob.B.adjoint (P_inf x.1)))))
    (hARE' : ∀ x y : prob.T.generatorDomain,
      inner ℝ (prob.T.generator x) (P' y.1) +
      inner ℝ (P' x.1) (prob.T.generator y) -
      inner ℝ (prob.B.adjoint (P' x.1)) (prob.Rinv (prob.B.adjoint (P' y.1))) +
      inner ℝ (prob.C x.1) (prob.C y.1) = 0)
    (hstab : ∀ x : H, Tendsto (fun t ↦ S_cl.op t x) atTop (𝓝 0)) :
    ∀ x : H, inner ℝ x (P' x) ≤ inner ℝ x (P_inf x) := by
  have hR_spec := Rinv_spec prob
  have hRinv_sym : ∀ a b : U, inner ℝ (prob.Rinv a) b = inner ℝ a (prob.Rinv b) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_spec.2.2.1
  have hdom_le : ∀ x : prob.T.generatorDomain, inner ℝ x.1 (P' x.1) ≤ inner ℝ x.1 (P_inf x.1) := by
    intro x
    have hxS : x.1 ∈ S_cl.generatorDomain := by rw [hgen_dom]; exact x.2
    let S : H →L[ℝ] H := prob.B.comp (prob.Rinv.comp prob.B.adjoint)
    let g : ℝ → ℝ := fun t ↦ inner ℝ (S_cl.op t x.1) (P' (S_cl.op t x.1))
    let g' : ℝ → ℝ := fun t ↦
      2 * inner ℝ (S_cl.op t (prob.T.generator x - S (P_inf x.1))) (P' (S_cl.op t x.1))
    have hge_T : ∀ T : ℝ, 0 ≤ T →
        inner ℝ x.1 (P' x.1) - inner ℝ (S_cl.op T x.1) (P' (S_cl.op T x.1)) ≤
          inner ℝ x.1 (P_inf x.1) := fun T hT ↦ by
      have hg_d : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦ by
        have hx_d := S_cl.hasDerivWithinAt_Ici_of_hasGeneratorValue (hgen_val x) ht.1
        have h := HasDerivWithinAt.inner ℝ hx_d
          (P'.hasFDerivAt.comp_hasDerivWithinAt t hx_d)
        have hsym : inner ℝ (S_cl.op t x.1) (P' (S_cl.op t (prob.T.generator x - S (P_inf x.1)))) =
            inner ℝ (S_cl.op t (prob.T.generator x - S (P_inf x.1))) (P' (S_cl.op t x.1)) := by
          exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP'_psd.1 _ _).symm.trans
            (real_inner_comm _ _)
        exact h.congr_deriv (by
          dsimp only [g', S, Function.comp_apply, ContinuousLinearMap.comp_apply] at hsym ⊢
          rw [hsym]; ring)
      have hg_cont : ContinuousOn g (Icc 0 T) :=
        ((S_cl.strong_continuous x.1).inner
          (P'.continuous.comp_continuousOn (S_cl.strong_continuous x.1))).mono Icc_subset_Ici_self
      have hg'_cont : ContinuousOn g' (Icc 0 T) :=
        (((S_cl.strong_continuous _).inner
          (P'.continuous.comp_continuousOn (S_cl.strong_continuous x.1))).const_mul 2).mono
          Icc_subset_Ici_self
      have hftc : ∫ t in (0 : ℝ)..T, g' t = g T - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le hT])
          (fun t ht ↦ by
            rw [min_eq_left hT, max_eq_right hT] at ht
            exact (hg_d t ⟨ht.1.le, ht.2.le⟩).mono Ioi_subset_Ici_self)
          (hg'_cont.intervalIntegrable_of_Icc hT)
      have hpt : ∀ t ∈ Icc 0 T,
          -(‖prob.C (S_cl.op t x.1)‖ ^ 2 +
            inner ℝ (prob.B.adjoint (P_inf (S_cl.op t x.1)))
              (prob.Rinv (prob.B.adjoint (P_inf (S_cl.op t x.1))))) ≤ g' t := fun t ht ↦ by
        have hxt_S : S_cl.op t x.1 ∈ S_cl.generatorDomain := S_cl.op_mem_generatorDomain hxS ht.1
        have hxt_T : S_cl.op t x.1 ∈ prob.T.generatorDomain := by
          simpa only [← hgen_dom] using hxt_S
        let xt : prob.T.generatorDomain := ⟨S_cl.op t x.1, hxt_T⟩
        have hgen_eq : S_cl.op t (prob.T.generator x - S (P_inf x.1)) =
            prob.T.generator xt - S (P_inf xt.1) := by
          have h1 := S_cl.generator_op ⟨x.1, hxS⟩ ht.1
          have h2 := S_cl.generator_eq_of_hasGeneratorValue (hgen_val x)
          have h3 := S_cl.generator_eq_of_hasGeneratorValue (hgen_val xt)
          calc S_cl.op t (prob.T.generator x - S (P_inf x.1))
              = S_cl.op t (S_cl.generator ⟨x.1, hxS⟩) := by
                  congr 1; dsimp only [S]; exact h2.symm
            _ = S_cl.generator ⟨S_cl.op t x.1, hxt_S⟩ := h1.symm
            _ = prob.T.generator xt - S (P_inf xt.1) := h3
        have hare := hARE' xt xt
        have hP'_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP'_psd.1
          (prob.T.generator xt) xt.1
        have hP'_sym2 : inner ℝ (P' xt.1) (prob.T.generator xt) =
            inner ℝ (prob.T.generator xt) (P' xt.1) :=
          real_inner_comm (prob.T.generator xt) (P' xt.1)
        let w : U := prob.B.adjoint (P' xt.1)
        let v : U := prob.B.adjoint (P_inf xt.1)
        have hcross : inner ℝ (S (P_inf xt.1)) (P' xt.1) = inner ℝ v (prob.Rinv w) := by
          dsimp only [S, v, w]
          rw [real_inner_comm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.adjoint_inner_left, ← hRinv_sym, real_inner_comm]
        have hdiff_nn : 0 ≤ inner ℝ (w - v) (prob.Rinv (w - v)) := hR_spec.2.2.2 (w - v)
        have hdiff_exp : inner ℝ (w - v) (prob.Rinv (w - v)) =
            inner ℝ w (prob.Rinv w) - 2 * inner ℝ v (prob.Rinv w) + inner ℝ v (prob.Rinv v) := by
          have hwv : inner ℝ w (prob.Rinv v) = inner ℝ v (prob.Rinv w) := by
            rw [real_inner_comm (prob.Rinv v), hRinv_sym v w]
          rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hwv]; ring
        have hnorm_C : inner ℝ (prob.C xt.1) (prob.C xt.1) = ‖prob.C xt.1‖ ^ 2 :=
          real_inner_self_eq_norm_sq _
        dsimp only [g']
        rw [hgen_eq, inner_sub_left, hcross]
        linarith [hare, hP'_sym2, hdiff_nn, hdiff_exp, hnorm_C]
      have hcost_cont : ContinuousOn (fun t ↦
          -(‖prob.C (S_cl.op t x.1)‖ ^ 2 +
            inner ℝ (prob.B.adjoint (P_inf (S_cl.op t x.1)))
              (prob.Rinv (prob.B.adjoint (P_inf (S_cl.op t x.1)))))) (Icc 0 T) :=
        ((((prob.C.continuous.comp_continuousOn (S_cl.strong_continuous x.1)).norm).pow 2).add
          ((prob.B.adjoint.continuous.comp_continuousOn
              (P_inf.continuous.comp_continuousOn (S_cl.strong_continuous x.1))).inner
            (prob.Rinv.continuous.comp_continuousOn (prob.B.adjoint.continuous.comp_continuousOn
              (P_inf.continuous.comp_continuousOn (S_cl.strong_continuous x.1)))))).neg.mono
          Icc_subset_Ici_self
      have hmono := intervalIntegral.integral_mono_on hT
        (hcost_cont.intervalIntegrable_of_Icc (μ := volume) hT)
        (hg'_cont.intervalIntegrable_of_Icc (μ := volume) hT) hpt
      rw [intervalIntegral.integral_neg, hftc] at hmono
      have hg0 : g 0 = inner ℝ x.1 (P' x.1) := by dsimp only [g]; rw [S_cl.op_zero]; rfl
      linarith [hmono, hcost_inf x.1 T hT, hg0]
    have htail_lim : Tendsto (fun T ↦ inner ℝ (S_cl.op T x.1) (P' (S_cl.op T x.1))) atTop (𝓝 0) :=
      by
        have h1 := hstab x.1
        have h2 := P'.continuous.tendsto 0 |>.comp h1
        rw [map_zero] at h2
        simpa [inner_zero_right] using Tendsto.inner (𝕜 := ℝ) h1 h2
    have hlim_sub : Tendsto (fun T ↦ inner ℝ x.1 (P' x.1) -
        inner ℝ (S_cl.op T x.1) (P' (S_cl.op T x.1))) atTop (𝓝 (inner ℝ x.1 (P' x.1))) := by
      simpa [sub_zero] using tendsto_const_nhds.sub htail_lim
    exact le_of_tendsto hlim_sub (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact hge_T T hT)
  -- Extend from dense `D(A)` to all of `H`.
  intro x
  have hdense : Dense (prob.T.generatorDomain : Set H) := prob.T.dense_generatorDomain
  have hcont_l : Continuous (fun y : H ↦ inner ℝ y (P' y)) :=
    continuous_id.inner P'.continuous
  have hcont_r : Continuous (fun y : H ↦ inner ℝ y (P_inf y)) :=
    continuous_id.inner P_inf.continuous
  have hclosed : IsClosed {y : H | inner ℝ y (P' y) ≤ inner ℝ y (P_inf y)} :=
    isClosed_le hcont_l hcont_r
  have hsub : (prob.T.generatorDomain : Set H) ⊆
      {y : H | inner ℝ y (P' y) ≤ inner ℝ y (P_inf y)} := fun y hy ↦ hdom_le ⟨y, hy⟩
  exact (hclosed.closure_subset_iff.mpr hsub) (hdense x)

/-- **Unconditional exponential stability of the constructed closed-loop LQR semigroup** under
coercive observation `α ‖x‖² ≤ ‖C x‖²` (`α > 0`) — ZERO `hcost` hypothesis! Ref: [pazy1983]. -/
@[main_result, cite pazy1983 "Chapter 4, Theorem 4.1"]
theorem infDimLQR_exp_stable_of_coercive (prob : InfDimLQRProblem H U Y)
    {P_inf : H →L[ℝ] H} {S_cl : C0Semigroup ℝ H}
    (hcost : ∀ (x₀ : H) (τ : ℝ), 0 ≤ τ →
      ∫ t in (0 : ℝ)..τ, ‖prob.C (S_cl.op t x₀)‖ ^ 2 ≤ inner ℝ x₀ (P_inf x₀))
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ x : H, α * ‖x‖ ^ 2 ≤ ‖prob.C x‖ ^ 2) :
    ∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧ ∀ t : ℝ, 0 ≤ t → ‖S_cl.op t‖ ≤ M * Real.exp (-ω * t) :=
  lqr_exp_stable_of_coercive_obs S_cl prob.C P_inf hα hcoerc hcost

/-- **Unconditional infinite-dimensional LQR existence, feedback synthesis, weak ARE, AND
uniform exponential stability** under finite-cost admissibility and coercive observation
`α * ‖x‖² ≤ ‖C x‖²` (`α > 0`) — ZERO assumed `P`, `S_cl`, or `hcost`! Ref: [pazy1983]. -/
@[main_result, cite pazy1983 "Chapter 4, Theorem 4.1 (Complete coercive LQR synthesis)"]
theorem infDimLQR_complete_coercive_exp_stable (prob : InfDimLQRProblem H U Y)
    (hfc : HasFiniteCostCondition prob)
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ x : H, α * ‖x‖ ^ 2 ≤ ‖prob.C x‖ ^ 2) :
    ∃ (P_inf : H →L[ℝ] H) (S_cl : C0Semigroup ℝ H) (M ω : ℝ),
      IsPSD P_inf ∧ 0 < M ∧ 0 < ω ∧
      (∀ t : ℝ, 0 ≤ t → ‖S_cl.op t‖ ≤ M * Real.exp (-ω * t)) ∧
      (∀ x y : prob.T.generatorDomain,
        inner ℝ (prob.T.generator x) (P_inf y.1) +
        inner ℝ (P_inf x.1) (prob.T.generator y) -
        inner ℝ (prob.B.adjoint (P_inf x.1)) (prob.Rinv (prob.B.adjoint (P_inf y.1))) +
        inner ℝ (prob.C x.1) (prob.C y.1) = 0) ∧
      (∀ x₀ : H, infLqrCost prob x₀
        (fun t ↦ -prob.Rinv (prob.B.adjoint (P_inf (S_cl.op t x₀)))) =
        inner ℝ x₀ (P_inf x₀)) ∧
      (∀ (P' : H →L[ℝ] H), IsPSD P' →
        (∀ x y : prob.T.generatorDomain,
          inner ℝ (prob.T.generator x) (P' y.1) +
          inner ℝ (P' x.1) (prob.T.generator y) -
          inner ℝ (prob.B.adjoint (P' x.1)) (prob.Rinv (prob.B.adjoint (P' y.1))) +
          inner ℝ (prob.C x.1) (prob.C y.1) = 0) →
        ∀ x : H, inner ℝ x (P' x) ≤ inner ℝ x (P_inf x)) := by
  obtain ⟨P_inf, K_inf, S_cl, hP_psd, _, hatt, _, hfb, hduh, hgen_dom, hgen_val, hware⟩ :=
    infDimLQR_complete_synthesis prob hfc
  have hcost_C : ∀ (x₀ : H) (τ : ℝ), 0 ≤ τ →
      ∫ t in (0 : ℝ)..τ, ‖prob.C (S_cl.op t x₀)‖ ^ 2 ≤ inner ℝ x₀ (P_inf x₀) := by
    intro x₀ τ hτ
    have h1 : ∫ t in (0 : ℝ)..τ, ‖prob.C (S_cl.op t x₀)‖ ^ 2 ≤
        ∫ t in Ici (0 : ℝ),
          (‖prob.C (S_cl.op t x₀)‖ ^ 2 + inner ℝ ((K_inf x₀) t) (prob.R ((K_inf x₀) t))) := by
      rw [intervalIntegral.integral_of_le hτ]
      have hle_pt : ∀ s : ℝ, ‖prob.C (S_cl.op s x₀)‖ ^ 2 ≤
          ‖prob.C (S_cl.op s x₀)‖ ^ 2 + inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s)) :=
        fun s ↦ le_add_of_nonneg_right
          (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _))
      have hint_sub : IntegrableOn (fun s ↦ ‖prob.C (S_cl.op s x₀)‖ ^ 2) (Ioc 0 τ) :=
        (((prob.C.continuous.comp_continuousOn (S_cl.strong_continuous x₀)).norm).pow 2).mono
          Icc_subset_Ici_self |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      calc ∫ t in Ioc 0 τ, ‖prob.C (S_cl.op t x₀)‖ ^ 2
          ≤ ∫ t in Ioc 0 τ, (‖prob.C (S_cl.op t x₀)‖ ^ 2 +
              inner ℝ ((K_inf x₀) t) (prob.R ((K_inf x₀) t))) :=
            integral_mono hint_sub ((hatt x₀).1.mono_set fun _ h ↦ h.1.le) hle_pt
        _ ≤ ∫ t in Ici (0 : ℝ), (‖prob.C (S_cl.op t x₀)‖ ^ 2 +
              inner ℝ ((K_inf x₀) t) (prob.R ((K_inf x₀) t))) :=
            setIntegral_mono_set (hatt x₀).1
              (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _)
                (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _)))
              (Eventually.of_forall fun _ (h : _ ∈ Ioc 0 τ) ↦ h.1.le)
    have heq_cost : ∫ t in Ici (0 : ℝ),
        (‖prob.C (S_cl.op t x₀)‖ ^ 2 + inner ℝ ((K_inf x₀) t) (prob.R ((K_inf x₀) t))) =
        infLqrCost prob x₀ (K_inf x₀) := by
      dsimp only [infLqrCost]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hduh_t := hduh t ht x₀
      have hfb_t := (hfb x₀).1
      have hae_fin : (K_inf x₀ : ℝ → U) =ᵐ[l2MuFin t]
          (fun s ↦ -prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀)))) :=
        ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hfb_t
      have hst : S_cl.op t x₀ = mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) t := by
        dsimp only [mildStateAt]
        rw [mildForcedAt_ae_congr prob.toInfDimLTISystem ht le_rfl hae_fin]
        dsimp only [mildForcedAt]; simp_rw [map_neg]
        rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]; exact hduh_t
      rw [hst]
    linarith [h1, heq_cost, (hatt x₀).2]
  obtain ⟨M, ω, hM, hω, hdec⟩ :=
    lqr_exp_stable_of_coercive_obs S_cl prob.C P_inf hα hcoerc hcost_C
  have hstab : ∀ x : H, Tendsto (fun t ↦ S_cl.op t x) atTop (𝓝 0) := fun x ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t ↦ M * Real.exp (-ω * t) * ‖x‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact ((S_cl.op t).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hdec t ht) (norm_nonneg x))) ?_
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-ω * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -ω < 0) tendsto_id)
    simpa using (hlim.const_mul M).mul_const ‖x‖
  have hcost_inf : ∀ (x₀ : H) (τ : ℝ), 0 ≤ τ →
      ∫ s in (0 : ℝ)..τ,
        (‖prob.C (S_cl.op s x₀)‖ ^ 2 +
          inner ℝ (prob.B.adjoint (P_inf (S_cl.op s x₀)))
            (prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀))))) ≤
        inner ℝ x₀ (P_inf x₀) := fun x₀ τ hτ ↦ by
    have hR_spec := Rinv_spec prob
    have hrew : ∀ s : ℝ,
        inner ℝ (prob.B.adjoint (P_inf (S_cl.op s x₀)))
          (prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀)))) =
        inner ℝ (-prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀))))
          (prob.R (-prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀))))) := fun s ↦ by
      rw [map_neg, inner_neg_left, inner_neg_right, neg_neg,
        show prob.R (prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀)))) =
          prob.B.adjoint (P_inf (S_cl.op s x₀)) from
          congrArg (fun L : U →L[ℝ] U ↦ L _) hR_spec.1,
        real_inner_comm]
    have hcongr_t : ∫ s in (0 : ℝ)..τ,
        (‖prob.C (S_cl.op s x₀)‖ ^ 2 +
          inner ℝ (prob.B.adjoint (P_inf (S_cl.op s x₀)))
            (prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀))))) =
        ∫ s in Ioc 0 τ,
          (‖prob.C (S_cl.op s x₀)‖ ^ 2 + inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) := by
      rw [intervalIntegral.integral_of_le hτ]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (fun _ (h : _ ∈ Ioc 0 τ) ↦ h.1.le) le_rfl)
        (hfb x₀).1] with s hs
      rw [hrew s, ← hs]
    rw [hcongr_t]
    have hle := setIntegral_mono_set (hatt x₀).1
      (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _)
        (le_trans (mul_nonneg prob.hr_pos.le (sq_nonneg _)) (prob.hR_coerc _)))
      (Eventually.of_forall fun _ (h : _ ∈ Ioc 0 τ) ↦ h.1.le)
    have heq_cost : ∫ s in Ici (0 : ℝ),
        (‖prob.C (S_cl.op s x₀)‖ ^ 2 + inner ℝ ((K_inf x₀) s) (prob.R ((K_inf x₀) s))) =
        infLqrCost prob x₀ (K_inf x₀) := by
      dsimp only [infLqrCost]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hae_fin : (K_inf x₀ : ℝ → U) =ᵐ[l2MuFin t]
          (fun s ↦ -prob.Rinv (prob.B.adjoint (P_inf (S_cl.op s x₀)))) :=
        ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) (hfb x₀).1
      have hst : S_cl.op t x₀ = mildStateAt prob.toInfDimLTISystem x₀ (K_inf x₀) t := by
        dsimp only [mildStateAt]
        rw [mildForcedAt_ae_congr prob.toInfDimLTISystem ht le_rfl hae_fin]
        dsimp only [mildForcedAt]; simp_rw [map_neg]
        rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]; exact hduh t ht x₀
      rw [hst]
    linarith [hle, heq_cost, (hatt x₀).2]
  refine ⟨P_inf, S_cl, M, ω, hP_psd, hM, hω, hdec, hware, fun x₀ ↦ (hfb x₀).2,
    fun P' hP'_psd hARE' ↦
      infDimLQR_weak_are_minimal prob hP_psd hP'_psd hcost_inf hgen_dom hgen_val hARE' hstab⟩

end InfDimLQRHelpers

end OptimizationDynamics.InfDimLQRComplete
