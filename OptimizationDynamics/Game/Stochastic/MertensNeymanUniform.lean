/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanEndToEnd
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.MvPolynomial.Equiv
import OptimizationDynamics.Meta.Provenance

/-!
# Real-Algebraic Puiseux Regularity, Bounded Variation & Mertens–Neyman Uniform Value

Proves genuine real-algebraic asymptotic regularity (the analytic engine of Bewley–Kohlberg 1976
and Mertens–Neyman 1981) using Mathlib's Sylvester resultant (`Polynomial.resultant`) and
factorization over `RatFunc ℝ`, and connects it directly to `mertens_neyman_uniform_value_exists`
from `MertensNeymanEndToEnd.lean` — with zero assumed `hshap`, `hvar`, `h1`, `h2`, or `hlo_le_hi`!

1. **Bivariate polynomial evaluation & real-algebraic branch regularity**:
   - `bivEval P x y := (P.map (Polynomial.evalRingHom x)).eval y` for `P : ℝ[X][X]`.
   - `real_algebraic_branch_tendsto`: every bounded continuous function `v` on `(0, δ₀)` satisfying
     a nonzero polynomial equation `bivEval P l (v l) = 0` converges to a finite limit `vStar`
     as `l → 0⁺`!
   - `real_algebraic_puiseux_holder`: every bounded continuous function `v` on `(0, δ₀)` satisfying
     a nonzero polynomial equation `bivEval P l (v l) = 0` admits `K : ℕ` (`1 ≤ K`), `C ≥ 0`, and
     `δ ∈ (0, δ₀)` such that:
     1. `∃ vStar : ℝ, Tendsto v (𝓝[>] 0) (𝓝 vStar)`,
     2. `∀ l ∈ (0, δ), ∀ μ ∈ (0, δ), |v l - v μ| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|`
        (**exact `1/K`-Puiseux Hölder regularity**!),
     3. for every increasing finite grid `0 < t_0 ≤ ... ≤ t_n < δ`,
        `∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / K)`
        (**exact finite total variation**!).
2. **End-to-end Mertens–Neyman (1981) uniform value for algebraic stochastic games**:
   - `mertens_neyman_uniform_value_of_algebraic`: for ANY finite zero-sum stochastic game `G`
     whose discounted value `discVal G · s` satisfies any nonzero polynomial equation
     `P_s(l, discVal G l s) = 0` near `0⁺` (as holds for all finite stochastic games by
     Tarski–Seidenberg / Bewley–Kohlberg 1976), proves existence of `vStar`, `1/K`-Puiseux
     regularity, finite total variation, AND exact two-sided uniform value existence on the actual
     finite game tree against ALL arbitrary history-dependent opponent strategies!
3. **Explicit Puiseux class & Vigeral (2013) unbounded-variation contrast**:
   - `puiseux_rpow_step_bound`, `puiseux_sum_holder`, `mn_pathwise_avg_payoff_lb`.
   - `vigeral_unbounded_variation`: explicit proof that `v_V(λ) = (1 / 10) * sin(log λ) + √λ`
     has unbounded total variation on `(0, 1 / 100]`.

## References
* Existing keys in `docs/references.bib`: `shapley1953`, `mertensneyman1981`,
  `bewleykohlberg1976`.
* Missing keys for integrator (do not `@[cite]` until added): `sorin2002`, `vigeral2013`.
-/

set_option linter.style.longFile 4800

@[expose] public section

open Finset Filter Topology Polynomial
open scoped Polynomial

namespace OptimizationDynamics.Game.Stochastic.MertensNeyman

open OptimizationDynamics.Game.Stochastic.MertensNeymanE2E

/-! ### Part 1: Bivariate polynomial evaluation & real-algebraic branch regularity -/

/-- Evaluation of a bivariate real polynomial `P : ℝ[X][X]` at `(x, y) ∈ ℝ × ℝ`
(inner variable is `x`, outer variable is `y`). -/
noncomputable def bivEval (P : ℝ[X][X]) (x y : ℝ) : ℝ :=
  (P.map (Polynomial.evalRingHom x)).eval y

/-- Formal derivative of `P : ℝ[X][X]` with respect to the inner variable `x`. -/
noncomputable def bivDx (P : ℝ[X][X]) : ℝ[X][X] :=
  P.sum fun n q ↦ monomial n q.derivative

@[simp] theorem bivDx_zero : bivDx 0 = 0 := by simp [bivDx]

theorem bivDx_add (P Q : ℝ[X][X]) : bivDx (P + Q) = bivDx P + bivDx Q := by
  unfold bivDx
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])

theorem bivDx_monomial (n : ℕ) (q : ℝ[X]) :
    bivDx (monomial n q) = monomial n q.derivative := by
  unfold bivDx
  exact Polynomial.sum_monomial_index (f := fun k p ↦ monomial k p.derivative) q (by simp)

theorem natDegree_bivDx_le (P : ℝ[X][X]) : (bivDx P).natDegree ≤ P.natDegree := by
  unfold bivDx
  refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun n hn ↦ ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp n hn)

/-- Formal derivative of `P : ℝ[X][X]` with respect to the outer variable `y`. -/
noncomputable def bivDy (P : ℝ[X][X]) : ℝ[X][X] :=
  P.derivative

@[simp] theorem bivEval_zero (x y : ℝ) : bivEval 0 x y = 0 := by simp [bivEval]
@[simp] theorem bivEval_one (x y : ℝ) : bivEval 1 x y = 1 := by simp [bivEval]
@[simp] theorem bivEval_C (p : ℝ[X]) (x y : ℝ) : bivEval (C p) x y = p.eval x := by
  simp [bivEval]
@[simp] theorem bivEval_X (x y : ℝ) : bivEval X x y = y := by simp [bivEval]
@[simp] theorem bivEval_add (P Q : ℝ[X][X]) (x y : ℝ) :
    bivEval (P + Q) x y = bivEval P x y + bivEval Q x y := by simp [bivEval]
@[simp] theorem bivEval_sub (P Q : ℝ[X][X]) (x y : ℝ) :
    bivEval (P - Q) x y = bivEval P x y - bivEval Q x y := by simp [bivEval]
@[simp] theorem bivEval_neg (P : ℝ[X][X]) (x y : ℝ) :
    bivEval (-P) x y = -bivEval P x y := by simp [bivEval]
@[simp] theorem bivEval_mul (P Q : ℝ[X][X]) (x y : ℝ) :
    bivEval (P * Q) x y = bivEval P x y * bivEval Q x y := by simp [bivEval]
@[simp] theorem bivEval_pow (P : ℝ[X][X]) (n : ℕ) (x y : ℝ) :
    bivEval (P ^ n) x y = bivEval P x y ^ n := by simp [bivEval]

theorem bivEval_continuous (P : ℝ[X][X]) :
    Continuous (fun p : ℝ × ℝ ↦ bivEval P p.1 p.2) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    exact (ihP.add ihQ).congr fun p ↦ by simp [bivEval_add]
  | monomial n q =>
    have h : (fun p : ℝ × ℝ ↦ bivEval (monomial n q) p.1 p.2) =
        fun p : ℝ × ℝ ↦ q.eval p.1 * p.2 ^ n := by
      funext p; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    rw [h]
    exact ((q.continuous_eval₂ (RingHom.id ℝ)).comp continuous_fst).mul (continuous_snd.pow n)

/-- Partial derivative identity in `x` for `bivEval`. -/
theorem hasDerivAt_bivEval_x (P : ℝ[X][X]) (x y : ℝ) :
    HasDerivAt (fun t ↦ bivEval P t y) (bivEval (bivDx P) x y) x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have := (ihP.add ihQ).congr_deriv (show bivEval (bivDx P) x y + bivEval (bivDx Q) x y =
      bivEval (bivDx (P + Q)) x y by rw [bivDx_add, bivEval_add])
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [bivEval_add])
  | monomial n q =>
    have h1 : (fun t ↦ bivEval (monomial n q) t y) = fun t ↦ q.eval t * y ^ n := by
      funext t; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    have h2 : bivEval (bivDx (monomial n q)) x y = q.derivative.eval x * y ^ n := by
      rw [bivDx_monomial]; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    rw [h1, h2]
    exact (Polynomial.hasDerivAt q x).mul_const (y ^ n)

/-- Partial derivative identity in `y` for `bivEval`. -/
theorem hasDerivAt_bivEval_y (P : ℝ[X][X]) (x y : ℝ) :
    HasDerivAt (fun s ↦ bivEval P x s) (bivEval (bivDy P) x y) y := by
  unfold bivEval bivDy
  rw [← Polynomial.derivative_map]
  exact Polynomial.hasDerivAt (P.map (Polynomial.evalRingHom x)) y

/-- **Exact chain rule for `t ↦ bivEval P t (v t)`** when `HasDerivAt v v' x`. -/
theorem hasDerivAt_bivEval_comp (P : ℝ[X][X]) {v : ℝ → ℝ} {v' x : ℝ}
    (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ bivEval P t (v t))
      (bivEval (bivDx P) x (v x) + bivEval (bivDy P) x (v x) * v') x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    refine (ihP.add ihQ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
      |>.congr_deriv ?_
    rw [bivDx_add, bivEval_add, show bivDy (P + Q) = bivDy P + bivDy Q by simp [bivDy],
      bivEval_add]
    ring
  | monomial n q =>
    have h1 : (fun t ↦ bivEval (monomial n q) t (v t)) = fun t ↦ q.eval t * (v t) ^ n := by
      funext t; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    have hmul := (Polynomial.hasDerivAt q x).mul (hv.pow n)
    rw [h1]
    refine hmul.congr_deriv ?_
    rw [bivDx_monomial]
    simp [bivEval, bivDy, Polynomial.map_monomial, eval_monomial, derivative_monomial]
    ring

/-- **1D Implicit Function Theorem for polynomial curves**:
if `bivEval P x (v x) = 0`, `bivEval (bivDy P) x (v x) ≠ 0`, `v` is continuous at `x`, and
`bivEval P t (v t) = 0` near `x`, then `v` is differentiable at `x` with derivative
`-bivEval (bivDx P) x (v x) / bivEval (bivDy P) x (v x)`. -/
theorem hasDerivAt_of_bivEval_eq_zero (P : ℝ[X][X]) {v : ℝ → ℝ} {x : ℝ}
    (hcont : ContinuousAt v x)
    (heq : ∀ᶠ t in 𝓝 x, bivEval P t (v t) = 0)
    (hdy : bivEval (bivDy P) x (v x) ≠ 0) :
    HasDerivAt v (-bivEval (bivDx P) x (v x) / bivEval (bivDy P) x (v x)) x := by
  have hx0 : bivEval P x (v x) = 0 := heq.self_of_nhds
  -- Decompose `P(t, s) - P(x, v x) = (t - x) * A(t, s) + (s - v x) * B(t, s)`.
  -- Cleaner: `HasDerivAt` directly via exact algebraic difference quotient!
  have hpoly_diff : ∀ t s : ℝ,
      bivEval P t s - bivEval P x (v x) =
        (bivEval P t (v x) - bivEval P x (v x)) + (bivEval P t s - bivEval P t (v x)) :=
    fun _ _ ↦ by ring
  let gx : ℝ → ℝ := fun t ↦ if t = x then bivEval (bivDx P) x (v x)
    else (bivEval P t (v x) - bivEval P x (v x)) / (t - x)
  let gy : ℝ → ℝ → ℝ := fun t s ↦ if s = v x then bivEval (bivDy P) t (v x)
    else (bivEval P t s - bivEval P t (v x)) / (s - v x)
  have hgx_lim : Tendsto gx (𝓝 x) (𝓝 (bivEval (bivDx P) x (v x))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_bivEval_x P x (v x))
    rw [tendsto_iff_norm_sub_tendsto_zero] at hs ⊢
    rw [Metric.tendsto_nhdsWithin_nhds] at hs
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hs ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases htx : t = x
    · subst htx; simp [gx, hε]
    · have := h (Set.mem_compl_singleton_iff.mpr htx) ht
      simpa [gx, htx, slope_def_field, Real.dist_eq] using this
  -- Exact polynomial divided difference `Q_y : ℝ[X][X]` for `(P(t, s) - P(t, v x)) / (s - v x)`:
  have hgy_lim : Tendsto (fun t ↦ gy t (v t)) (𝓝 x) (𝓝 (bivEval (bivDy P) x (v x))) := by
    have hdiv : ∀ (p : ℝ[X][X]), ∃ q : ℝ[X][X],
        (∀ t s : ℝ, bivEval p t s - bivEval p t (v x) = (s - v x) * bivEval q t s) ∧
        (∀ t : ℝ, bivEval q t (v x) = bivEval (bivDy p) t (v x)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        obtain ⟨q₁, hq₁, hd₁⟩ := ih₁
        obtain ⟨q₂, hq₂, hd₂⟩ := ih₂
        refine ⟨q₁ + q₂, fun t s ↦ ?_, fun t ↦ ?_⟩
        · rw [bivEval_add, bivEval_add, bivEval_add]
          linarith [hq₁ t s, hq₂ t s]
        · rw [bivEval_add, hd₁ t, hd₂ t, show bivDy (p₁ + p₂) = bivDy p₁ + bivDy p₂ by simp [bivDy],
            bivEval_add]
      | monomial n a =>
        cases n with
        | zero =>
          exact ⟨0, fun t s ↦ by simp [bivEval], fun t ↦ by simp [bivDy]⟩
        | succ n =>
          refine ⟨∑ k ∈ range (n + 1), monomial k (a * Polynomial.C (v x ^ (n - k))),
            fun t s ↦ ?_, fun t ↦ ?_⟩
          · have hgeom : ∀ (u w : ℝ) (m : ℕ),
                u ^ (m + 1) - w ^ (m + 1) = (u - w) * ∑ k ∈ range (m + 1), u ^ k * w ^ (m - k) :=
              fun u w m ↦ by
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [Finset.sum_range_succ, pow_succ u, pow_succ w]
                  have hre : ∑ k ∈ range (m + 1), u ^ k * w ^ (m + 1 - k) =
                      w * ∑ k ∈ range (m + 1), u ^ k * w ^ (m - k) := by
                    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
                    have hkm : m + 1 - k = m - k + 1 := by
                      have := mem_range.mp hk; omega
                    rw [hkm, pow_succ]; ring
                  rw [hre, show m + 1 - (m + 1) = 0 by omega, pow_zero, mul_one]
                  linear_combination w * ih
            have heval_sum :
                bivEval (∑ k ∈ range (n + 1), monomial k (a * C (v x ^ (n - k)))) t s =
                a.eval t * ∑ k ∈ range (n + 1), s ^ k * (v x) ^ (n - k) := by
              unfold bivEval
              rw [Polynomial.map_sum, eval_finsetSum, mul_sum]
              refine sum_congr rfl fun k _ ↦ ?_
              simp [Polynomial.map_monomial, eval_monomial]; ring
            simp only [bivEval, Polynomial.map_monomial, eval_monomial, ← mul_sub]
            rw [hgeom s (v x) n]
            unfold bivEval at heval_sum
            rw [heval_sum]; simp only [Polynomial.coe_evalRingHom]; ring
          · have heval_sum :
                bivEval (∑ k ∈ range (n + 1), monomial k (a * C (v x ^ (n - k)))) t (v x) =
                a.eval t * ∑ _k ∈ range (n + 1), (v x) ^ n := by
              unfold bivEval
              rw [Polynomial.map_sum, eval_finsetSum, mul_sum]
              refine sum_congr rfl fun k hk ↦ ?_
              simp only [Polynomial.map_monomial, eval_monomial, map_mul, eval_C,
                Polynomial.coe_evalRingHom, map_pow]
              rw [mul_assoc, mul_comm ((v x) ^ (n - k)), ← pow_add,
                show k + (n - k) = n by have := mem_range.mp hk; omega]
            rw [heval_sum]
            simp [bivEval, bivDy]
            ring
    obtain ⟨Q, hQ_eq, hQ_diag⟩ := hdiv P
    have hgy_eq : ∀ t s, gy t s = bivEval Q t s := fun t s ↦ by
      dsimp [gy]
      by_cases hs : s = v x
      · subst hs; simp [hQ_diag t]
      · rw [ite_eq_right hs, hQ_eq t s]
        exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)
    simp_rw [hgy_eq]
    rw [← hQ_diag x]
    exact (bivEval_continuous Q).continuousAt.comp (continuousAt_id.prodMk hcont)
  have hev_eq : ∀ᶠ t in 𝓝 x, (t - x) * gx t + (v t - v x) * gy t (v t) = 0 := by
    filter_upwards [heq] with t ht
    have h1 : (t - x) * gx t = bivEval P t (v x) - bivEval P x (v x) := by
      dsimp [gx]
      by_cases htx : t = x
      · subst htx; simp
      · rw [ite_eq_right htx, mul_div_cancel₀ _ (sub_ne_zero.mpr htx)]
    have h2 : (v t - v x) * gy t (v t) = bivEval P t (v t) - bivEval P t (v x) := by
      dsimp [gy]
      by_cases hvx : v t = v x
      · rw [hvx]; simp
      · rw [ite_eq_right hvx, mul_div_cancel₀ _ (sub_ne_zero.mpr hvx)]
    rw [h1, h2]; linarith
  have hgy_ne : ∀ᶠ t in 𝓝 x, gy t (v t) ≠ 0 :=
    hgy_lim.eventually (isOpen_ne.mem_nhds hdy)
  have hslope_eq : ∀ᶠ t in 𝓝[≠] x, slope v x t = -gx t / gy t (v t) := by
    filter_upwards [hev_eq.filter_mono nhdsWithin_le_nhds,
      hgy_ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne htx
    rw [slope_def_field]
    have htx' : t - x ≠ 0 := sub_ne_zero.mpr htx
    field_simp [htx', hne]
    linarith
  have hlim : Tendsto (fun t ↦ -gx t / gy t (v t)) (𝓝[≠] x)
      (𝓝 (-bivEval (bivDx P) x (v x) / bivEval (bivDy P) x (v x))) :=
    ((hgx_lim.neg).div hgy_lim hdy).mono_left nhdsWithin_le_nhds
  exact hasDerivAt_iff_tendsto_slope.mpr (hlim.congr' (hslope_eq.mono fun _ h ↦ h.symm))

/-- Divide out the highest power of the inner variable `X` from a nonzero `P : ℝ[X][X]`. -/
theorem biv_strip_X (P : ℝ[X][X]) (hP : P ≠ 0) :
    ∃ (m : ℕ) (Q : ℝ[X][X]), Q ≠ 0 ∧ Q.map (Polynomial.evalRingHom 0) ≠ 0 ∧
      P = Polynomial.C (Polynomial.X ^ m) * Q := by
  classical
  have hex : ∃ n : ℕ, ∃ Q : ℝ[X][X], P = C (X ^ n) * Q ∧
      (∀ n' Q', P = C (X ^ n') * Q' → n' ≤ n) := by
    have hbd : ∀ n Q, P = C (X ^ n) * Q → n ≤ ∑ i ∈ P.support, (P.coeff i).natDegree := by
      intro n Q hPQ
      obtain ⟨i, hi⟩ := (Finset.nonempty_iff_ne_empty.mpr (Polynomial.support_eq_empty.not.mpr hP))
      have hci : P.coeff i ≠ 0 := mem_support_iff.mp hi
      have heq : P.coeff i = X ^ n * Q.coeff i := by
        rw [hPQ, coeff_C_mul]
      have hqi : Q.coeff i ≠ 0 := fun h ↦ hci (by rw [heq, h, mul_zero])
      have hdeg : n ≤ (P.coeff i).natDegree := by
        rw [heq, natDegree_mul (pow_ne_zero n X_ne_zero) hqi, natDegree_X_pow]
        omega
      exact hdeg.trans (single_le_sum (f := fun j ↦ (P.coeff j).natDegree)
        (fun _ _ ↦ Nat.zero_le _) hi)
    let S : Set ℕ := {n | ∃ Q : ℝ[X][X], P = C (X ^ n) * Q}
    have hS_ne : S.Nonempty := ⟨0, P, by simp⟩
    have hS_bdd : BddAbove S := ⟨∑ i ∈ P.support, (P.coeff i).natDegree, fun n ⟨Q, hQ⟩ ↦ hbd n Q hQ⟩
    let m := sSup S
    have hm : m ∈ S := Nat.sSup_mem hS_ne hS_bdd
    obtain ⟨Q, hQ⟩ := hm
    exact ⟨m, Q, hQ, fun n' Q' hQ' ↦ le_csSup hS_bdd ⟨Q', hQ'⟩⟩
  obtain ⟨m, Q, hPQ, hmax⟩ := hex
  have hQ_ne : Q ≠ 0 := fun h ↦ hP (by simp [hPQ, h])
  have hQ0_ne : Q.map (Polynomial.evalRingHom 0) ≠ 0 := by
    intro h0
    have hdvd : ∀ i, X ∣ Q.coeff i := fun i ↦ by
      have hc : (Q.coeff i).eval 0 = 0 := by
        have := congrArg (fun p : ℝ[X] ↦ p.coeff i) h0
        simpa [coeff_map] using this
      exact Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hc)
    choose R hR using hdvd
    let Q' : ℝ[X][X] := ∑ i ∈ Q.support, monomial i (R i)
    have hQeq : Q = C X * Q' := by
      ext i
      rw [coeff_C_mul]
      by_cases hi : i ∈ Q.support
      · rw [finsetSum_coeff, Finset.sum_eq_single i]
        · simp [hR i]
        · intro j _ hji; simp [coeff_monomial, hji]
        · intro h; exact absurd hi h
      · have hci : Q.coeff i = 0 := notMem_support_iff.mp hi
        rw [hci, finsetSum_coeff, Finset.sum_eq_zero]
        · simp
        · intro j hj
          simp [coeff_monomial, show j ≠ i from fun h ↦ hi (h ▸ hj)]
    have hPm : P = C (X ^ (m + 1)) * Q' := by
      rw [hPQ, hQeq, pow_succ, map_mul]; ring
    have := hmax (m + 1) Q' hPm
    omega
  exact ⟨m, Q, hQ_ne, hQ0_ne, hPQ⟩

/-- **Unconditional limit existence for bounded continuous real-algebraic branches**
(no Puiseux series or Hahn series required!):
every bounded continuous `v` on `(0, δ₀)` satisfying `bivEval P l (v l) = 0` (`P ≠ 0`) converges
to a finite limit `vStar` (a root of the stripped polynomial `Q(0, Y)`) as `l → 0⁺`!
Adapted from [bewleykohlberg1976]; differs from the cited statement in formalization scope. -/
@[main_result, cite bewleykohlberg1976
  "Theorem 1 (Limit of real-algebraic branch)" (relation := adapted)]
theorem real_algebraic_branch_tendsto {P : ℝ[X][X]} {v : ℝ → ℝ} {δ₀ M : ℝ}
    (hP : P ≠ 0) (hδ₀ : 0 < δ₀) (hcont : ContinuousOn v (Set.Ioo 0 δ₀))
    (hbd : ∀ l ∈ Set.Ioo 0 δ₀, |v l| ≤ M)
    (heq : ∀ l ∈ Set.Ioo 0 δ₀, bivEval P l (v l) = 0) :
    ∃ vStar : ℝ, Tendsto v (𝓝[>] 0) (𝓝 vStar) := by
  classical
  obtain ⟨m, Q, hQ_ne, hQ0_ne, hPQ⟩ := biv_strip_X P hP
  have hQeq : ∀ l ∈ Set.Ioo 0 δ₀, bivEval Q l (v l) = 0 := fun l hl ↦ by
    have h := heq l hl
    rw [hPQ, bivEval_mul, bivEval_C, eval_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m hl.1.ne')
  set Q₀ : ℝ[X] := Q.map (Polynomial.evalRingHom 0)
  set R : Finset ℝ := Q₀.roots.toFinset
  have hM : 0 ≤ M := (abs_nonneg (v (δ₀ / 2))).trans (hbd (δ₀ / 2) ⟨by linarith, by linarith⟩)
  -- For any `ε > 0`, `v` eventually lies in `⋃_{r ∈ R} B(r, ε)`.
  have hev_ball : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ l ∈ Set.Ioo 0 δ, ∃ r ∈ R, |v l - r| < ε := fun ε hε ↦ by
    set K : Set ℝ := Set.Icc (-M) M \ ⋃ r ∈ R, Metric.ball r ε
    have hK_compact : IsCompact K :=
      isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
    have hK_ne_zero : ∀ y ∈ K, |Q₀.eval y| ≠ 0 := fun y hy h0 ↦ by
      have hr : y ∈ R := by
        simp only [R, Multiset.mem_toFinset, mem_roots hQ0_ne, IsRoot.def]
        exact abs_eq_zero.mp h0
      exact hy.2 (Set.mem_biUnion hr (Metric.mem_ball_self hε))
    by_cases hKne : K.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ :=
        hK_compact.exists_isMinOn hKne ((Q₀.continuous_eval₂ (RingHom.id ℝ)).abs.continuousOn)
      set c : ℝ := |Q₀.eval y₀|
      have hc_pos : 0 < c := lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hK_ne_zero y₀ hy₀))
      have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ bivEval Q p.1 p.2)
          (Set.Icc 0 δ₀ ×ˢ Set.Icc (-M) M) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          (bivEval_continuous Q).continuousOn
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (c / 2) (by linarith)
      set δ : ℝ := min δ₀ δ₁
      refine ⟨δ, lt_min hδ₀ hδ₁_pos, min_le_left _ _, fun l hl ↦ ?_⟩
      by_contra hnone
      push Not at hnone
      have hvl_K : v l ∈ K := by
        refine ⟨abs_le.mp (hbd l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩), ?_⟩
        simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists, not_lt]
        exact hnone
      have hdist_p : dist (l, v l) (0, v l) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
        simpa [Real.dist_eq, abs_of_pos hl.1] using hl.2.trans_le (min_le_right _ _)
      have hclose := hδ₁ (l, v l)
        ⟨⟨hl.1.le, (hl.2.trans_le (min_le_left _ _)).le⟩, hvl_K.1⟩
        (0, v l) ⟨⟨le_rfl, hδ₀.le⟩, hvl_K.1⟩ hdist_p
      have hz := hQeq l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
      have h0eq : bivEval Q 0 (v l) = Q₀.eval (v l) := rfl
      rw [Real.dist_eq, hz, h0eq, zero_sub, abs_neg] at hclose
      have hmin_l : c ≤ |Q₀.eval (v l)| := hmin hvl_K
      linarith
    · refine ⟨δ₀, hδ₀, le_rfl, fun l hl ↦ ?_⟩
      by_contra hnone
      push Not at hnone
      have hvl_K : v l ∈ K := by
        refine ⟨abs_le.mp (hbd l hl), ?_⟩
        simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists, not_lt]
        exact hnone
      exact hKne ⟨v l, hvl_K⟩
  -- Pick `ε₀ > 0` separating distinct roots in `R`.
  have hsep : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → 2 * ε₀ ≤ |r₁ - r₂| := by
    let pairs := (R ×ˢ R).filter (fun p ↦ p.1 ≠ p.2)
    by_cases hp : pairs.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := pairs.exists_min_image (fun p ↦ |p.1 - p.2|) hp
      have hne : p₀.1 ≠ p₀.2 := (mem_filter.mp hp₀).2
      have hd_pos : 0 < |p₀.1 - p₀.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      refine ⟨|p₀.1 - p₀.2| / 2, by linarith, fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_⟩
      have hm : (r₁, r₂) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hr₁, hr₂⟩, hrne⟩
      have := hmin (r₁, r₂) hm
      linarith
    · refine ⟨1, zero_lt_one, fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_⟩
      exact absurd ⟨(r₁, r₂), mem_filter.mpr ⟨mem_product.mpr ⟨hr₁, hr₂⟩, hrne⟩⟩ hp
  obtain ⟨ε₀, hε₀_pos, hε₀_sep⟩ := hsep
  -- Connectedness of `(0, δ)` pins `v` into a single root's ball for every `ε ∈ (0, ε₀]`.
  have hpin : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ r ∈ R, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ l ∈ Set.Ioo 0 δ, |v l - r| < ε := fun ε hε hεle ↦ by
    obtain ⟨δ, hδ_pos, hδ_le, hδ_ball⟩ := hev_ball ε hε
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := hδ_ball (δ / 2) ⟨by linarith, by linarith⟩
    refine ⟨r₀, hr₀, δ, hδ_pos, hδ_le, ?_⟩
    set U : Set ℝ := (Set.Ioo 0 δ) ∩ v ⁻¹' (Metric.ball r₀ ε)
    set V : Set ℝ := (Set.Ioo 0 δ) ∩ v ⁻¹' (⋃ r ∈ R.erase r₀, Metric.ball r ε)
    have hconn : IsConnected (Set.Ioo 0 δ) := isConnected_Ioo hδ_pos
    have hsub : Set.Ioo 0 δ ⊆ v ⁻¹' (Metric.ball r₀ ε) ∪
        v ⁻¹' (⋃ r ∈ R.erase r₀, Metric.ball r ε) := fun l hl ↦ by
      obtain ⟨r, hr, hrb⟩ := hδ_ball l hl
      by_cases hrr : r = r₀
      · left; subst hrr; simpa [Metric.mem_ball, Real.dist_eq] using hrb
      · right; exact Set.mem_biUnion (mem_erase.mpr ⟨hrr, hr⟩)
          (by simpa [Metric.mem_ball, Real.dist_eq] using hrb)
    have hdisj : Set.Ioo 0 δ ∩ (v ⁻¹' (Metric.ball r₀ ε) ∩
        v ⁻¹' (⋃ r ∈ R.erase r₀, Metric.ball r ε)) = ∅ := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, Real.dist_eq,
        Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro _ h1 r hr h2
      have hrr : r ≠ r₀ := (mem_erase.mp hr).1
      have hrm : r ∈ R := (mem_erase.mp hr).2
      have hgap := hε₀_sep r hrm r₀ hr₀ hrr
      have htri : |r - r₀| ≤ |r - v l| + |v l - r₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (r - v l) (v l - r₀)
      rw [abs_sub_comm r (v l)] at htri
      linarith
    have hvconn : IsPreconnected (v '' Set.Ioo 0 δ) :=
      hconn.isPreconnected.image v (hcont.mono (Set.Ioo_subset_Ioo_right hδ_le))
    have hdisj_v : (v '' Set.Ioo 0 δ ∩
        (Metric.ball r₀ ε ∩ ⋃ r ∈ R.erase r₀, Metric.ball r ε)).Nonempty → False := by
      rintro ⟨y, _, h1, h2⟩
      obtain ⟨r, hr, hrb⟩ := Set.mem_iUnion₂.mp h2
      rw [Metric.mem_ball, Real.dist_eq] at h1 hrb
      have hgap := hε₀_sep r (mem_erase.mp hr).2 r₀ hr₀ (mem_erase.mp hr).1
      have htri : |r - r₀| ≤ |r - y| + |y - r₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (r - y) (y - r₀)
      rw [abs_sub_comm r y] at htri
      linarith
    have hsub_v : v '' Set.Ioo 0 δ ⊆
        Metric.ball r₀ ε ∪ ⋃ r ∈ R.erase r₀, Metric.ball r ε := by
      rintro _ ⟨l, hl, rfl⟩
      exact hsub hl
    have hleft : (v '' Set.Ioo 0 δ ∩ Metric.ball r₀ ε).Nonempty :=
      ⟨v (δ / 2), ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩,
        by simpa [Metric.mem_ball, Real.dist_eq] using hr₀_ball⟩
    have hnot_right : ¬ (v '' Set.Ioo 0 δ ∩ ⋃ r ∈ R.erase r₀, Metric.ball r ε).Nonempty :=
      fun hright ↦ by
        obtain ⟨y, hy, hy1, hy2⟩ := hvconn (Metric.ball r₀ ε)
          (⋃ r ∈ R.erase r₀, Metric.ball r ε) Metric.isOpen_ball
          (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) hsub_v hleft hright
        exact hdisj_v ⟨y, hy, hy1, hy2⟩
    intro l hl
    rcases hsub hl with h1 | h2
    · simpa [Metric.mem_ball, Real.dist_eq] using h1
    · exact absurd ⟨v l, ⟨l, hl, rfl⟩, h2⟩ hnot_right
  obtain ⟨rStar, hrStar, δStar, hδStar, _, hpinStar⟩ := hpin ε₀ hε₀_pos le_rfl
  refine ⟨rStar, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, δ, hδ, _, hpin_r⟩ := hpin (min ε ε₀) (lt_min hε hε₀_pos) (min_le_right _ _)
  have hreq : r = rStar := by
    by_contra hne
    set l₀ := min δ δStar / 2
    have hl₀_pos : 0 < l₀ := by positivity
    have h1 := hpin_r l₀ ⟨hl₀_pos, by dsimp [l₀]; linarith [min_le_left δ δStar]⟩
    have h2 := hpinStar l₀ ⟨hl₀_pos, by dsimp [l₀]; linarith [min_le_right δ δStar]⟩
    have hgap := hε₀_sep r hr rStar hrStar hne
    have htri : |r - rStar| ≤ |r - v l₀| + |v l₀ - rStar| := by
      simpa [sub_add_sub_cancel] using abs_add_le (r - v l₀) (v l₀ - rStar)
    rw [abs_sub_comm r (v l₀)] at htri
    linarith [min_le_right ε ε₀]
  subst hreq
  refine ⟨δ, hδ, fun l hl hdist ↦ ?_⟩
  have hl_pos : 0 < l := hl
  have hl_lt : l < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl_pos] at hdist; exact hdist
  rw [Real.dist_eq]
  exact (hpin_r l ⟨hl_pos, hl_lt⟩).trans_le (min_le_left _ _)

/-- Helper: any nonzero polynomial `p : ℝ[X]` is nonzero on some `(0, δ)` (`δ > 0`). -/
theorem exists_pos_forall_Ioo_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Ioo 0 δ, p.eval l ≠ 0 := by
  classical
  let R := p.roots.toFinset.filter (fun r ↦ 0 < r)
  by_cases hR : R.Nonempty
  · obtain ⟨r₀, hr₀, hmin⟩ := R.exists_min_image id hR
    have hr₀_pos : 0 < r₀ := (mem_filter.mp hr₀).2
    refine ⟨r₀, hr₀_pos, fun l hl h0 ↦ ?_⟩
    have hm : l ∈ R := mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h0), hl.1⟩
    have hle : r₀ ≤ l := hmin l hm
    linarith [hl.2]
  · refine ⟨1, zero_lt_one, fun l hl h0 ↦ ?_⟩
    exact hR ⟨l, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h0), hl.1⟩⟩

/-- Clear denominators of a polynomial over `RatFunc ℝ` to get a polynomial in `ℝ[X][X]`
with the exact same `natDegree`. -/
theorem ratFunc_poly_clear_denom (p : (RatFunc ℝ)[X]) :
    ∃ (d : ℝ[X]) (P : ℝ[X][X]), d ≠ 0 ∧
      P.map (algebraMap ℝ[X] (RatFunc ℝ)) = Polynomial.C (algebraMap ℝ[X] (RatFunc ℝ) d) * p := by
  classical
  have hterm : ∀ i : ℕ, ∃ (d : ℝ[X]) (a : ℝ[X]), d ≠ 0 ∧
      algebraMap ℝ[X] (RatFunc ℝ) a = algebraMap ℝ[X] (RatFunc ℝ) d * p.coeff i := fun i ↦ by
    obtain ⟨a, d, hd, h⟩ := IsFractionRing.div_surjective (A := ℝ[X]) (p.coeff i)
    refine ⟨d, a, nonZeroDivisors.ne_zero hd, ?_⟩
    have hd_ne : algebraMap ℝ[X] (RatFunc ℝ) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr
        (nonZeroDivisors.ne_zero hd)
    rw [← h, mul_div_cancel₀ _ hd_ne]
  choose di ai hdi hai using hterm
  let D : ℝ[X] := ∏ i ∈ p.support, di i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdi i
  let P : ℝ[X][X] := ∑ i ∈ p.support, monomial i ((∏ j ∈ p.support.erase i, di j) * ai i)
  refine ⟨D, P, hD_ne, ?_⟩
  ext i
  rw [coeff_map, coeff_C_mul]
  by_cases hi : i ∈ p.support
  · rw [show P.coeff i = (∏ j ∈ p.support.erase i, di j) * ai i by
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [coeff_monomial, hji]
      · intro h; exact absurd hi h]
    have hD_split : D = (∏ j ∈ p.support.erase i, di j) * di i :=
      (Finset.mul_prod_erase p.support di hi).symm.trans (mul_comm _ _)
    rw [map_mul, hai i, hD_split, map_mul, mul_assoc]
  · have hpi : p.coeff i = 0 := notMem_support_iff.mp hi
    rw [hpi, mul_zero]
    have hPi : P.coeff i = 0 := by
      rw [finsetSum_coeff, Finset.sum_eq_zero]
      intro j hj
      simp [coeff_monomial, show j ≠ i from fun h ↦ hi (h ▸ hj)]
    rw [hPi, map_zero]

/-- **Unconditional `1/K`-Puiseux Hölder & bounded-variation theorem for every bounded continuous
real-algebraic branch** (core engine of Bewley–Kohlberg 1976!):
if `v` is continuous and bounded on `(0, δ₀)` and satisfies `bivEval P l (v l) = 0` for any nonzero
`P : ℝ[X][X]`, then:
1. `∃ vStar : ℝ, Tendsto v (𝓝[>] 0) (𝓝 vStar)`,
2. `∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧`
   `∀ l ∈ (0, δ), ∀ μ ∈ (0, δ), |v l - v μ| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|`,
3. for every increasing finite grid `0 < t_0 ≤ ... ≤ t_n < δ`,
   `∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / K)`.
Adapted from [bewleykohlberg1976]; differs from the cited statement in formalization scope. -/
@[main_result, cite bewleykohlberg1976
  "Theorem 1 (Puiseux Holder modulus)" (relation := adapted)]
theorem real_algebraic_puiseux_holder {P : ℝ[X][X]} {v : ℝ → ℝ} {δ₀ M : ℝ}
    (hP : P ≠ 0) (hδ₀ : 0 < δ₀) (hcont : ContinuousOn v (Set.Ioo 0 δ₀))
    (hbd : ∀ l ∈ Set.Ioo 0 δ₀, |v l| ≤ M)
    (heq : ∀ l ∈ Set.Ioo 0 δ₀, bivEval P l (v l) = 0) :
    ∃ (vStar : ℝ) (K : ℕ) (C δ : ℝ),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      Tendsto v (𝓝[>] 0) (𝓝 vStar) ∧
      (∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
        |v l - v μ| ≤ C * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))|) ∧
      (∀ (n : ℕ) (t : ℕ → ℝ), (∀ k ≤ n, t k ∈ Set.Ioo 0 δ) →
        (∀ k < n, t k ≤ t (k + 1)) →
        ∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / (K : ℝ))) := by
  classical
  have hinj : Function.Injective (algebraMap ℝ[X] (RatFunc ℝ)) :=
    IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  let PK : (RatFunc ℝ)[X] := P.map (algebraMap ℝ[X] (RatFunc ℝ))
  have hPK_ne : PK ≠ 0 := by
    intro h; apply hP
    exact Polynomial.map_injective _ hinj (by simpa [PK] using h)
  -- Step 1: Factor `PK` into distinct normalized irreducible factors over `RatFunc ℝ`.
  let F : Finset (RatFunc ℝ)[X] := (UniqueFactorizationMonoid.normalizedFactors PK).toFinset
  have hF_irred : ∀ f ∈ F, Irreducible f := fun f hf ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor f (Multiset.mem_toFinset.mp hf)
  have hF_norm : ∀ f ∈ F, normalize f = f := fun f hf ↦
    UniqueFactorizationMonoid.normalize_normalized_factor f (Multiset.mem_toFinset.mp hf)
  have hF_coprime : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → IsCoprime f g := fun f hf g hg hfg ↦ by
    refine (dvd_or_isCoprime f g (hF_irred f hf)).resolve_left fun hdvd ↦ hfg ?_
    have hassoc : Associated f g := (hF_irred f hf).associated_of_dvd (hF_irred g hg) hdvd
    rw [← hF_norm f hf, ← hF_norm g hg]
    exact normalize_eq_normalize_iff_associated.mpr hassoc
  set m_pow : ℕ := (UniqueFactorizationMonoid.normalizedFactors PK).card
  have hPK_dvd_prod : PK ∣ (∏ f ∈ F, f) ^ m_pow := by
    have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors PK).prod PK :=
      UniqueFactorizationMonoid.prod_normalizedFactors hPK_ne
    refine dvd_trans hassoc.symm.dvd ?_
    have haux : ∀ (ms : Multiset (RatFunc ℝ)[X]), (∀ f ∈ ms, f ∈ F) →
        ms.prod ∣ (∏ f ∈ F, f) ^ ms.card := fun ms ↦ by
      induction ms using Multiset.induction with
      | empty => intro _; simp
      | cons a s ih =>
        intro hm
        simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul
          (Finset.dvd_prod_of_mem (fun x ↦ x) (hm a (Multiset.mem_cons_self a s)))
          (ih (fun f hf ↦ hm f (Multiset.mem_cons_of_mem hf)))
    exact haux _ (fun f hf ↦ Multiset.mem_toFinset.mpr hf)
  -- Clear denominators on each irreducible factor `f ∈ F`.
  choose dF PF hdF_ne hPF_eq using fun f : (RatFunc ℝ)[X] ↦ ratFunc_poly_clear_denom f
  -- Also clear denominator of the cofactor `PK * Q_cof = (∏ f ∈ F, f) ^ m_pow`.
  obtain ⟨Q_cof, hQ_cof⟩ := hPK_dvd_prod
  obtain ⟨dcof, Pcof, hdcof_ne, hPcof_eq⟩ := ratFunc_poly_clear_denom Q_cof
  -- Check that `∏ f ∈ F, PF f` vanishes whenever `PK` vanishes (away from denominators).
  have hprod_vanish : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, (dF f).eval l ≠ 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, dcof.eval l ≠ 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∃ f ∈ F, bivEval (PF f) l (v l) = 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        (Polynomial.resultant (PF f) (PF g)).eval l ≠ 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F,
        (Polynomial.resultant (PF f) (PF f).derivative).eval l ≠ 0) := by
    have hres_fg_ne : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        Polynomial.resultant (PF f) (PF g) ≠ 0 := fun f hf g hg hfg h0 ↦ by
      have hmap : Polynomial.resultant
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ)))
          ((PF g).map (algebraMap ℝ[X] (RatFunc ℝ))) = 0 := by
        have h1 := Polynomial.resultant_map_map
          (PF f) (PF g) (PF f).natDegree (PF g).natDegree (algebraMap ℝ[X] (RatFunc ℝ))
        rw [h0, map_zero] at h1
        change Polynomial.resultant _ _
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree
          ((PF g).map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree = 0
        rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
        exact h1
      rw [hPF_eq f, hPF_eq g] at hmap
      have hdf_ne : algebraMap ℝ[X] (RatFunc ℝ) (dF f) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (hdF_ne f)
      have hdg_ne : algebraMap ℝ[X] (RatFunc ℝ) (dF g) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (hdF_ne g)
      rw [natDegree_C_mul hdf_ne, natDegree_C_mul hdg_ne,
        resultant_C_mul_left, resultant_C_mul_right] at hmap
      have hres0 : Polynomial.resultant f g = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmap).resolve_left (pow_ne_zero _ hdf_ne))).resolve_left
          (pow_ne_zero _ hdg_ne)
      exact (resultant_eq_zero_iff.mp hres0).2 (hF_coprime f hf g hg hfg)
    have hres_deriv_ne : ∀ f ∈ F,
        Polynomial.resultant (PF f) (PF f).derivative ≠ 0 := fun f hf h0 ↦ by
      have hf_irr := hF_irred f hf
      have hf_deg_pos : 0 < f.natDegree := by
        by_contra h
        push Not at h
        have h0d : f.natDegree = 0 := by omega
        obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h0d
        have hc_ne : c ≠ 0 := fun hcz ↦ hf_irr.ne_zero (by rw [← hc, hcz, map_zero])
        exact hf_irr.not_isUnit (by rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit)
      have hderiv_ne : f.derivative ≠ 0 := by
        intro hd
        have hlead : f.derivative.coeff (f.natDegree - 1) =
            (f.natDegree : RatFunc ℝ) * f.leadingCoeff := by
          rw [coeff_derivative, Nat.sub_add_cancel hf_deg_pos, coeff_natDegree,
            Nat.cast_sub hf_deg_pos, Nat.cast_one, sub_add_cancel]
          ring
        rw [hd, coeff_zero] at hlead
        have hn_ne : (f.natDegree : RatFunc ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf_deg_pos.ne'
        exact hf_irr.ne_zero
          (leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hlead.symm).resolve_left hn_ne))
      have hcop : IsCoprime f f.derivative := by
        refine (dvd_or_isCoprime f f.derivative hf_irr).resolve_left fun hdvd ↦ ?_
        have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
        have hlt := Polynomial.natDegree_derivative_lt hf_deg_pos.ne'
        omega
      have hmap : Polynomial.resultant
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ)))
          ((PF f).derivative.map (algebraMap ℝ[X] (RatFunc ℝ))) = 0 := by
        have h1 := Polynomial.resultant_map_map
          (PF f) (PF f).derivative (PF f).natDegree (PF f).derivative.natDegree
          (algebraMap ℝ[X] (RatFunc ℝ))
        rw [h0, map_zero] at h1
        change Polynomial.resultant _ _
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree
          ((PF f).derivative.map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree = 0
        rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
        exact h1
      rw [← derivative_map, hPF_eq f, derivative_C_mul] at hmap
      have hdf_ne : algebraMap ℝ[X] (RatFunc ℝ) (dF f) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (hdF_ne f)
      rw [natDegree_C_mul hdf_ne, natDegree_C_mul hdf_ne,
        resultant_C_mul_left, resultant_C_mul_right] at hmap
      have hres0 : Polynomial.resultant f f.derivative = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmap).resolve_left (pow_ne_zero _ hdf_ne))).resolve_left
          (pow_ne_zero _ hdf_ne)
      exact (resultant_eq_zero_iff.mp hres0).2 hcop
    -- Multiply all finitely many nonzero `ℝ[X]` polynomials into a single nonzero `Gpoly`.
    let G1 : ℝ[X] := dcof * ∏ f ∈ F, (dF f * Polynomial.resultant (PF f) (PF f).derivative)
    let G2 : ℝ[X] := ∏ f ∈ F, ∏ g ∈ F.erase f, Polynomial.resultant (PF f) (PF g)
    have hG1_ne : G1 ≠ 0 := mul_ne_zero hdcof_ne
      (Finset.prod_ne_zero_iff.mpr fun f hf ↦ mul_ne_zero (hdF_ne f) (hres_deriv_ne f hf))
    have hG2_ne : G2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f hf ↦
      Finset.prod_ne_zero_iff.mpr fun g hg ↦
        hres_fg_ne f hf g (mem_erase.mp hg).2 (mem_erase.mp hg).1.symm
    obtain ⟨δG, hδG_pos, hδG⟩ := exists_pos_forall_Ioo_eval_ne_zero (mul_ne_zero hG1_ne hG2_ne)
    set δ₁ := min δ₀ δG
    have hnot : ∀ l ∈ Set.Ioo 0 δ₁, (G1 * G2).eval l ≠ 0 := fun l hl ↦
      hδG l ⟨hl.1, hl.2.trans_le (min_le_right _ _)⟩
    have hne_dF : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, (dF f).eval l ≠ 0 := fun l hl f hf h0 ↦ by
      apply hnot l hl
      rw [eval_mul, eval_mul, eval_prod,
        Finset.prod_eq_zero hf (by simp [h0]), mul_zero, zero_mul]
    have hne_dcof : ∀ l ∈ Set.Ioo 0 δ₁, dcof.eval l ≠ 0 := fun l hl h0 ↦ by
      apply hnot l hl; simp [G1, h0]
    have hne_deriv : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F,
        (Polynomial.resultant (PF f) (PF f).derivative).eval l ≠ 0 := fun l hl f hf h0 ↦ by
      apply hnot l hl
      rw [eval_mul, eval_mul, eval_prod,
        Finset.prod_eq_zero hf (by
          rw [eval_mul, h0, mul_zero]), mul_zero, zero_mul]
    have hne_fg : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        (Polynomial.resultant (PF f) (PF g)).eval l ≠ 0 := fun l hl f hf g hg hfg h0 ↦ by
      apply hnot l hl
      rw [eval_mul]
      have hG2z : G2.eval l = 0 := by
        dsimp [G2]; rw [eval_prod]
        refine Finset.prod_eq_zero hf ?_
        rw [eval_prod]
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨hfg.symm, hg⟩) h0
      rw [hG2z, mul_zero]
    -- Show `∏ f ∈ F, PF f` divides `C dcof * P` up to the power `m_pow`.
    have hpoly_rel :
        C dcof * (∏ f ∈ F, PF f) ^ m_pow =
          C ((∏ f ∈ F, dF f) ^ m_pow) * Pcof * P := by
      apply Polynomial.map_injective (algebraMap ℝ[X] (RatFunc ℝ)) hinj
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_prod,
        hPF_eq, hPcof_eq]
      change _ = _ * _ * PK
      have hprod_split :
          ∏ f ∈ F, (C (algebraMap ℝ[X] (RatFunc ℝ) (dF f)) * f) =
            C (algebraMap ℝ[X] (RatFunc ℝ) (∏ f ∈ F, dF f)) * ∏ f ∈ F, f := by
        rw [Finset.prod_mul_distrib, map_prod, ← map_prod]
      rw [hprod_split, mul_pow, ← map_pow, ← map_pow, hQ_cof]
      ring
    refine ⟨δ₁, lt_min hδ₀ hδG_pos, min_le_left _ _, hne_dF, hne_dcof, ?_, hne_fg, hne_deriv⟩
    intro l hl
    have h := congrArg (fun R : ℝ[X][X] ↦ bivEval R l (v l)) hpoly_rel
    simp only [bivEval_mul, bivEval_pow, bivEval_C] at h
    have hevP : bivEval P l (v l) = 0 := heq l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
    rw [hevP, mul_zero] at h
    have hlead_ne : dcof.eval l ≠ 0 := hne_dcof l hl
    have hprod_z : (bivEval (∏ f ∈ F, PF f) l (v l)) ^ m_pow = 0 :=
      (mul_eq_zero.mp h).resolve_left hlead_ne
    have hprod_z' : bivEval (∏ f ∈ F, PF f) l (v l) = 0 := eq_zero_of_pow_eq_zero hprod_z
    rw [show bivEval (∏ f ∈ F, PF f) l (v l) = ∏ f ∈ F, bivEval (PF f) l (v l) by
      unfold bivEval; rw [Polynomial.map_prod, eval_prod]] at hprod_z'
    exact Finset.prod_eq_zero_iff.mp hprod_z'
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, _, _, hvan, hne_fg, hne_deriv⟩ := hprod_vanish
  -- Step 2: By connectedness of `(0, δ₁)`, `v` vanishes on a single irreducible factor `f₀ ∈ F`!
  have hsingle : ∃ f₀ ∈ F, ∀ l ∈ Set.Ioo 0 δ₁, bivEval (PF f₀) l (v l) = 0 := by
    have hres_ne_zero_pt : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        ¬ (bivEval (PF f) l (v l) = 0 ∧ bivEval (PF g) l (v l) = 0) := by
      intro l hl f hf g hg hfg ⟨h1, h2⟩
      have hne := hne_fg l hl f hf g hg hfg
      have hdeg_pos : (PF f).natDegree ≠ 0 ∨ (PF g).natDegree ≠ 0 := by
        left; intro hz
        have h := congrArg (fun p : (RatFunc ℝ)[X] ↦ p.natDegree) (hPF_eq f)
        have hf_irr := hF_irred f hf
        rw [natDegree_map_eq_of_injective hinj, hz,
          natDegree_C_mul ((map_ne_zero_iff _ hinj).mpr (hdF_ne f))] at h
        obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h.symm
        have hc_ne : c ≠ 0 := fun hcz ↦ hf_irr.ne_zero (by rw [← hc, hcz, map_zero])
        exact hf_irr.not_isUnit (by rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit)
      obtain ⟨A, B, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
        (PF f) (PF g) le_rfl le_rfl hdeg_pos
      have hev := congrArg (fun R : ℝ[X][X] ↦ bivEval R l (v l)) hbez
      simp only [bivEval_add, bivEval_mul, bivEval_C, h1, h2, zero_mul, add_zero] at hev
      exact hne hev.symm
    obtain ⟨f₀, hf₀, hf₀_mid⟩ := hvan (δ₁ / 2) ⟨by linarith, by linarith⟩
    refine ⟨f₀, hf₀, ?_⟩
    have hcv := hcont.mono (Set.Ioo_subset_Ioo_right hδ₁_le)
    have hopen_comp1 : IsOpen (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0}) :=
      (bivEval_continuous (PF f₀)).comp_continuousOn (continuousOn_id.prodMk hcv)
        |>.isOpen_inter_preimage isOpen_Ioo isOpen_ne
    have hopen_comp2 :
        IsOpen (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0}) := by
      by_cases hne : (F.erase f₀).Nonempty
      · have heq' : Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0} =
            ⋂ g ∈ F.erase f₀, (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF g) l (v l) ≠ 0}) := by
          ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun ⟨hl, hg⟩ g hgm ↦ ⟨hl, hg g hgm⟩,
            fun h ↦ let ⟨g0, hg0⟩ := hne; ⟨(h g0 hg0).1, fun g hgm ↦ (h g hgm).2⟩⟩
        rw [heq']
        exact isOpen_biInter_finset fun g _ ↦
          (bivEval_continuous (PF g)).comp_continuousOn (continuousOn_id.prodMk hcv)
            |>.isOpen_inter_preimage isOpen_Ioo isOpen_ne
      · rw [show {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0} = Set.univ by
          ext l; simp [Finset.not_nonempty_iff_eq_empty.mp hne], Set.inter_univ]
        exact isOpen_Ioo
    have hsub : Set.Ioo 0 δ₁ ⊆
        (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0}) ∪
        (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0}) := fun l hl ↦ by
      by_cases h0 : bivEval (PF f₀) l (v l) = 0
      · right; refine ⟨hl, fun g hg hg0 ↦ ?_⟩
        exact hres_ne_zero_pt l hl f₀ hf₀ g (mem_erase.mp hg).2 (mem_erase.mp hg).1.symm ⟨h0, hg0⟩
      · left; exact ⟨hl, h0⟩
    have hdisj : Set.Ioo 0 δ₁ ∩
        ((Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0}) ∩
         (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0})) = ∅ := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hl, ⟨_, h1⟩, ⟨_, h2⟩⟩
      obtain ⟨g, hg, hg0⟩ := hvan l hl
      by_cases hgf : g = f₀
      · subst hgf; exact h1 hg0
      · exact h2 g (mem_erase.mpr ⟨hgf, hg⟩) hg0
    have hright : (Set.Ioo 0 δ₁ ∩
        (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0})).Nonempty := by
      refine ⟨δ₁ / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun g hg hg0 ↦ ?_⟩
      exact hres_ne_zero_pt (δ₁ / 2) ⟨by linarith, by linarith⟩
        f₀ hf₀ g (mem_erase.mp hg).2 (mem_erase.mp hg).1.symm ⟨hf₀_mid, hg0⟩
    have hnot_left : ¬ (Set.Ioo 0 δ₁ ∩
        (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0})).Nonempty := fun hleft ↦ by
      obtain ⟨l, hl, h1, h2⟩ := (isConnected_Ioo hδ₁_pos).isPreconnected
        _ _ hopen_comp1 hopen_comp2 hsub hleft hright
      have : l ∈ (∅ : Set ℝ) := hdisj ▸ ⟨hl, h1, h2⟩
      exact this
    intro l hl
    by_contra hne0
    exact hnot_left ⟨l, hl, hl, hne0⟩
  obtain ⟨f₀, hf₀, hf₀_van⟩ := hsingle
  set Q := PF f₀
  have hQ_irr : Irreducible (Q.map (algebraMap ℝ[X] (RatFunc ℝ))) := by
    rw [hPF_eq f₀]
    have hd_unit : IsUnit (C (algebraMap ℝ[X] (RatFunc ℝ) (dF f₀)) : (RatFunc ℝ)[X]) :=
      isUnit_C.mpr ((map_ne_zero_iff _ hinj).mpr (hdF_ne f₀)).isUnit
    exact (associated_unit_mul_left f₀ _ hd_unit).symm.irreducible (hF_irred f₀ hf₀)
  have hQ_deg_pos : 0 < Q.natDegree := by
    have h1 := congrArg (fun p : (RatFunc ℝ)[X] ↦ p.natDegree) (hPF_eq f₀)
    have hf_deg : 0 < f₀.natDegree := by
      by_contra h; push Not at h
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by omega : f₀.natDegree = 0)
      have hc_ne : c ≠ 0 := fun hcz ↦ (hF_irred f₀ hf₀).ne_zero (by rw [← hc, hcz, map_zero])
      exact (hF_irred f₀ hf₀).not_isUnit (by rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit)
    rw [natDegree_map_eq_of_injective hinj,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).mpr (hdF_ne f₀))] at h1
    change Q.natDegree = f₀.natDegree at h1
    omega
  -- Step 3: `bivEval (bivDy Q) l (v l) ≠ 0` and `v` is differentiable on `(0, δ₁)`.
  have hdy_ne : ∀ l ∈ Set.Ioo 0 δ₁, bivEval (bivDy Q) l (v l) ≠ 0 := fun l hl h0 ↦ by
    obtain ⟨A, B, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      Q Q.derivative le_rfl le_rfl (Or.inl hQ_deg_pos.ne')
    have hev := congrArg (fun R : ℝ[X][X] ↦ bivEval R l (v l)) hbez
    simp only [bivEval_add, bivEval_mul, bivEval_C, hf₀_van l hl,
      show bivEval Q.derivative l (v l) = 0 from h0, zero_mul, add_zero] at hev
    exact hne_deriv l hl f₀ hf₀ hev.symm
  have hderiv_v : ∀ l ∈ Set.Ioo 0 δ₁,
      HasDerivAt v (-bivEval (bivDx Q) l (v l) / bivEval (bivDy Q) l (v l)) l := fun l hl ↦
    hasDerivAt_of_bivEval_eq_zero Q
      ((hcont.mono (Set.Ioo_subset_Ioo_right hδ₁_le)).continuousAt (isOpen_Ioo.mem_nhds hl))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hl) fun t ht ↦ hf₀_van t ht)
      (hdy_ne l hl)
  let v' : ℝ → ℝ := fun l ↦ -bivEval (bivDx Q) l (v l) / bivEval (bivDy Q) l (v l)
  let u : ℝ → ℝ := fun l ↦ l * v' l
  have hu_cont : ContinuousOn u (Set.Ioo 0 δ₁) := by
    have hcv := hcont.mono (Set.Ioo_subset_Ioo_right hδ₁_le)
    have hnum :=
      ((bivEval_continuous (bivDx Q)).comp_continuousOn (continuousOn_id.prodMk hcv)).neg
    have hden := (bivEval_continuous (bivDy Q)).comp_continuousOn (continuousOn_id.prodMk hcv)
    exact continuousOn_id.mul (hnum.div hden hdy_ne)
  -- Step 4: Eliminate `y` via Sylvester resultant to get nonzero `S` with `S(l, u l) = 0`.
  let Qu : ℝ[X][X][X] := Q.map (Polynomial.C : ℝ[X] →+* ℝ[X][X])
  let Lu : ℝ[X][X][X] :=
    C Polynomial.X * (bivDy Q).map (Polynomial.C : ℝ[X] →+* ℝ[X][X]) +
    C (C Polynomial.X) * (bivDx Q).map (Polynomial.C : ℝ[X] →+* ℝ[X][X])
  let S : ℝ[X][X] := Polynomial.resultant Qu Lu Q.natDegree Q.natDegree
  have hQu_deg : Qu.natDegree ≤ Q.natDegree := natDegree_map_le
  have hLu_deg : Lu.natDegree ≤ Q.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ?_
      exact natDegree_map_le.trans
        ((Polynomial.natDegree_derivative_le Q).trans (Nat.sub_le _ _))
    · refine (natDegree_C_mul_le _ _).trans ?_
      exact natDegree_map_le.trans (natDegree_bivDx_le Q)
  have hS_ne : S ≠ 0 := by
    intro hS0
    -- Specialize `U ↦ c` for `c = 0` and `c = 1`, obtaining `Q_K ∣ Q_K.derivative`!
    have hdvd_c : ∀ c : ℝ,
        Q.map (algebraMap ℝ[X] (RatFunc ℝ)) ∣
          C (algebraMap ℝ[X] (RatFunc ℝ) (C c)) *
            (Q.map (algebraMap ℝ[X] (RatFunc ℝ))).derivative +
          C (algebraMap ℝ[X] (RatFunc ℝ) X) *
            (bivDx Q).map (algebraMap ℝ[X] (RatFunc ℝ)) := fun c ↦ by
      let evc : ℝ[X][X] →+* RatFunc ℝ :=
        (algebraMap ℝ[X] (RatFunc ℝ)).comp (Polynomial.evalRingHom (C c))
      have hres_ev := Polynomial.resultant_map_map Qu Lu Q.natDegree Q.natDegree evc
      have hmap_zero : evc S = 0 := by rw [hS0, map_zero]
      have hQ_map : Qu.map evc = Q.map (algebraMap ℝ[X] (RatFunc ℝ)) := by
        ext i; simp [Qu, evc]
      have hL_map : Lu.map evc =
          C (algebraMap ℝ[X] (RatFunc ℝ) (C c)) *
            (Q.map (algebraMap ℝ[X] (RatFunc ℝ))).derivative +
          C (algebraMap ℝ[X] (RatFunc ℝ) X) *
            (bivDx Q).map (algebraMap ℝ[X] (RatFunc ℝ)) := by
        simp only [Lu, bivDy, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_map, derivative_map]
        have hcomp : evc.comp (Polynomial.C : ℝ[X] →+* ℝ[X][X]) = algebraMap ℝ[X] (RatFunc ℝ) :=
          RingHom.ext fun p ↦ by simp [evc]
        rw [hcomp]
        congr 1
        · simp [evc]
        · simp [evc]
      rw [hQ_map, hL_map] at hres_ev
      change Polynomial.resultant _ _ Q.natDegree Q.natDegree = evc S at hres_ev
      rw [hmap_zero] at hres_ev
      set QK := Q.map (algebraMap ℝ[X] (RatFunc ℝ))
      set LK := C (algebraMap ℝ[X] (RatFunc ℝ) (C c)) * QK.derivative +
        C (algebraMap ℝ[X] (RatFunc ℝ) X) * (bivDx Q).map (algebraMap ℝ[X] (RatFunc ℝ))
      have hQK_deg : QK.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj Q
      have hLK_deg : LK.natDegree ≤ Q.natDegree := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_derivative_le QK).trans
              ((Nat.sub_le _ _).trans hQK_deg.le))
        · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (natDegree_bivDx_le Q))
      have hpad := Polynomial.resultant_add_right_deg QK LK Q.natDegree LK.natDegree
        (Q.natDegree - LK.natDegree) le_rfl
      rw [Nat.add_sub_cancel' hLK_deg] at hpad
      rw [hres_ev] at hpad
      have hQK_ne : QK ≠ 0 := hQ_irr.ne_zero
      have hres_nat : Polynomial.resultant QK LK = 0 := by
        rw [show Polynomial.resultant QK LK = Polynomial.resultant QK LK Q.natDegree LK.natDegree by
          rw [← hQK_deg]]
        exact (mul_eq_zero.mp hpad.symm).resolve_left
          (pow_ne_zero _ (by
            rw [← hQK_deg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hQK_ne))
      exact (dvd_or_isCoprime QK LK hQ_irr).resolve_right
        (resultant_eq_zero_iff.mp hres_nat).2
    have h0 := hdvd_c 0
    have h1 := hdvd_c 1
    have hsub := dvd_sub h1 h0
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_sub_cancel_right] at hsub
    set QK := Q.map (algebraMap ℝ[X] (RatFunc ℝ))
    have hQK_deg_pos : 0 < QK.natDegree := by
      rwa [natDegree_map_eq_of_injective hinj]
    have hder_ne : QK.derivative ≠ 0 := by
      intro hd
      have hlead : QK.derivative.coeff (QK.natDegree - 1) =
          (QK.natDegree : RatFunc ℝ) * QK.leadingCoeff := by
        rw [coeff_derivative, Nat.sub_add_cancel hQK_deg_pos, coeff_natDegree,
          Nat.cast_sub hQK_deg_pos, Nat.cast_one, sub_add_cancel]
        ring
      rw [hd, coeff_zero] at hlead
      exact hQ_irr.ne_zero (leadingCoeff_eq_zero.mp
        ((mul_eq_zero.mp hlead.symm).resolve_left (Nat.cast_ne_zero.mpr hQK_deg_pos.ne')))
    have hle := Polynomial.natDegree_le_of_dvd hsub hder_ne
    have hlt := Polynomial.natDegree_derivative_lt hQK_deg_pos.ne'
    omega
  have hS_van : ∀ l ∈ Set.Ioo 0 δ₁, bivEval S l (u l) = 0 := fun l hl ↦ by
    obtain ⟨A, B, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      Qu Lu hQu_deg hLu_deg (Or.inl hQ_deg_pos.ne')
    let evlu : ℝ[X][X] →+* ℝ :=
      (Polynomial.evalRingHom (u l)).comp (Polynomial.mapRingHom (Polynomial.evalRingHom l))
    have hmap_evlu : ∀ R : ℝ[X][X],
        ((R.map (Polynomial.C : ℝ[X] →+* ℝ[X][X])).map evlu).eval (v l) = bivEval R l (v l) :=
      fun R ↦ by
        unfold bivEval; congr 1
        rw [Polynomial.map_map]
        have hcomp : evlu.comp (Polynomial.C : ℝ[X] →+* ℝ[X][X]) = Polynomial.evalRingHom l :=
          RingHom.ext fun p ↦ by simp [evlu]
        rw [hcomp]
    have hev_Q : (Qu.map evlu).eval (v l) = 0 := by
      rw [hmap_evlu Q]; exact hf₀_van l hl
    have hev_L : (Lu.map evlu).eval (v l) = 0 := by
      have : (Lu.map evlu).eval (v l) =
          u l * bivEval (bivDy Q) l (v l) + l * bivEval (bivDx Q) l (v l) := by
        simp only [Lu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          eval_add, eval_mul, eval_C, hmap_evlu]
        simp [evlu]
      rw [this]
      dsimp [u, v']
      have hd := hdy_ne l hl
      field_simp [hd]; ring
    have hres_ev := congrArg (fun R : ℝ[X][X][X] ↦ (R.map evlu).eval (v l)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      eval_add, eval_mul, eval_C, hev_Q, hev_L, zero_mul, add_zero] at hres_ev
    exact hres_ev.symm
  -- Step 5: Strip powers of `X` from `S`, prove `u l → 0`, then extract `1/j` rate!
  obtain ⟨mS, S₁, hS₁_ne, hS₁0_ne, hSS₁⟩ := biv_strip_X S hS_ne
  have hS₁_van : ∀ l ∈ Set.Ioo 0 δ₁, bivEval S₁ l (u l) = 0 := fun l hl ↦ by
    have h := hS_van l hl
    rw [hSS₁, bivEval_mul, bivEval_C, eval_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero mS hl.1.ne')
  set S₀ : ℝ[X] := S₁.map (Polynomial.evalRingHom 0)
  -- `u l → 0` as `l → 0⁺` (otherwise `|u| ≥ r` gives logarithmic blowup contradicting `|v| ≤ M`).
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    -- Pick `r ∈ (0, ε)` that is not a root of `S₀(Y)` or `S₀(-Y)`.
    let bad := (S₀.roots.toFinset ∪ (S₀.comp (-X)).roots.toFinset)
    have hpick : ∃ r : ℝ, 0 < r ∧ r < ε ∧ S₀.eval r ≠ 0 ∧ S₀.eval (-r) ≠ 0 := by
      let inf_set : Set ℝ := Set.Ioo 0 ε \ (bad : Set ℝ)
      have hne : inf_set.Nonempty := by
        have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
        exact (hinf.sdiff bad.finite_toSet).nonempty
      obtain ⟨r, ⟨hr0, hrε⟩, hnb⟩ := hne
      have hr1 : S₀.eval r ≠ 0 := fun h0 ↦ hnb (by
        simp [bad, hS₁0_ne, h0])
      have hr2 : S₀.eval (-r) ≠ 0 := fun h0 ↦ hnb (by
        simp only [bad, Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset]
        right
        refine (mem_roots ?_).mpr (by simpa [eval_comp] using h0)
        intro hcomp; apply hS₁0_ne
        have := congrArg (fun p : ℝ[X] ↦ p.comp (-X)) hcomp
        simpa [comp_assoc] using this)
      exact ⟨r, hr0, hrε, hr1, hr2⟩
    obtain ⟨r, hr_pos, hr_lt, hSr_ne, hSnr_ne⟩ := hpick
    have hcr : Tendsto (fun l ↦ bivEval S₁ l r) (𝓝 0) (𝓝 (S₀.eval r)) :=
      ((bivEval_continuous S₁).comp (continuous_id.prodMk continuous_const)).tendsto 0
    have hcnr : Tendsto (fun l ↦ bivEval S₁ l (-r)) (𝓝 0) (𝓝 (S₀.eval (-r))) :=
      ((bivEval_continuous S₁).comp (continuous_id.prodMk continuous_const)).tendsto 0
    have hev_ne : ∀ᶠ l in 𝓝 0, bivEval S₁ l r ≠ 0 ∧ bivEval S₁ l (-r) ≠ 0 :=
      (hcr.eventually (isOpen_ne.mem_nhds hSr_ne)).and
        (hcnr.eventually (isOpen_ne.mem_nhds hSnr_ne))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_ne
    set δr := min δ₁ δ₂
    have hδr_pos : 0 < δr := lt_min hδ₁_pos hδ₂_pos
    have hu_ne : ∀ l ∈ Set.Ioo 0 δr, u l ≠ r ∧ u l ≠ -r := fun l hl ↦ by
      have hd : dist l 0 < δ₂ := by
        simpa [Real.dist_eq, abs_of_pos hl.1] using hl.2.trans_le (min_le_right _ _)
      obtain ⟨h1, h2⟩ := hδ₂ hd
      have hz := hS₁_van l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
      exact ⟨fun h ↦ h1 (by rwa [← h]), fun h ↦ h2 (by rwa [← h])⟩
    -- Logarithmic contradiction rules out `u > r` and `u < -r` on `(0, δr)`.
    have hlog_contra : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        (∀ l ∈ Set.Ioo 0 δr, r < s * u l) → False := fun s hs hgt ↦ by
      set b := δr / 2
      have hb_pos : 0 < b := by positivity
      have hb_lt : b < δr := by dsimp [b]; linarith
      set a := b * Real.exp (-(2 * M + 1) / r)
      have ha_pos : 0 < a := by positivity
      have ha_lt_b : a < b := by
        have hM_nn : 0 ≤ M :=
          (abs_nonneg _).trans (hbd (δ₀ / 2) ⟨by linarith, by linarith⟩)
        have hlt1 : Real.exp (-(2 * M + 1) / r) < 1 := by
          rw [Real.exp_lt_one_iff]
          exact div_neg_of_neg_of_pos (by linarith) hr_pos
        dsimp [a]; nlinarith
      let g : ℝ → ℝ := fun l ↦ s * v l - r * Real.log l
      have hg_d : ∀ l ∈ Set.Icc a b, HasDerivAt g (s * v' l - r / l) l := fun l hl ↦ by
        have hl_ioo : l ∈ Set.Ioo 0 δ₁ :=
          ⟨lt_of_lt_of_le ha_pos hl.1, (hl.2.trans_lt hb_lt).trans_le (min_le_left _ _)⟩
        exact ((hderiv_v l hl_ioo).const_mul s).sub ((Real.hasDerivAt_log hl_ioo.1.ne').const_mul r)
          |>.congr_deriv (by ring)
      have hg_nn : ∀ l ∈ Set.Icc a b, 0 ≤ s * v' l - r / l := fun l hl ↦ by
        have hl_pos : 0 < l := lt_of_lt_of_le ha_pos hl.1
        have h := hgt l ⟨hl_pos, hl.2.trans_lt hb_lt⟩
        have heq_u : s * u l = l * (s * v' l) := by dsimp [u]; ring
        rw [heq_u] at h
        have hlt : r / l < s * v' l := (div_lt_iff₀ hl_pos).mpr (by linarith)
        linarith
      have hmono : g a ≤ g b :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun l hl ↦ (hg_d l hl).continuousAt.continuousWithinAt)
          (fun l hl ↦ (hg_d l (interior_subset hl)).differentiableAt.differentiableWithinAt)
          (fun l hl ↦ by
            rw [(hg_d l (interior_subset hl)).deriv]
            exact hg_nn l (interior_subset hl))
          ⟨le_rfl, ha_lt_b.le⟩ ⟨ha_lt_b.le, le_rfl⟩ ha_lt_b.le
      have hva := abs_le.mp (hbd a ⟨ha_pos, (ha_lt_b.trans hb_lt).trans_le
        ((min_le_left _ _).trans hδ₁_le)⟩)
      have hvb := abs_le.mp (hbd b ⟨hb_pos, hb_lt.trans_le ((min_le_left _ _).trans hδ₁_le)⟩)
      have hsv : s * v b - s * v a ≤ 2 * M := by
        rcases hs with rfl | rfl <;> linarith
      have hlog : r * (Real.log b - Real.log a) = 2 * M + 1 := by
        have : Real.log a = Real.log b + (-(2 * M + 1) / r) := by
          dsimp [a]; rw [Real.log_mul hb_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        rw [this]; field_simp [hr_pos.ne']; ring
      dsimp [g] at hmono; linarith
    have hu_abs_lt : ∀ l ∈ Set.Ioo 0 δr, |u l| < r := fun l hl ↦ by
      have hconn : IsPreconnected (u '' Set.Ioo 0 δr) :=
        (isConnected_Ioo hδr_pos).isPreconnected.image u
          (hu_cont.mono (Set.Ioo_subset_Ioo_right (min_le_left _ _)))
      by_contra hnot
      push Not at hnot
      have hl_gt : r < u l ∨ u l < -r := by
        have hne := hu_ne l hl
        rcases le_or_gt r (u l) with h | h
        · left; exact lt_of_le_of_ne h hne.1.symm
        · right
          have : u l ≤ -r := by
            by_contra hn; push Not at hn; exact absurd (abs_lt.mpr ⟨hn, h⟩) (not_lt.mpr hnot)
          exact lt_of_le_of_ne this hne.2
      rcases hl_gt with hpos | hneg
      · refine hlog_contra 1 (Or.inl rfl) fun x hx ↦ ?_
        have hnot_neg : ¬ (u x < r) := fun hxr ↦ by
          have hr_mem : r ∈ u '' Set.Ioo 0 δr :=
            hconn.Icc_subset ⟨x, hx, rfl⟩ ⟨l, hl, rfl⟩ ⟨hxr.le, hpos.le⟩
          obtain ⟨z, hz, hzr⟩ := hr_mem
          exact (hu_ne z hz).1 hzr
        have hge : r ≤ u x := le_of_not_gt hnot_neg
        simpa using lt_of_le_of_ne hge (hu_ne x hx).1.symm
      · refine hlog_contra (-1) (Or.inr rfl) fun x hx ↦ ?_
        have hnot_pos : ¬ (-r < u x) := fun hxr ↦ by
          have hr_mem : -r ∈ u '' Set.Ioo 0 δr :=
            hconn.Icc_subset ⟨l, hl, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hxr.le⟩
          obtain ⟨z, hz, hzr⟩ := hr_mem
          exact (hu_ne z hz).2 hzr
        have hle : u x ≤ -r := le_of_not_gt hnot_pos
        have hlt := lt_of_le_of_ne hle (hu_ne x hx).2
        linarith
    refine ⟨δr, hδr_pos, fun l hl hdist ↦ ?_⟩
    have hl_pos : 0 < l := hl
    have hl_lt : l < δr := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hl_pos] at hdist; exact hdist
    rw [Real.dist_eq, sub_zero]
    exact (hu_abs_lt l ⟨hl_pos, hl_lt⟩).trans hr_lt
  -- Step 6: Extract smallest `j ≥ 1` with `S₀.coeff j ≠ 0` to get `|u l| ≤ C₁ * l ^ (1 / j)`!
  have hS0_0 : S₀.eval 0 = 0 := by
    have hlim : Tendsto (fun l ↦ bivEval S₁ l (u l)) (𝓝[>] 0) (𝓝 (S₀.eval 0)) := by
      have ht : Tendsto (fun l ↦ (l, u l)) (𝓝[>] 0) (𝓝 (0, 0)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hu_tendsto
      exact ((bivEval_continuous S₁).tendsto (0, 0)).comp ht
    have hzero : Tendsto (fun l ↦ bivEval S₁ l (u l)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₁_pos) fun l hl ↦
        (hS₁_van l hl).symm)
    exact tendsto_nhds_unique hlim hzero
  have hS0_supp : S₀.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Polynomial.support_eq_empty.not.mpr hS₁0_ne)
  let j : ℕ := S₀.support.min' hS0_supp
  have hj_mem : j ∈ S₀.support := Finset.min'_mem _ _
  have hj_ne : S₀.coeff j ≠ 0 := mem_support_iff.mp hj_mem
  have hj_min : ∀ k < j, S₀.coeff k = 0 := fun k hk ↦ by
    by_contra hne
    exact not_lt_of_ge (Finset.min'_le _ _ (mem_support_iff.mpr hne)) hk
  have hj_pos : 1 ≤ j := by
    by_contra h
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_ne
    rw [coeff_zero_eq_eval_zero] at hj_ne
    exact hj_ne hS0_0
  -- Split `S₁(l, u) = ∑_{k < j} s_k(l) u^k + u^j * R(l, u)` where `R(0, 0) = S₀.coeff j ≠ 0`.
  let lowSum : ℝ[X][X] := ∑ k ∈ range j, monomial k (S₁.coeff k)
  let hiPoly : ℝ[X][X] :=
    ∑ k ∈ S₁.support.filter (fun k ↦ j ≤ k), monomial (k - j) (S₁.coeff k)
  have hsplit : S₁ = lowSum + X ^ j * hiPoly := by
    ext k
    rw [coeff_add, finsetSum_coeff, coeff_X_pow_mul']
    by_cases hk : k < j
    · rw [ite_eq_right (by omega), add_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [coeff_monomial, hik]
      · intro h; exact absurd (mem_range.mpr hk) h
    · push Not at hk
      rw [ite_eq_left hk]
      have hlow0 : ∑ i ∈ range j, (monomial i (S₁.coeff i)).coeff k = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [coeff_monomial, show i ≠ k by have := mem_range.mp hi; omega]
      rw [hlow0, zero_add]
      dsimp [hiPoly]; rw [finsetSum_coeff]
      by_cases hks : k ∈ S₁.support
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i hi hik
          have hi_ge : j ≤ i := (mem_filter.mp hi).2
          simp [coeff_monomial, show i - j ≠ k - j by omega]
        · intro h; exact absurd (mem_filter.mpr ⟨hks, hk⟩) h
      · rw [notMem_support_iff.mp hks]
        have hsum0 : ∑ i ∈ S₁.support.filter (fun k ↦ j ≤ k),
            (monomial (i - j) (S₁.coeff i)).coeff (k - j) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hi_ge : j ≤ i := (mem_filter.mp hi).2
            have hik : i ≠ k := fun h ↦ hks (h ▸ (mem_filter.mp hi).1)
            rw [coeff_monomial, ite_eq_right (show i - j ≠ k - j by omega)]
        rw [hsum0]
  have hhi0 : bivEval hiPoly 0 0 = S₀.coeff j := by
    unfold bivEval
    dsimp [hiPoly]
    rw [Polynomial.map_sum, eval_finsetSum]
    have hjm : j ∈ S₁.support.filter (fun k ↦ j ≤ k) := by
      refine mem_filter.mpr ⟨?_, le_rfl⟩
      rw [mem_support_iff]
      intro h; apply hj_ne
      simp [S₀, coeff_map, h]
    rw [Finset.sum_eq_single j]
    · simp [S₀, coeff_map]
    · intro i hi hij
      have hi_ge : j ≤ i := (mem_filter.mp hi).2
      have hpos : i - j ≠ 0 := by omega
      simp [Polynomial.map_monomial, eval_monomial, zero_pow hpos]
    · intro h; exact absurd hjm h
  -- For each `k < j`, `S₁.coeff k` vanishes at `0`, so `S₁.coeff k = X * t_k`.
  have hlow_dvd : ∀ k : ℕ, ∃ t : ℝ[X], k < j → S₁.coeff k = X * t := fun k ↦ by
    by_cases hk : k < j
    · have h0 : (S₁.coeff k).eval 0 = 0 := by
        have := hj_min k hk
        simpa [S₀, coeff_map] using this
      have hd : (X : ℝ[X]) ∣ S₁.coeff k :=
        Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0)
      obtain ⟨t, ht⟩ := hd
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose tk htk using hlow_dvd
  have hlow_bd : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ l ∈ Set.Ioo 0 (min δ₁ 1),
      |u l| ≤ 1 → |bivEval lowSum l (u l)| ≤ L₀ * l := by
    have htk_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ l ∈ Set.Icc (0 : ℝ) 1, |(tk k).eval l| ≤ B :=
      fun k ↦ by
        obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
          ((tk k).continuous_eval₂ (RingHom.id ℝ)).abs.continuousOn
        exact ⟨|(tk k).eval x|, abs_nonneg _, fun l hl ↦ hx hl⟩
    choose Bk hBk_nn hBk using htk_bd
    refine ⟨∑ k ∈ range j, Bk k, sum_nonneg fun k _ ↦ hBk_nn k, fun l hl hu1 ↦ ?_⟩
    unfold bivEval
    dsimp [lowSum]
    rw [Polynomial.map_sum, eval_finsetSum]
    calc |∑ k ∈ range j, ((monomial k (S₁.coeff k)).map (Polynomial.evalRingHom l)).eval (u l)|
        ≤ ∑ k ∈ range j,
            |((monomial k (S₁.coeff k)).map (Polynomial.evalRingHom l)).eval (u l)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range j, Bk k * l := by
          refine sum_le_sum fun k hk ↦ ?_
          have hkj : k < j := mem_range.mp hk
          have htk' : S₁.coeff k = X * tk k := htk k hkj
          have hterm : ((monomial k (S₁.coeff k)).map (Polynomial.evalRingHom l)).eval (u l) =
              l * (tk k).eval l * (u l) ^ k := by
            rw [htk']; simp [Polynomial.map_monomial, eval_monomial]
          rw [hterm, abs_mul, abs_mul, abs_of_pos hl.1, abs_pow]
          have hBk_l : |(tk k).eval l| ≤ Bk k :=
            hBk k l ⟨hl.1.le, (hl.2.trans_le (min_le_right _ _)).le⟩
          have hBk_k_nn : 0 ≤ Bk k := hBk_nn k
          calc l * |(tk k).eval l| * |u l| ^ k
              ≤ l * Bk k * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_left hBk_l hl.1.le)
                (pow_le_one₀ (abs_nonneg _) hu1) (pow_nonneg (abs_nonneg _) _)
                (mul_nonneg hl.1.le hBk_k_nn)
            _ = Bk k * l := by ring
      _ = (∑ k ∈ range j, Bk k) * l := by rw [sum_mul]
  obtain ⟨L₀, hL₀_nn, hlow_le⟩ := hlow_bd
  -- Shrink `δ₂ ∈ (0, min δ₁ 1)` so `|u l| ≤ 1` and `|bivEval hiPoly l (u l)| ≥ |S₀.coeff j| / 2`.
  have hhi_tend : Tendsto (fun l ↦ |bivEval hiPoly l (u l)|) (𝓝[>] 0) (𝓝 |S₀.coeff j|) := by
    have ht : Tendsto (fun l ↦ (l, u l)) (𝓝[>] 0) (𝓝 (0, 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hu_tendsto
    rw [← hhi0]
    exact (((bivEval_continuous hiPoly).tendsto (0, 0)).comp ht).abs
  have hcj_pos : 0 < |S₀.coeff j| := abs_pos.mpr hj_ne
  have hev_final : ∀ᶠ l in 𝓝[>] 0,
      |u l| ≤ 1 ∧ |S₀.coeff j| / 2 ≤ |bivEval hiPoly l (u l)| :=
    (hu_tendsto.eventually (Metric.ball_mem_nhds 0 zero_lt_one) |>.mono fun l hl ↦ by
      change dist (u l) 0 < 1 at hl
      rw [Real.dist_eq, sub_zero] at hl; exact hl.le).and
    (hhi_tend.eventually (Ici_mem_nhds (by linarith : |S₀.coeff j| / 2 < |S₀.coeff j|)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hev_final
  set δ := min (min δ₁ 1) δ₂
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos zero_lt_one) hδ₂_pos
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_δ₀ : δ ≤ δ₀ := hδ_le_δ₁.trans hδ₁_le
  set C₁ : ℝ := (2 * L₀ / |S₀.coeff j|) ^ (1 / (j : ℝ))
  have hC₁_nn : 0 ≤ C₁ := Real.rpow_nonneg (by positivity) _
  have hv'_bd : ∀ l ∈ Set.Ioo 0 δ, |v' l| ≤ C₁ * l ^ (1 / (j : ℝ) - 1) := fun l hl ↦ by
    have hl_mem : l ∈ Metric.ball (0 : ℝ) δ₂ ∩ Set.Ioi 0 :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hl.1] using
        hl.2.trans_le (min_le_right _ _), hl.1⟩
    obtain ⟨hu1, hhi_lb⟩ := hδ₂ hl_mem
    have hzero := hS₁_van l ⟨hl.1, hl.2.trans_le hδ_le_δ₁⟩
    rw [hsplit, bivEval_add, bivEval_mul, bivEval_pow, bivEval_X] at hzero
    have hpow_eq : (u l) ^ j * bivEval hiPoly l (u l) = -bivEval lowSum l (u l) := by linarith
    have habs : |u l| ^ j * (|S₀.coeff j| / 2) ≤ L₀ * l := by
      calc |u l| ^ j * (|S₀.coeff j| / 2)
          ≤ |u l| ^ j * |bivEval hiPoly l (u l)| :=
            mul_le_mul_of_nonneg_left hhi_lb (by positivity)
        _ = |(u l) ^ j * bivEval hiPoly l (u l)| := by rw [← abs_pow, ← abs_mul]
        _ = |bivEval lowSum l (u l)| := by rw [hpow_eq, abs_neg]
        _ ≤ L₀ * l := hlow_le l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩ hu1
    have hj_rpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hpow_le : |u l| ^ j ≤ (2 * L₀ / |S₀.coeff j|) * l := by
      have : (2 * L₀ / |S₀.coeff j|) * l = (L₀ * l) / (|S₀.coeff j| / 2) := by
        field_simp [hcj_pos.ne']
      rw [this]
      exact (le_div_iff₀ (by positivity)).mpr habs
    have hu_le : |u l| ≤ C₁ * l ^ (1 / (j : ℝ)) := by
      have h1 : (|u l| ^ j) ^ (1 / (j : ℝ)) = |u l| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          mul_one_div_cancel hj_rpos.ne', Real.rpow_one]
      rw [← h1]
      calc (|u l| ^ j) ^ (1 / (j : ℝ))
          ≤ ((2 * L₀ / |S₀.coeff j|) * l) ^ (1 / (j : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
        _ = C₁ * l ^ (1 / (j : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hl.1.le]
    have hlv : |u l| = l * |v' l| := by
      dsimp [u]; rw [abs_mul, abs_of_pos hl.1]
    rw [hlv] at hu_le
    calc |v' l| = |l * v' l| / l := by rw [abs_mul, abs_of_pos hl.1]; field_simp [hl.1.ne']
      _ = (l * |v' l|) / l := by rw [abs_mul, abs_of_pos hl.1]
      _ ≤ (C₁ * l ^ (1 / (j : ℝ))) / l := div_le_div_of_nonneg_right hu_le hl.1.le
      _ = C₁ * l ^ (1 / (j : ℝ) - 1) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hl.1.ne']
  -- Step 7: Integrate `|v' l| ≤ C₁ * l^(1/j - 1)` by monotonicity to get `1/j`-Puiseux Hölder.
  set C : ℝ := C₁ * (j : ℝ)
  have hC_nn : 0 ≤ C := mul_nonneg hC₁_nn (Nat.cast_nonneg j)
  have hj_rpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hholder_ord : ∀ l μ : ℝ, 0 < l → l ≤ μ → μ < δ →
      |v μ - v l| ≤ C * (μ ^ (1 / (j : ℝ)) - l ^ (1 / (j : ℝ))) := fun l μ hl0 hle hμδ ↦ by
    have hpow_d : ∀ x : ℝ, 0 < x →
        HasDerivAt (fun x ↦ C * x ^ (1 / (j : ℝ))) (C₁ * x ^ (1 / (j : ℝ) - 1)) x := fun x hx ↦ by
      have h := (Real.hasDerivAt_rpow_const (p := 1 / (j : ℝ)) (Or.inl hx.ne')).const_mul C
      refine h.congr_deriv ?_
      dsimp [C]; field_simp [hj_rpos.ne']
    have hanti : AntitoneOn (fun x ↦ v x - C * x ^ (1 / (j : ℝ))) (Set.Icc l μ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc l μ)
        (fun x hx ↦ ((hderiv_v x ⟨lt_of_lt_of_le hl0 hx.1,
          (hx.2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).sub
          (hpow_d x (lt_of_lt_of_le hl0 hx.1))).continuousAt.continuousWithinAt)
        (fun x hx ↦
          ((hderiv_v x ⟨lt_of_lt_of_le hl0 (interior_subset hx).1,
            ((interior_subset hx).2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).sub
            (hpow_d x (lt_of_lt_of_le hl0 (interior_subset hx).1))).differentiableAt
            |>.differentiableWithinAt)
        (fun x hx ↦ by
          have hx_ioo : x ∈ Set.Ioo 0 δ :=
            ⟨lt_of_lt_of_le hl0 (interior_subset hx).1, (interior_subset hx).2.trans_lt hμδ⟩
          have hd : HasDerivAt (fun t ↦ v t - C * t ^ (1 / (j : ℝ)))
              (v' x - C₁ * x ^ (1 / (j : ℝ) - 1)) x :=
            (hderiv_v x ⟨hx_ioo.1, hx_ioo.2.trans_le hδ_le_δ₁⟩).sub (hpow_d x hx_ioo.1)
          rw [hd.deriv]
          have := (abs_le.mp (hv'_bd x hx_ioo)).2
          linarith)
    have hmono : MonotoneOn (fun x ↦ v x + C * x ^ (1 / (j : ℝ))) (Set.Icc l μ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc l μ)
        (fun x hx ↦ ((hderiv_v x ⟨lt_of_lt_of_le hl0 hx.1,
          (hx.2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).add
          (hpow_d x (lt_of_lt_of_le hl0 hx.1))).continuousAt.continuousWithinAt)
        (fun x hx ↦
          ((hderiv_v x ⟨lt_of_lt_of_le hl0 (interior_subset hx).1,
            ((interior_subset hx).2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).add
            (hpow_d x (lt_of_lt_of_le hl0 (interior_subset hx).1))).differentiableAt
            |>.differentiableWithinAt)
        (fun x hx ↦ by
          have hx_ioo : x ∈ Set.Ioo 0 δ :=
            ⟨lt_of_lt_of_le hl0 (interior_subset hx).1, (interior_subset hx).2.trans_lt hμδ⟩
          have hd : HasDerivAt (fun t ↦ v t + C * t ^ (1 / (j : ℝ)))
              (v' x + C₁ * x ^ (1 / (j : ℝ) - 1)) x :=
            (hderiv_v x ⟨hx_ioo.1, hx_ioo.2.trans_le hδ_le_δ₁⟩).add (hpow_d x hx_ioo.1)
          rw [hd.deriv]
          have := (abs_le.mp (hv'_bd x hx_ioo)).1
          linarith)
    have h1 := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    have h2 := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hholder : ∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
      |v l - v μ| ≤ C * |l ^ (1 / (j : ℝ)) - μ ^ (1 / (j : ℝ))| := fun l hl μ hμ ↦ by
    rcases le_total l μ with hle | hle
    · rw [abs_sub_comm (v l), abs_sub_comm (l ^ (1 / (j : ℝ))),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hl.1.le hle (by positivity)))]
      exact hholder_ord l μ hl.1 hle hμ.2
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hμ.1.le hle (by positivity)))]
      exact hholder_ord μ l hμ.1 hle hl.2
  have htv : ∀ (n : ℕ) (t : ℕ → ℝ), (∀ k ≤ n, t k ∈ Set.Ioo 0 δ) →
      (∀ k < n, t k ≤ t (k + 1)) →
      ∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / (j : ℝ)) :=
    fun n t ht hmono ↦ by
      calc ∑ k ∈ range n, |v (t (k + 1)) - v (t k)|
          ≤ ∑ k ∈ range n, C * ((t (k + 1)) ^ (1 / (j : ℝ)) - (t k) ^ (1 / (j : ℝ))) :=
            sum_le_sum fun k hk ↦
              hholder_ord (t k) (t (k + 1)) (ht k (mem_range.mp hk).le).1
                (hmono k (mem_range.mp hk)) (ht (k + 1) (mem_range.mp hk)).2
        _ = C * ((t n) ^ (1 / (j : ℝ)) - (t 0) ^ (1 / (j : ℝ))) := by
            rw [← mul_sum, Finset.sum_range_sub (fun k ↦ (t k) ^ (1 / (j : ℝ))) n]
        _ ≤ C * δ ^ (1 / (j : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_nn
            have h1 : (t n) ^ (1 / (j : ℝ)) ≤ δ ^ (1 / (j : ℝ)) :=
              Real.rpow_le_rpow (ht n le_rfl).1.le (ht n le_rfl).2.le (by positivity)
            have h2 : 0 ≤ (t 0) ^ (1 / (j : ℝ)) := Real.rpow_nonneg (ht 0 (Nat.zero_le n)).1.le _
            linarith
  obtain ⟨vStar, hvStar⟩ := real_algebraic_branch_tendsto hP hδ₀ hcont hbd heq
  exact ⟨vStar, j, C, δ, hj_pos, hC_nn, hδ_pos, hδ_le_δ₀, hvStar, hholder, htv⟩

/-! ### Part 2: End-to-end Mertens–Neyman (1981) uniform value for algebraic stochastic games -/

/-- **Mertens–Neyman (1981) Uniform Value Existence for Algebraic Stochastic Games**
(zero `hshap`, zero `hvar`, zero `hpuiseux`, zero `h1`/`h2`/`hlo_le_hi`!):
if the Shapley discounted value `discVal G · s` of a finite zero-sum stochastic game `G`
satisfies any nonzero polynomial equation `P_s(l, discVal G l s) = 0` on `(0, δ₀)` (which holds
for all finite stochastic games by Tarski–Seidenberg / Bewley–Kohlberg 1976), then:
1. `discVal G` converges as `l → 0⁺` to `vStar : S → ℝ`,
2. `discVal G` satisfies a uniform `1/K`-Puiseux Hölder bound (and hence finite TV) near `0⁺`, and
3. the exact two-sided uniform value `vStar` exists on the actual finite game tree against ALL
   arbitrary history-dependent opponent strategies!
Adapted from [mertensneyman1981]; differs from the cited statement in formalization scope. -/
@[main_result, cite mertensneyman1981
  "Main theorem (Algebraic uniform value)" (relation := adapted)]
theorem mertens_neyman_uniform_value_of_algebraic
    {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty S] [Nonempty A] [Nonempty B]
    (G : StochGame S A B) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (halg : ∀ s : S, ∃ P : ℝ[X][X], P ≠ 0 ∧
      ∀ l ∈ Set.Ioo 0 δ₀, bivEval P l (discVal G l s) = 0) :
    ∃ vStar : S → ℝ,
      (∀ s : S, Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 (vStar s))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat S A B A, ∃ N₁ : ℕ,
        ∀ n ≥ N₁, ∀ τ : HistStrat S A B B, ∀ s₀ : S,
          vStar s₀ - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat S A B B, ∃ N₂ : ℕ,
        ∀ n ≥ N₂, ∀ σ : HistStrat S A B A, ∀ s₀ : S,
          gameTreeExpect G σ τ n [] s₀ / n ≤ vStar s₀ + ε) := by
  classical
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ s a b, |G.reward s a b| ≤ M := by
    refine ⟨∑ s : S, ∑ a : A, ∑ b : B, |G.reward s a b|,
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun s a b ↦ ?_⟩
    calc |G.reward s a b|
        ≤ ∑ b' : B, |G.reward s a b'| :=
          single_le_sum (f := fun b' : B ↦ |G.reward s a b'|) (fun _ _ ↦ abs_nonneg _) (mem_univ b)
      _ ≤ ∑ a' : A, ∑ b' : B, |G.reward s a' b'| :=
          single_le_sum (f := fun a' : A ↦ ∑ b' : B, |G.reward s a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ a)
      _ ≤ ∑ s' : S, ∑ a' : A, ∑ b' : B, |G.reward s' a' b'| :=
          single_le_sum (f := fun s' : S ↦ ∑ a' : A, ∑ b' : B, |G.reward s' a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s)
  obtain ⟨M, hM, hrew⟩ := hM_ex
  have hcont_s : ∀ s : S, ContinuousOn (fun l ↦ discVal G l s) (Set.Ioo 0 δ₀) := fun s l hl ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set Lc : ℝ := 2 * M / l + 1
    have hLc_pos : 0 < Lc := by have : 0 ≤ 2 * M / l := div_nonneg (by linarith) hl.1.le; linarith
    refine ⟨ε / Lc, by positivity, fun μ hμ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip := discVal_lip G hrew hμ.1 (hμ.2.le.trans hδ₀1) hl.1 (hl.2.le.trans hδ₀1) s
    have hdiv_le : 2 * M / max μ l ≤ 2 * M / l :=
      div_le_div_of_nonneg_left (by positivity) hl.1 (le_max_right μ l)
    calc |discVal G μ s - discVal G l s|
        ≤ (2 * M / max μ l) * |μ - l| := hlip
      _ ≤ Lc * |μ - l| := mul_le_mul_of_nonneg_right (by dsimp [Lc]; linarith) (abs_nonneg _)
      _ < Lc * (ε / Lc) := mul_lt_mul_of_pos_left hdist hLc_pos
      _ = ε := by field_simp [hLc_pos.ne']
  have hpui_s : ∀ s : S, ∃ (K : ℕ) (C δ : ℝ), 1 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
        |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| := fun s ↦ by
    obtain ⟨P, hP, heq⟩ := halg s
    obtain ⟨_, K, C, δ, hK, hC, hδ, hδle, _, hhold, _⟩ :=
      real_algebraic_puiseux_holder hP hδ₀ (hcont_s s)
        (fun l hl ↦ discVal_abs_le G hM hrew hl.1 (hl.2.le.trans hδ₀1) s) heq
    exact ⟨K, C, δ, hK, hC, hδ, hδle, hhold⟩
  choose Ks Cs δs hKs hCs hδs hδs_le hholds using hpui_s
  let K : ℕ := Finset.univ.sup Ks
  have hK_ge1 : 1 ≤ K := by
    let s₀ := Classical.arbitrary S
    exact (hKs s₀).trans (Finset.le_sup (mem_univ s₀))
  have hK_ge : ∀ s : S, Ks s ≤ K := fun s ↦ Finset.le_sup (mem_univ s)
  let δmin : ℝ := (Finset.univ.inf' Finset.univ_nonempty δs) / 2
  have hδmin_pos : 0 < δmin := by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δs
    dsimp [δmin]; rw [hs₀]; linarith [hδs s₀]
  have hδmin_lt : ∀ s : S, δmin < δs s := fun s ↦ by
    have hle := Finset.inf'_le δs (mem_univ s)
    dsimp [δmin]; linarith [hδs s]
  have hδmin_le1 : δmin ≤ 1 := by
    let s₀ := Classical.arbitrary S
    exact ((hδmin_lt s₀).le.trans (hδs_le s₀)).trans hδ₀1
  -- Elementary bound: for `1 ≤ k ≤ K` and `x, y ∈ (0, 1]`, `|x^q - y^q| ≤ q |x - y|` (`q = K/k`).
  have hpow_lift : ∀ s : S, ∀ l μ : ℝ, 0 < l → l ≤ δmin → 0 < μ → μ ≤ δmin →
      |l ^ (1 / (Ks s : ℝ)) - μ ^ (1 / (Ks s : ℝ))| ≤
        ((K : ℝ) / (Ks s : ℝ)) * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| := by
    intro s l μ hl0 hl1 hμ0 hμ1
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < Ks s := Nat.cast_pos.mpr (by have := hKs s; omega)
    set q : ℝ := (K : ℝ) / (Ks s : ℝ)
    have hq_ge1 : 1 ≤ q := (one_le_div hk_pos).mpr (by exact_mod_cast hK_ge s)
    set a := l ^ (1 / (K : ℝ))
    set b := μ ^ (1 / (K : ℝ))
    have ha0 : 0 < a := Real.rpow_pos_of_pos hl0 _
    have hb0 : 0 < b := Real.rpow_pos_of_pos hμ0 _
    have ha1 : a ≤ 1 := Real.rpow_le_one hl0.le (hl1.trans hδmin_le1) (by positivity)
    have hb1 : b ≤ 1 := Real.rpow_le_one hμ0.le (hμ1.trans hδmin_le1) (by positivity)
    have heqa : a ^ q = l ^ (1 / (Ks s : ℝ)) := by
      dsimp [a, q]; rw [← Real.rpow_mul hl0.le]; congr 1; field_simp [hK_pos.ne']
    have heqb : b ^ q = μ ^ (1 / (Ks s : ℝ)) := by
      dsimp [b, q]; rw [← Real.rpow_mul hμ0.le]; congr 1; field_simp [hK_pos.ne']
    rw [← heqa, ← heqb]
    have hmvt := (convex_Ioc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ ↦ x ^ q) (f' := fun x : ℝ ↦ q * x ^ (q - 1))
      (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith),
          abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
        calc q * x ^ (q - 1) ≤ q * 1 :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.1.le hx.2 (by linarith)) (by linarith)
          _ = q := mul_one q)
      ⟨hb0, hb1⟩ ⟨ha0, ha1⟩
    simpa [Real.norm_eq_abs] using hmvt
  let Cuni : ℝ := ∑ s : S, Cs s * ((K : ℝ) / (Ks s : ℝ))
  have hCuni_nn : 0 ≤ Cuni := sum_nonneg fun s _ ↦ by
    have := hCs s; have := hKs s; positivity
  exact mertens_neyman_uniform_value_exists G (K := (K : ℝ)) (C := Cuni) (l₀ := δmin)
    (by exact_mod_cast hK_ge1) hCuni_nn hδmin_pos hδmin_le1
    fun l μ hl0 hl1 hμ0 hμ1 s ↦ by
      have h1 := hholds s l ⟨hl0, hl1.trans_lt (hδmin_lt s)⟩ μ ⟨hμ0, hμ1.trans_lt (hδmin_lt s)⟩
      have h2 := hpow_lift s l μ hl0 hl1 hμ0 hμ1
      have hCs_le : Cs s * ((K : ℝ) / (Ks s : ℝ)) ≤ Cuni :=
        single_le_sum (f := fun s' : S ↦ Cs s' * ((K : ℝ) / (Ks s' : ℝ)))
          (fun s' _ ↦ by have := hCs s'; have := hKs s'; positivity) (mem_univ s)
      calc |discVal G l s - discVal G μ s|
          ≤ Cs s * |l ^ (1 / (Ks s : ℝ)) - μ ^ (1 / (Ks s : ℝ))| := h1
        _ ≤ Cs s * (((K : ℝ) / (Ks s : ℝ)) * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))|) :=
            mul_le_mul_of_nonneg_left h2 (hCs s)
        _ = (Cs s * ((K : ℝ) / (Ks s : ℝ))) * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| := by ring
        _ ≤ Cuni * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| :=
            mul_le_mul_of_nonneg_right hCs_le (abs_nonneg _)

/-! ### Part 2b: Tarski–Seidenberg QE (Cohen–Hörmander) & Unconditional Mertens–Neyman (1981) -/

section TarskiSeidenberg

/-- Three-valued real sign type for Cohen–Hörmander sign-table determinacy. -/
inductive Sign where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

/-- Enumerate all three signs. -/
def Sign.all : Finset Sign := {.neg, .zero, .pos}

theorem Sign.mem_all (s : Sign) : s ∈ Sign.all := by
  cases s <;> simp [Sign.all]

/-- Sign negation. -/
def Sign.negate : Sign → Sign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

/-- Sign multiplication. -/
def Sign.mul : Sign → Sign → Sign
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos, s => s
  | .neg, s => s.negate

/-- Sign exponentiation. -/
def Sign.pow : Sign → ℕ → Sign
  | _, 0 => .pos
  | s, k + 1 => s.mul (s.pow k)

/-- Real sign function valued in `Sign`. -/
noncomputable def signOf (x : ℝ) : Sign :=
  if x < 0 then .neg else if 0 < x then .pos else .zero

theorem signOf_zero : signOf 0 = .zero := by simp [signOf]
theorem signOf_one : signOf 1 = .pos := by simp [signOf]

theorem signOf_eq_zero_iff {x : ℝ} : signOf x = .zero ↔ x = 0 := by
  unfold signOf; split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [ne_of_gt h2]
  · simp [le_antisymm (not_lt.mp h2) (not_lt.mp h1)]

theorem signOf_eq_pos_iff {x : ℝ} : signOf x = .pos ↔ 0 < x := by
  unfold signOf; split_ifs with h1 h2
  · simp [not_lt.mpr h1.le]
  · simp [h2]
  · simp [h2]

theorem signOf_eq_neg_iff {x : ℝ} : signOf x = .neg ↔ x < 0 := by
  unfold signOf; split_ifs with h1 h2 <;> simp_all

theorem signOf_mul (a b : ℝ) : signOf (a * b) = (signOf a).mul (signOf b) := by
  have hm0 : ∀ u : Sign, u.mul .zero = .zero := fun u ↦ by cases u <;> rfl
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [signOf_eq_neg_iff.mpr ha, signOf_eq_neg_iff.mpr hb,
      signOf_eq_pos_iff.mpr (mul_pos_of_neg_of_neg ha hb)]; rfl
  · simp [signOf_zero, hm0]
  · rw [signOf_eq_neg_iff.mpr ha, signOf_eq_pos_iff.mpr hb,
      signOf_eq_neg_iff.mpr (mul_neg_of_neg_of_pos ha hb)]; rfl
  · simp [signOf_zero, Sign.mul]
  · simp [signOf_zero, Sign.mul]
  · simp [signOf_zero, Sign.mul]
  · rw [signOf_eq_pos_iff.mpr ha, signOf_eq_neg_iff.mpr hb,
      signOf_eq_neg_iff.mpr (mul_neg_of_pos_of_neg ha hb)]; rfl
  · simp [signOf_zero, hm0]
  · rw [signOf_eq_pos_iff.mpr ha, signOf_eq_pos_iff.mpr hb,
      signOf_eq_pos_iff.mpr (mul_pos ha hb)]; rfl

theorem signOf_pow (a : ℝ) (k : ℕ) : signOf (a ^ k) = (signOf a).pow k := by
  induction k with
  | zero => simp [Sign.pow, signOf_one]
  | succ k ih => rw [pow_succ', signOf_mul, ih, Sign.pow]

theorem Sign.pow_mul_cancel {s t : Sign} (hs : s ≠ .zero) (k : ℕ) :
    (s.pow k).mul ((s.pow k).mul t) = t := by
  have hsq : ∀ u : Sign, u ≠ .zero → u.mul u = .pos := by
    intro u hu; cases u <;> simp_all [Sign.mul, Sign.negate]
  have hmul_ne : ∀ a b : Sign, a ≠ .zero → b ≠ .zero → a.mul b ≠ .zero := by
    intro a b ha hb; cases a <;> cases b <;> simp_all [Sign.mul, Sign.negate]
  have hpow_ne : ∀ j : ℕ, s.pow j ≠ .zero := by
    intro j; induction j with
    | zero => simp [Sign.pow]
    | succ j ih => exact hmul_ne s (s.pow j) hs ih
  have hmul_assoc : ∀ a b c : Sign, a.mul (b.mul c) = (a.mul b).mul c := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have hpos_mul : ∀ c : Sign, Sign.mul .pos c = c := fun c ↦ by cases c <;> rfl
  rw [hmul_assoc, hsq (s.pow k) (hpow_ne k), hpos_mul]

/-- Real sign of `p.eval y` for sufficiently large `y` (handles degree 0 too). -/
theorem eventually_atTop_signOf {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ R : ℝ, ∀ y : ℝ, R ≤ y → signOf (p.eval y) = signOf p.leadingCoeff := by
  by_cases hd : p.natDegree = 0
  · refine ⟨0, fun y _ ↦ ?_⟩
    have hpc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
    rw [hpc, eval_C, leadingCoeff_C]
  · have hd_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hd
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have htail : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y →
        |∑ i ∈ range p.natDegree, p.coeff i * y ^ i| ≤ M * y ^ (p.natDegree - 1) := by
      refine ⟨∑ i ∈ range p.natDegree, |p.coeff i|,
        sum_nonneg fun _ _ ↦ abs_nonneg _, fun y hy ↦ ?_⟩
      calc |∑ i ∈ range p.natDegree, p.coeff i * y ^ i|
          ≤ ∑ i ∈ range p.natDegree, |p.coeff i * y ^ i| := abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ range p.natDegree, |p.coeff i| * y ^ i :=
            sum_congr rfl fun i _ ↦ by
              rw [abs_mul, abs_pow, abs_of_pos (by linarith : 0 < y)]
        _ ≤ ∑ i ∈ range p.natDegree, |p.coeff i| * y ^ (p.natDegree - 1) :=
            sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hy (by have := mem_range.mp hi; omega)) (abs_nonneg _)
        _ = (∑ i ∈ range p.natDegree, |p.coeff i|) * y ^ (p.natDegree - 1) := by rw [sum_mul]
    obtain ⟨M, hM, hMbd⟩ := htail
    refine ⟨max 1 (2 * M / |p.leadingCoeff|), fun y hy ↦ ?_⟩
    have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
    have hy_pos : 0 < y := by linarith
    have hy_big : 2 * M / |p.leadingCoeff| ≤ y := (le_max_right _ _).trans hy
    have heval : p.eval y = p.leadingCoeff * y ^ p.natDegree +
        ∑ i ∈ range p.natDegree, p.coeff i * y ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, add_comm]
    have hpow_eq : y ^ p.natDegree = y * y ^ (p.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hdom : M * y ^ (p.natDegree - 1) < |p.leadingCoeff| * y ^ p.natDegree := by
      have h1 : 2 * M ≤ |p.leadingCoeff| * y := by
        have := (div_le_iff₀ (abs_pos.mpr hlc)).mp hy_big; linarith
      rw [hpow_eq, ← mul_assoc]
      have hp_pos : 0 < y ^ (p.natDegree - 1) := pow_pos hy_pos _
      by_cases hM0 : M = 0
      · subst hM0; rw [zero_mul]
        exact mul_pos (mul_pos (abs_pos.mpr hlc) hy_pos) hp_pos
      · have hlt : M < |p.leadingCoeff| * y := by linarith [lt_of_le_of_ne hM (Ne.symm hM0)]
        exact mul_lt_mul_of_pos_right hlt hp_pos
    have hrem := abs_le.mp (hMbd y hy1)
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · rw [abs_of_neg hneg] at hdom
      have hp_neg : p.eval y < 0 := by rw [heval]; linarith
      rw [signOf_eq_neg_iff.mpr hp_neg, signOf_eq_neg_iff.mpr hneg]
    · rw [abs_of_pos hpos] at hdom
      have hp_pos : 0 < p.eval y := by rw [heval]; linarith
      rw [signOf_eq_pos_iff.mpr hp_pos, signOf_eq_pos_iff.mpr hpos]

/-- Real sign of `p.eval y` for sufficiently negative `y`. -/
theorem eventually_atBot_signOf {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ R : ℝ, ∀ y : ℝ, y ≤ R →
      signOf (p.eval y) = (signOf p.leadingCoeff).mul (signOf ((-1 : ℝ) ^ p.natDegree)) := by
  let q : ℝ[X] := p.comp (-X)
  have hq_ne : q ≠ 0 := fun h ↦ hp (by
    have := congrArg (fun r : ℝ[X] ↦ r.comp (-X)) h
    simpa [q, comp_assoc] using this)
  have hq_lc : q.leadingCoeff = p.leadingCoeff * (-1 : ℝ) ^ p.natDegree := by
    dsimp [q]
    rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; norm_num),
      leadingCoeff_neg, leadingCoeff_X]
  obtain ⟨R, hR⟩ := eventually_atTop_signOf hq_ne
  refine ⟨-R, fun y hy ↦ ?_⟩
  have h := hR (-y) (by linarith)
  have hev : q.eval (-y) = p.eval y := by simp [q, eval_comp]
  rwa [hev, hq_lc, signOf_mul] at h

/-- Alternating sign table over `m` strictly sorted points `r₀ < ... < r_{m-1}`:
`init` holds on `(-∞, r₀)` (or all of `ℝ` when `rest = []`), and each `(pt, iv)` in `rest`
holds `(signAt r_j, signOn (r_j, r_{j+1}))` (with the last `iv` on `(r_{m-1}, +∞)`). -/
abbrev SignTable (α : Type*) := α × List (α × α)

/-- Flatten a `SignTable` to its `2m + 1` sign vectors. -/
def SignTable.toList {α : Type*} : SignTable α → List α
  | (v₀, rest) => v₀ :: rest.flatMap fun p ↦ [p.1, p.2]

/-- Map a function over every entry of a `SignTable`. -/
def SignTable.map {α β : Type*} (f : α → β) : SignTable α → SignTable β
  | (v₀, rest) => (f v₀, rest.map fun p ↦ (f p.1, f p.2))

/-- Build a `SignTable` from `f : ℝ → α` sampled on the intervals and points of sorted `rs`. -/
noncomputable def tableOfPtsAux {α : Type*} (f : ℝ → α) : ℝ → List ℝ → List (α × α)
  | a, [] => [(f a, f (a + 1))]
  | a, b :: bs => (f a, f ((a + b) / 2)) :: tableOfPtsAux f b bs

/-- Sign-table decomposition of `f` along a sorted list of real points. -/
noncomputable def tableOfPts {α : Type*} (f : ℝ → α) : List ℝ → SignTable α
  | [] => (f 0, [])
  | r :: rs => (f (r - 1), tableOfPtsAux f r rs)

/-- Drop every point entry where `keep pt = false` (merging its flanking intervals). -/
def filterPoints {α : Type*} (keep : α → Bool) : SignTable α → SignTable α
  | (v₀, []) => (v₀, [])
  | (v₀, (pt, v₁) :: rest) =>
    if keep pt then (v₀, (pt, v₁) :: (filterPoints keep (v₁, rest)).2)
    else filterPoints keep (v₀, rest)

/-- Expand a single open interval with constant vector `iv` and endpoint signs `sL, sR`:
when `sL, sR` are distinct nonzero signs, insert a single zero crossing `(0, sR)`. -/
def expandIvl {α : Type*} (setVal : Sign → α → α) (sL sR : Sign) (iv : α) : SignTable α :=
  let s0 := if sL = .zero then sR else sL
  if sL ≠ .zero ∧ sR ≠ .zero ∧ sL ≠ sR then
    (setVal sL iv, [(setVal .zero iv, setVal sR iv)])
  else
    (setVal s0 iv, [])

/-- Join a left `SignTable`, a point entry `pt`, and a right `SignTable`. -/
def joinTable {α : Type*} (t₁ : SignTable α) (pt : α) (t₂ : SignTable α) : SignTable α :=
  (t₁.1, t₁.2 ++ (pt, t₂.1) :: t₂.2)

/-- Tagged alternating sign table where each point entry carries an auxiliary `Sign`. -/
abbrev TaggedTable (β : Type*) := β × List ((β × Sign) × β)

/-- Build a `TaggedTable` from base function `f : ℝ → β` and point-tag `h : ℝ → Sign`. -/
noncomputable def tableOfTagAux {β : Type*} (f : ℝ → β) (h : ℝ → Sign) :
    ℝ → List ℝ → List ((β × Sign) × β)
  | a, [] => [((f a, h a), f (a + 1))]
  | a, b :: bs => ((f a, h a), f ((a + b) / 2)) :: tableOfTagAux f h b bs

/-- Tagged sign-table decomposition using sign classifier `h`. -/
noncomputable def tableOfTag {β : Type*} (f : ℝ → β) (h : ℝ → Sign) :
    List ℝ → TaggedTable β
  | [] => (f 0, [])
  | r :: rs => (f (r - 1), tableOfTagAux f h r rs)

/-- Filter points by `keep`, computing `tag pt : Sign` before projecting base vectors by `proj`. -/
def filterTag {α β : Type*} (keep : α → Bool) (tag : α → Sign) (proj : α → β) :
    SignTable α → TaggedTable β
  | (v₀, []) => (proj v₀, [])
  | (v₀, (pt, v₁) :: rest) =>
    if keep pt then
      (proj v₀, ((proj pt, tag pt), proj v₁) :: (filterTag keep tag proj (v₁, rest)).2)
    else
      filterTag keep tag proj (v₀, rest)

/-- Insert a piecewise strictly-monotone function `p` into a `TaggedTable`, using `sL, sPos` as
its left/right boundary signs and reading `p`'s sign at each point directly from the tag. -/
def insertMono {β : Type*} (setVal : Sign → β → β) (sPos : Sign) :
    Sign → TaggedTable β → SignTable β
  | sL, (iv, []) => expandIvl setVal sL sPos iv
  | sL, (iv, ((pt, sR), ivNext) :: rest) =>
    joinTable (expandIvl setVal sL sR iv) (setVal sR pt)
      (insertMono setVal sPos sR (ivNext, rest))

/-- Finite set of all real roots of nonzero polynomials in `S : Finset ℝ[X]`. -/
noncomputable def rootFinset (S : Finset ℝ[X]) : Finset ℝ :=
  S.biUnion fun p ↦ if p = 0 then ∅ else p.roots.toFinset

/-- Strictly sorted list of all real roots of nonzero polynomials in `S : Finset ℝ[X]`. -/
noncomputable def rootList (S : Finset ℝ[X]) : List ℝ :=
  (rootFinset S).sort (· ≤ ·)

theorem mem_rootList {S : Finset ℝ[X]} {r : ℝ} :
    r ∈ rootList S ↔ ∃ p ∈ S, p ≠ 0 ∧ p.eval r = 0 := by
  simp only [rootList, Finset.mem_sort, rootFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hr⟩
    by_cases hp0 : p = 0
    · simp [hp0] at hr
    · simp only [hp0, ↓reduceIte, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def] at hr
      exact ⟨p, hp, hp0, hr⟩
  · rintro ⟨p, hp, hp0, hr⟩
    exact ⟨p, hp, by simp [hp0, mem_roots hp0, hr]⟩

theorem pairwise_lt_rootList (S : Finset ℝ[X]) : (rootList S).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort (rootFinset S) (· ≤ ·)
  have hnd := Finset.sort_nodup (rootFinset S) (· ≤ ·)
  exact (hle.and hnd).imp fun {a b} ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

/-- A sorted list `rs` covers all real roots of all nonzero polynomials in `S`. -/
def CoversRoots (S : Finset ℝ[X]) (rs : List ℝ) : Prop :=
  ∀ p ∈ S, p ≠ 0 → ∀ r : ℝ, p.eval r = 0 → r ∈ rs

theorem coversRoots_rootList (S : Finset ℝ[X]) : CoversRoots S (rootList S) :=
  fun p hp hp0 _ hr ↦ mem_rootList.mpr ⟨p, hp, hp0, hr⟩

theorem list_eq_of_pairwise_lt {l₁ l₂ : List ℝ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exfalso; simpa using (hmem b).mpr (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exfalso; simpa using (hmem a).mp (by simp)
    | cons b bs =>
      have hab : a = b := by
        rcases lt_trichotomy a b with h | h | h
        · exfalso
          have ha2 : a ∈ b :: bs := (hmem a).mp (by simp)
          rcases List.mem_cons.mp ha2 with rfl | ha'
          · exact lt_irrefl _ h
          · exact lt_asymm h (List.rel_of_pairwise_cons h₂ ha')
        · exact h
        · exfalso
          have hb1 : b ∈ a :: as := (hmem b).mpr (by simp)
          rcases List.mem_cons.mp hb1 with rfl | hb'
          · exact lt_irrefl _ h
          · exact lt_asymm h (List.rel_of_pairwise_cons h₁ hb')
      subst hab
      congr 1
      refine ih h₁.tail h₂.tail fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa; rcases hx.mp (Or.inr hxa) with rfl | h'
        · exact absurd hxa (fun hm ↦ lt_irrefl _ (List.rel_of_pairwise_cons h₁ hm))
        · exact h'
      · intro hxb; rcases hx.mpr (Or.inr hxb) with rfl | h'
        · exact absurd hxb (fun hm ↦ lt_irrefl _ (List.rel_of_pairwise_cons h₂ hm))
        · exact h'

/-- Sign constancy of `p : ℝ[X]` on any closed interval containing no root of `p`. -/
theorem signOf_poly_eq_of_no_root {p : ℝ[X]} {a b : ℝ}
    (hno : ∀ y ∈ Set.Icc (min a b) (max a b), p.eval y ≠ 0) :
    signOf (p.eval a) = signOf (p.eval b) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ p.eval y) (Set.Icc (min a b) (max a b)) :=
    (p.continuous_eval₂ (RingHom.id ℝ)).continuousOn
  have ha_ne : p.eval a ≠ 0 := hno a ⟨min_le_left _ _, le_max_left _ _⟩
  have hb_ne : p.eval b ≠ 0 := hno b ⟨min_le_right _ _, le_max_right _ _⟩
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
    · rw [signOf_eq_neg_iff.mpr ha_neg, signOf_eq_neg_iff.mpr hb_neg]
    · exfalso
      rcases le_total a b with hab | hba
      · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hab
          (hcont.mono (by rw [min_eq_left hab, max_eq_right hab])) ⟨ha_neg.le, hb_pos.le⟩
        exact hno y (by rwa [min_eq_left hab, max_eq_right hab]) hy0
      · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hba
          (hcont.mono (by rw [min_eq_right hba, max_eq_left hba])) ⟨ha_neg.le, hb_pos.le⟩
        exact hno y (by rwa [min_eq_right hba, max_eq_left hba]) hy0
  · rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
    · exfalso
      rcases le_total a b with hab | hba
      · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hab
          (hcont.mono (by rw [min_eq_left hab, max_eq_right hab])) ⟨hb_neg.le, ha_pos.le⟩
        exact hno y (by rwa [min_eq_left hab, max_eq_right hab]) hy0
      · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hba
          (hcont.mono (by rw [min_eq_right hba, max_eq_left hba])) ⟨hb_neg.le, ha_pos.le⟩
        exact hno y (by rwa [min_eq_right hba, max_eq_left hba]) hy0
    · rw [signOf_eq_pos_iff.mpr ha_pos, signOf_eq_pos_iff.mpr hb_pos]

/-- `f : ℝ → α` is constant on every closed interval avoiding `rs`. -/
def ConstOff {α : Type*} (f : ℝ → α) (rs : List ℝ) : Prop :=
  ∀ a b : ℝ, (∀ r ∈ rs, ¬ (min a b ≤ r ∧ r ≤ max a b)) → f a = f b

theorem constOff_signFun {S : Finset ℝ[X]} {rs : List ℝ} (hcov : CoversRoots S rs) :
    ConstOff (fun y (q : ℝ[X]) ↦ if q ∈ S then signOf (q.eval y) else .zero) rs := by
  intro a b hno; funext q
  by_cases hq : q ∈ S
  · simp only [hq, ↓reduceIte]
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact signOf_poly_eq_of_no_root fun y hy hy0 ↦ hno y (hcov q hq hq0 y hy0) hy
  · simp [hq]

/-- Optional strict lower / upper bounds representing `(-∞, +∞)` endpoints. -/
def Above : Option ℝ → ℝ → Prop
  | none, _ => True
  | some a, y => a < y

/-- Order relation indicating `x` lies below an optional upper endpoint. -/
def Below : Option ℝ → ℝ → Prop
  | none, _ => True
  | some b, y => y < b

/-- Every real number `y` shares its `f`-value with some entry of `(tableOfPts f rs).toList`. -/
theorem exists_mem_tableOfPts_of_constOff {α : Type*} {f : ℝ → α} {rs : List ℝ}
    (hsort : rs.Pairwise (· < ·)) (hconst : ConstOff f rs) (y : ℝ) :
    ∃ s ∈ (tableOfPts f rs).toList, s = f y := by
  have hsub : ∀ (a : ℝ) (bs l : List ℝ), (a :: bs).Pairwise (· < ·) →
      (∀ u ∈ l, u < a) → ConstOff f (l ++ a :: bs) → ∀ z : ℝ, a ≤ z →
      ∃ s ∈ (tableOfPtsAux f a bs).flatMap fun p ↦ [p.1, p.2], s = f z := by
    intro a bs; induction bs generalizing a with
    | nil =>
      intro _ l hl hcl z haz
      simp only [tableOfPtsAux, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      by_cases hza : z = a
      · exact ⟨f a, Or.inl rfl, by rw [hza]⟩
      · refine ⟨f (a + 1), Or.inr rfl, hcl (a + 1) z fun u hu hmem ↦ ?_⟩
        have hmin : a < min (a + 1) z := lt_min (by linarith) (lt_of_le_of_ne haz (Ne.symm hza))
        rcases List.mem_append.mp hu with hu1 | hu2
        · linarith [hl u hu1, hmem.1]
        · simp only [List.mem_singleton] at hu2; subst hu2; linarith [hmem.1]
    | cons b bs ih =>
      intro l hs hl hcl z haz
      have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
      simp only [tableOfPtsAux, List.flatMap_cons, List.mem_cons, List.mem_append]
      by_cases hza : z = a
      · exact ⟨f a, Or.inl (Or.inl rfl), by rw [hza]⟩
      · have hlt_a : a < z := lt_of_le_of_ne haz (Ne.symm hza)
        by_cases hzb : z < b
        · refine ⟨f ((a + b) / 2), Or.inl (Or.inr (Or.inl rfl)),
            hcl ((a + b) / 2) z fun u hu hmem ↦ ?_⟩
          have hmin : a < min ((a + b) / 2) z := lt_min (by linarith) hlt_a
          have hmax : max ((a + b) / 2) z < b := max_lt (by linarith) hzb
          rcases List.mem_append.mp hu with hu1 | hu2
          · linarith [hl u hu1, hmem.1]
          · rcases List.mem_cons.mp hu2 with rfl | hu3
            · linarith [hmem.1]
            · rcases List.mem_cons.mp hu3 with rfl | hu4
              · linarith [hmem.2]
              · linarith [List.rel_of_pairwise_cons hs.tail hu4, hmem.2]
        · push Not at hzb
          have hcl' : ConstOff f ((l ++ [a]) ++ b :: bs) := by simpa [List.append_assoc] using hcl
          have hl' : ∀ u ∈ l ++ [a], u < b := fun u hu ↦ by
            rcases List.mem_append.mp hu with hu1 | hu2
            · exact (hl u hu1).trans hab
            · simp only [List.mem_singleton] at hu2; subst hu2; exact hab
          obtain ⟨s, hs_mem, hs_eq⟩ := ih b (l ++ [a]) hs.tail hl' hcl' z hzb
          exact ⟨s, Or.inr hs_mem, hs_eq⟩
  cases rs with
  | nil =>
    exact ⟨f 0, by simp [tableOfPts, SignTable.toList], hconst 0 y (by simp)⟩
  | cons r rs =>
    simp only [tableOfPts, SignTable.toList, List.mem_cons]
    by_cases hy : y < r
    · refine ⟨f (r - 1), Or.inl rfl, hconst (r - 1) y fun u hu hmem ↦ ?_⟩
      have hru : r ≤ u := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons hsort hu').le
      have hmax : max (r - 1) y < r := max_lt (by linarith) hy
      linarith [hmem.2]
    · obtain ⟨s, hs_mem, hs_eq⟩ := hsub r rs [] hsort (by simp) (by simpa using hconst) y
        (le_of_not_gt hy)
      exact ⟨s, Or.inr hs_mem, hs_eq⟩

/-- Every entry of `(tableOfPts f rs).toList` is achieved at some real number `y : ℝ`. -/
theorem mem_tableOfPts_exists {α : Type*} (f : ℝ → α) (rs : List ℝ)
    {s : α} (hs : s ∈ (tableOfPts f rs).toList) : ∃ y : ℝ, f y = s := by
  have haux : ∀ (a : ℝ) (bs : List ℝ) {t : α},
      t ∈ (tableOfPtsAux f a bs).flatMap (fun p ↦ [p.1, p.2]) → ∃ y : ℝ, f y = t := by
    intro a bs; induction bs generalizing a with
    | nil =>
      intro t ht
      simp only [tableOfPtsAux, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨a + 1, rfl⟩
    | cons b bs ih =>
      intro t ht
      simp only [tableOfPtsAux, List.flatMap_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with (h1 | h2) | ht'
      · exact ⟨a, h1.symm⟩
      · exact ⟨(a + b) / 2, h2.symm⟩
      · exact ih b ht'
  cases rs with
  | nil =>
    simp only [tableOfPts, SignTable.toList, List.flatMap_nil, List.mem_singleton] at hs
    exact ⟨0, hs.symm⟩
  | cons r rs =>
    simp only [tableOfPts, SignTable.toList, List.mem_cons] at hs
    rcases hs with rfl | hs'
    · exact ⟨r - 1, rfl⟩
    · exact haux r rs hs'

/-- First interval sample point immediately to the right of `b`. -/
noncomputable def sampleAfter (b : ℝ) : List ℝ → ℝ
  | [] => b + 1
  | c :: _ => (b + c) / 2

/-- Tail of `tableOfPtsAux` after peeling off point `b`. -/
noncomputable def tableTail {α : Type*} (f : ℝ → α) : List ℝ → List (α × α)
  | [] => []
  | c :: cs => tableOfPtsAux f c cs

/-- Tail of `tableOfTagAux` after peeling off point `b`. -/
noncomputable def tableTagTail {β : Type*} (f : ℝ → β) (h : ℝ → Sign) :
    List ℝ → List ((β × Sign) × β)
  | [] => []
  | c :: cs => tableOfTagAux f h c cs

theorem tableOfPtsAux_eq_cons {α : Type*} (f : ℝ → α) (b : ℝ) (bs : List ℝ) :
    tableOfPtsAux f b bs = (f b, f (sampleAfter b bs)) :: tableTail f bs := by
  cases bs <;> rfl

theorem tableOfTagAux_eq_cons {β : Type*} (f : ℝ → β) (h : ℝ → Sign) (b : ℝ) (bs : List ℝ) :
    tableOfTagAux f h b bs = ((f b, h b), f (sampleAfter b bs)) :: tableTagTail f h bs := by
  cases bs <;> rfl

/-- `filterPoints` drops precisely the points `r ∈ rs` where `keep (f r) = false`. -/
theorem filterPoints_tableOfPts {α : Type*} (f : ℝ → α) (keep : α → Bool)
    {rs : List ℝ} (hsort : rs.Pairwise (· < ·))
    (hconst : ConstOff f (rs.filter fun r ↦ keep (f r))) :
    filterPoints keep (tableOfPts f rs) = tableOfPts f (rs.filter fun r ↦ keep (f r)) := by
  have haux : ∀ (bs : List ℝ) (lo : Option ℝ) (v : α),
      bs.Pairwise (· < ·) →
      (∀ b ∈ bs, Above lo b) →
      (∀ x y : ℝ, Above lo x → Above lo y →
        (∀ r ∈ bs.filter (fun r ↦ keep (f r)), ¬ (min x y ≤ r ∧ r ≤ max x y)) → f x = f y) →
      (∀ z : ℝ, Above lo z → (∀ b ∈ bs, z < b) → v = f z) →
      filterPoints keep (v, tableTail f bs) =
        match bs.filter (fun r ↦ keep (f r)) with
        | [] => (v, [])
        | r :: rs => (v, tableOfPtsAux f r rs) := by
    intro bs; induction bs with
    | nil => intro _ v _ _ _ _; simp [tableTail, filterPoints]
    | cons b bs ih =>
      intro lo v hs hlo hcl hv
      have hb_lo : Above lo b := hlo b (by simp)
      change filterPoints keep (v, tableOfPtsAux f b bs) = _
      rw [tableOfPtsAux_eq_cons]; simp only [List.filter_cons]
      by_cases hk : keep (f b) = true
      · simp only [hk, ↓reduceIte, filterPoints]
        have hcl_b : ∀ x y : ℝ, b < x → b < y →
            (∀ r ∈ bs.filter (fun r ↦ keep (f r)), ¬ (min x y ≤ r ∧ r ≤ max x y)) →
              f x = f y := fun x y hx hy hno ↦
          hcl x y
            (by cases lo with | none => trivial | some a => exact hb_lo.trans hx)
            (by cases lo with | none => trivial | some a => exact hb_lo.trans hy)
            fun r hr hmem ↦ by
              rw [List.filter_cons, ite_eq_left hk] at hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · have hm : r < min x y := lt_min hx hy; linarith [hmem.1]
              · exact hno r hr' hmem
        have hv1 : ∀ z : ℝ, b < z → (∀ c ∈ bs, z < c) → f (sampleAfter b bs) = f z := by
          intro z hbz hzbs
          rcases (show bs = [] ∨ ∃ c cs, bs = c :: cs by cases bs <;> simp)
            with hbs | ⟨c, cs, hbs⟩
          · rw [hbs] at hcl_b ⊢; exact hcl_b (b + 1) z (by linarith) hbz (by simp)
          · subst hbs
            have hbc : b < c := (List.pairwise_cons.mp hs).1 c (by simp)
            have hzc : z < c := hzbs c (by simp)
            refine hcl_b ((b + c) / 2) z (by linarith) hbz fun r hr hmem ↦ ?_
            have hrm : r ∈ c :: cs := List.mem_of_mem_filter hr
            have hcr : c ≤ r := by
              rcases List.mem_cons.mp hrm with rfl | h'
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hs.tail).1 r h').le
            have hm : max ((b + c) / 2) z < c := max_lt (by linarith) hzc
            linarith [hmem.2]
        have ht := ih (some b) (f (sampleAfter b bs))
          hs.tail (fun c hc ↦ (List.pairwise_cons.mp hs).1 c hc) hcl_b hv1
        have ht2 := congrArg Prod.snd ht
        simp only [ht2, Prod.mk.injEq, true_and]
        cases hfb : bs.filter (fun r ↦ keep (f r)) with
        | nil =>
          simp only [tableOfPtsAux]; refine congrArg (fun x ↦ (f b, x) :: _) ?_
          rcases (show bs = [] ∨ ∃ d ds, bs = d :: ds by cases bs <;> simp)
            with hbs | ⟨d, ds, hbs⟩
          · rw [hbs]; rfl
          · rw [hbs] at hs hfb hcl_b ⊢
            have hbd : b < d := (List.pairwise_cons.mp hs).1 d (by simp)
            exact hcl_b ((b + d) / 2) (b + 1) (by linarith) (by linarith) (by simp [hfb])
        | cons c cs =>
          simp only [tableOfPtsAux]; refine congrArg (fun x ↦ (f b, x) :: _) ?_
          rcases (show bs = [] ∨ ∃ d ds, bs = d :: ds by cases bs <;> simp)
            with hbs | ⟨d, ds, hbs⟩
          · rw [hbs] at hfb; simp at hfb
          · rw [hbs] at hs hfb hcl_b ⊢
            have hbd : b < d := (List.pairwise_cons.mp hs).1 d (by simp)
            have hcm : c ∈ d :: ds := List.mem_of_mem_filter (by rw [hfb]; simp)
            have hbc : b < c := (List.pairwise_cons.mp hs).1 c (by simp [hcm])
            refine hcl_b ((b + d) / 2) ((b + c) / 2) (by linarith) (by linarith)
              fun r hr hmem ↦ ?_
            have hrm : r ∈ d :: ds := List.mem_of_mem_filter hr
            have hdr : d ≤ r := by
              rcases List.mem_cons.mp hrm with rfl | h'
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hs.tail).1 r h').le
            have hcf : (c :: cs).Pairwise (· < ·) := by rw [← hfb]; exact hs.tail.filter _
            have hcr : c ≤ r := by
              rw [hfb] at hr
              rcases List.mem_cons.mp hr with rfl | h'
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hcf).1 r h').le
            have hm : max ((b + d) / 2) ((b + c) / 2) < r := max_lt (by linarith) (by linarith)
            linarith [hmem.2]
      · have hkf : keep (f b) = false := Bool.eq_false_iff.mpr hk
        simp only [hkf, Bool.false_eq_true, ↓reduceIte, filterPoints]
        have hcl_d : ∀ x y : ℝ, Above lo x → Above lo y →
            (∀ r ∈ bs.filter (fun r ↦ keep (f r)), ¬ (min x y ≤ r ∧ r ≤ max x y)) →
              f x = f y := fun x y hx hy hno ↦
          hcl x y hx hy fun r hr hmem ↦ hno r (by simpa [List.filter_cons, hkf] using hr) hmem
        have hv_d : ∀ z : ℝ, Above lo z → (∀ c ∈ bs, z < c) → v = f z := fun z hz hzbs ↦ by
          have hpick : ∃ w : ℝ, Above lo w ∧ w < b := by
            cases lo with
            | none => exact ⟨b - 1, trivial, by linarith⟩
            | some a => exact ⟨(a + b) / 2, by dsimp [Above] at hb_lo ⊢; linarith,
                by dsimp [Above] at hb_lo; linarith⟩
          obtain ⟨w, hwl, hwb⟩ := hpick
          rw [hv w hwl fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hwb
            · exact hwb.trans ((List.pairwise_cons.mp hs).1 c hc')]
          refine hcl_d w z hwl hz fun r hr hmem ↦ ?_
          have hrm : r ∈ bs := List.mem_of_mem_filter hr
          have hm : max w z < r :=
            max_lt (hwb.trans ((List.pairwise_cons.mp hs).1 r hrm)) (hzbs r hrm)
          linarith [hmem.2]
        exact ih lo v hs.tail (fun c hc ↦ hlo c (List.mem_cons_of_mem b hc)) hcl_d hv_d
  cases rs with
  | nil => simp [tableOfPts, filterPoints]
  | cons r rs =>
    have h := haux (r :: rs) none (f (r - 1)) hsort (fun _ _ ↦ trivial)
      (fun x y _ _ hno ↦ hconst x y hno)
      (fun z _ hz ↦ hconst (r - 1) z fun u hu hmem ↦ by
        have hum : u ∈ r :: rs := List.mem_of_mem_filter hu
        have hru : r ≤ u := by
          rcases List.mem_cons.mp hum with rfl | h'
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hsort).1 u h').le
        have hm : max (r - 1) z < r := max_lt (by linarith) (hz r (by simp))
        linarith [hmem.2])
    change filterPoints keep (f (r - 1), tableTail f (r :: rs)) =
      tableOfPts f ((r :: rs).filter fun u ↦ keep (f u))
    rw [h]
    cases hf : (r :: rs).filter (fun u ↦ keep (f u)) with
    | nil =>
      simp only [tableOfPts, Prod.mk.injEq, and_true]
      exact hconst (r - 1) 0 (by simp [hf])
    | cons r₀ rs₀ =>
      simp only [tableOfPts, Prod.mk.injEq, and_true]
      refine hconst (r - 1) (r₀ - 1) fun u hu hmem ↦ ?_
      rw [hf] at hu
      have hr0m : r₀ ∈ r :: rs := List.mem_of_mem_filter (by rw [hf]; simp)
      have hmin_r : r ≤ r₀ := by
        rcases List.mem_cons.mp hr0m with rfl | h'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsort).1 r₀ h').le
      have hsf : (r₀ :: rs₀).Pairwise (· < ·) := by rw [← hf]; exact hsort.filter _
      have hr0_u : r₀ ≤ u := by
        rcases List.mem_cons.mp hu with rfl | h'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsf).1 u h').le
      have hm : max (r - 1) (r₀ - 1) < r₀ := max_lt (by linarith) (by linarith)
      linarith [hmem.2]

/-- `filterTag` drops precisely the points `r ∈ rs` where `keep (f r) = false`, annotating each
kept point with `tag (f r) = hfn r` while projecting base vectors by `proj`. -/
theorem filterTag_tableOfPts {α β : Type*} (f : ℝ → α) (keep : α → Bool)
    (tag : α → Sign) (proj : α → β) (hfn : ℝ → Sign)
    {rs : List ℝ} (hsort : rs.Pairwise (· < ·))
    (hconst : ConstOff (fun y ↦ proj (f y)) (rs.filter fun r ↦ keep (f r)))
    (htag : ∀ r ∈ rs, keep (f r) = true → tag (f r) = hfn r) :
    filterTag keep tag proj (tableOfPts f rs) =
      tableOfTag (fun y ↦ proj (f y)) hfn (rs.filter fun r ↦ keep (f r)) := by
  let pf : ℝ → β := fun y ↦ proj (f y)
  have haux : ∀ (bs : List ℝ) (lo : Option ℝ) (v : α),
      bs.Pairwise (· < ·) →
      (∀ b ∈ bs, Above lo b) →
      (∀ x y : ℝ, Above lo x → Above lo y →
        (∀ r ∈ bs.filter (fun r ↦ keep (f r)), ¬ (min x y ≤ r ∧ r ≤ max x y)) → pf x = pf y) →
      (∀ z : ℝ, Above lo z → (∀ b ∈ bs, z < b) → proj v = pf z) →
      (∀ b ∈ bs, keep (f b) = true → tag (f b) = hfn b) →
      filterTag keep tag proj (v, tableTail f bs) =
        match bs.filter (fun r ↦ keep (f r)) with
        | [] => (proj v, [])
        | r :: rs => (proj v, tableOfTagAux pf hfn r rs) := by
    intro bs; induction bs with
    | nil => intro _ v _ _ _ _ _; simp [tableTail, filterTag]
    | cons b bs ih =>
      intro lo v hs hlo hcl hv htb
      have hb_lo : Above lo b := hlo b (by simp)
      change filterTag keep tag proj (v, tableOfPtsAux f b bs) = _
      rw [tableOfPtsAux_eq_cons]; simp only [List.filter_cons]
      by_cases hk : keep (f b) = true
      · simp only [hk, ↓reduceIte, filterTag, htb b (by simp) hk]
        have hcl_b : ∀ x y : ℝ, b < x → b < y →
            (∀ r ∈ bs.filter (fun r ↦ keep (f r)), ¬ (min x y ≤ r ∧ r ≤ max x y)) →
              pf x = pf y := fun x y hx hy hno ↦
          hcl x y
            (by cases lo with | none => trivial | some a => exact hb_lo.trans hx)
            (by cases lo with | none => trivial | some a => exact hb_lo.trans hy)
            fun r hr hmem ↦ by
              rw [List.filter_cons, ite_eq_left hk] at hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · have hm : r < min x y := lt_min hx hy; linarith [hmem.1]
              · exact hno r hr' hmem
        have hv1 : ∀ z : ℝ, b < z → (∀ c ∈ bs, z < c) → pf (sampleAfter b bs) = pf z := by
          intro z hbz hzbs
          rcases (show bs = [] ∨ ∃ c cs, bs = c :: cs by cases bs <;> simp)
            with hbs | ⟨c, cs, hbs⟩
          · rw [hbs] at hcl_b ⊢; exact hcl_b (b + 1) z (by linarith) hbz (by simp)
          · subst hbs
            have hbc : b < c := (List.pairwise_cons.mp hs).1 c (by simp)
            have hzc : z < c := hzbs c (by simp)
            refine hcl_b ((b + c) / 2) z (by linarith) hbz fun r hr hmem ↦ ?_
            have hrm : r ∈ c :: cs := List.mem_of_mem_filter hr
            have hcr : c ≤ r := by
              rcases List.mem_cons.mp hrm with rfl | h'
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hs.tail).1 r h').le
            have hm : max ((b + c) / 2) z < c := max_lt (by linarith) hzc
            linarith [hmem.2]
        have ht := ih (some b) (f (sampleAfter b bs))
          hs.tail (fun c hc ↦ (List.pairwise_cons.mp hs).1 c hc) hcl_b hv1
          (fun c hc hkc ↦ htb c (List.mem_cons_of_mem b hc) hkc)
        have ht2 := congrArg Prod.snd ht
        simp only [ht2, Prod.mk.injEq, true_and]
        cases hfb : bs.filter (fun r ↦ keep (f r)) with
        | nil =>
          simp only [tableOfTagAux]; refine congrArg (fun x ↦ ((pf b, hfn b), x) :: _) ?_
          rcases (show bs = [] ∨ ∃ d ds, bs = d :: ds by cases bs <;> simp)
            with hbs | ⟨d, ds, hbs⟩
          · rw [hbs]; rfl
          · rw [hbs] at hs hfb hcl_b ⊢
            have hbd : b < d := (List.pairwise_cons.mp hs).1 d (by simp)
            exact hcl_b ((b + d) / 2) (b + 1) (by linarith) (by linarith) (by simp [hfb])
        | cons c cs =>
          simp only [tableOfTagAux]; refine congrArg (fun x ↦ ((pf b, hfn b), x) :: _) ?_
          rcases (show bs = [] ∨ ∃ d ds, bs = d :: ds by cases bs <;> simp)
            with hbs | ⟨d, ds, hbs⟩
          · rw [hbs] at hfb; simp at hfb
          · rw [hbs] at hs hfb hcl_b ⊢
            have hbd : b < d := (List.pairwise_cons.mp hs).1 d (by simp)
            have hcm : c ∈ d :: ds := List.mem_of_mem_filter (by rw [hfb]; simp)
            have hbc : b < c := (List.pairwise_cons.mp hs).1 c (by simp [hcm])
            refine hcl_b ((b + d) / 2) ((b + c) / 2) (by linarith) (by linarith)
              fun r hr hmem ↦ ?_
            have hrm : r ∈ d :: ds := List.mem_of_mem_filter hr
            have hdr : d ≤ r := by
              rcases List.mem_cons.mp hrm with rfl | h'
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hs.tail).1 r h').le
            have hcf : (c :: cs).Pairwise (· < ·) := by rw [← hfb]; exact hs.tail.filter _
            have hcr : c ≤ r := by
              rw [hfb] at hr
              rcases List.mem_cons.mp hr with rfl | h'
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hcf).1 r h').le
            have hm : max ((b + d) / 2) ((b + c) / 2) < r := max_lt (by linarith) (by linarith)
            linarith [hmem.2]
      · have hkf : keep (f b) = false := Bool.eq_false_iff.mpr hk
        simp only [hkf, Bool.false_eq_true, ↓reduceIte, filterTag]
        have hcl_d : ∀ x y : ℝ, Above lo x → Above lo y →
            (∀ r ∈ bs.filter (fun r ↦ keep (f r)), ¬ (min x y ≤ r ∧ r ≤ max x y)) →
              pf x = pf y := fun x y hx hy hno ↦
          hcl x y hx hy fun r hr hmem ↦ hno r (by simpa [List.filter_cons, hkf] using hr) hmem
        have hv_d : ∀ z : ℝ, Above lo z → (∀ c ∈ bs, z < c) → proj v = pf z := fun z hz hzbs ↦ by
          have hpick : ∃ w : ℝ, Above lo w ∧ w < b := by
            cases lo with
            | none => exact ⟨b - 1, trivial, by linarith⟩
            | some a => exact ⟨(a + b) / 2, by dsimp [Above] at hb_lo ⊢; linarith,
                by dsimp [Above] at hb_lo; linarith⟩
          obtain ⟨w, hwl, hwb⟩ := hpick
          rw [hv w hwl fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hwb
            · exact hwb.trans ((List.pairwise_cons.mp hs).1 c hc')]
          refine hcl_d w z hwl hz fun r hr hmem ↦ ?_
          have hrm : r ∈ bs := List.mem_of_mem_filter hr
          have hm : max w z < r :=
            max_lt (hwb.trans ((List.pairwise_cons.mp hs).1 r hrm)) (hzbs r hrm)
          linarith [hmem.2]
        exact ih lo v hs.tail (fun c hc ↦ hlo c (List.mem_cons_of_mem b hc)) hcl_d hv_d
          (fun c hc hkc ↦ htb c (List.mem_cons_of_mem b hc) hkc)
  cases rs with
  | nil => simp [tableOfPts, tableOfTag, filterTag]
  | cons r rs =>
    have h := haux (r :: rs) none (f (r - 1)) hsort (fun _ _ ↦ trivial)
      (fun x y _ _ hno ↦ hconst x y hno)
      (fun z _ hz ↦ hconst (r - 1) z fun u hu hmem ↦ by
        have hum : u ∈ r :: rs := List.mem_of_mem_filter hu
        have hru : r ≤ u := by
          rcases List.mem_cons.mp hum with rfl | h'
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hsort).1 u h').le
        have hm : max (r - 1) z < r := max_lt (by linarith) (hz r (by simp))
        linarith [hmem.2])
      htag
    change filterTag keep tag proj (f (r - 1), tableTail f (r :: rs)) =
      tableOfTag pf hfn ((r :: rs).filter fun u ↦ keep (f u))
    rw [h]
    cases hf : (r :: rs).filter (fun u ↦ keep (f u)) with
    | nil =>
      simp only [tableOfTag, Prod.mk.injEq, and_true]
      exact hconst (r - 1) 0 (by simp [hf])
    | cons r₀ rs₀ =>
      simp only [tableOfTag, Prod.mk.injEq, and_true]
      refine hconst (r - 1) (r₀ - 1) fun u hu hmem ↦ ?_
      rw [hf] at hu
      have hr0m : r₀ ∈ r :: rs := List.mem_of_mem_filter (by rw [hf]; simp)
      have hmin_r : r ≤ r₀ := by
        rcases List.mem_cons.mp hr0m with rfl | h'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsort).1 r₀ h').le
      have hsf : (r₀ :: rs₀).Pairwise (· < ·) := by rw [← hf]; exact hsort.filter _
      have hr0_u : r₀ ≤ u := by
        rcases List.mem_cons.mp hu with rfl | h'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsf).1 u h').le
      have hm : max (r - 1) (r₀ - 1) < r₀ := max_lt (by linarith) (by linarith)
      linarith [hmem.2]

/-- Pseudo-remainder of `p` divided by `q` over any commutative ring `R`, with fixed
exponent `k` (so `q.lc^k * p = s * q + premAux q k p` at every root of `q`). -/
noncomputable def premAux {R : Type*} [CommRing R] (q : R[X]) : ℕ → R[X] → R[X]
  | 0, p => p
  | k + 1, p =>
    if p.natDegree < q.natDegree then C q.leadingCoeff * premAux q k p
    else premAux q k (C q.leadingCoeff * p -
      monomial (p.natDegree - q.natDegree) p.leadingCoeff * q)

/-- Polynomial pseudo-remainder for Euclidean-like elimination. -/
noncomputable def pseudoRem {R : Type*} [CommRing R] (p q : R[X]) : R[X] :=
  premAux q (p.natDegree + 1) p

theorem natDegree_premAux_lt {R : Type*} [CommRing R] {q : R[X]} (hq : 1 ≤ q.natDegree) :
    ∀ (k : ℕ) (p : R[X]), p.natDegree < q.natDegree + k → (premAux q k p).natDegree < q.natDegree
  | 0, p, hp => by simpa [premAux] using hp
  | k + 1, p, hp => by
    unfold premAux
    by_cases hlt : p.natDegree < q.natDegree
    · rw [ite_eq_left hlt]
      exact (natDegree_C_mul_le _ _).trans_lt (natDegree_premAux_lt hq k p (by omega))
    · rw [ite_eq_right hlt]
      push Not at hlt
      set p' := C q.leadingCoeff * p - monomial (p.natDegree - q.natDegree) p.leadingCoeff * q
      have hp'_deg : p'.natDegree < p.natDegree := by
        have hpos : 0 < p.natDegree := by omega
        have hle : p'.natDegree ≤ p.natDegree := by
          refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
          refine (natDegree_mul_le).trans ?_
          have h1 : (monomial (p.natDegree - q.natDegree) p.leadingCoeff).natDegree ≤
              p.natDegree - q.natDegree := natDegree_monomial_le _
          omega
        have hcoeff0 : p'.coeff p.natDegree = 0 := by
          simp only [p', coeff_sub, coeff_C_mul, ← C_mul_X_pow_eq_monomial, mul_assoc,
            coeff_X_pow_mul']
          have hle_q : p.natDegree - q.natDegree ≤ p.natDegree := Nat.sub_le _ _
          rw [ite_eq_left hle_q, show p.natDegree - (p.natDegree - q.natDegree) = q.natDegree
            by omega, coeff_natDegree, coeff_natDegree]
          ring
        exact lt_of_le_of_ne hle fun heq ↦ by
          have hp'_ne : p' ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at heq; omega
          exact leadingCoeff_ne_zero.mpr hp'_ne (by rw [leadingCoeff, heq, hcoeff0])
      exact natDegree_premAux_lt hq k p' (by omega)

theorem natDegree_pseudoRem_lt {R : Type*} [CommRing R] (p : R[X]) {q : R[X]}
    (hq : 1 ≤ q.natDegree) : (pseudoRem p q).natDegree < q.natDegree :=
  natDegree_premAux_lt hq (p.natDegree + 1) p (by omega)

theorem eval_premAux_of_root {R : Type*} [CommRing R] (φ : R →+* ℝ) (q : R[X]) {y : ℝ}
    (hy : (q.map φ).eval y = 0) :
    ∀ (k : ℕ) (p : R[X]),
      ((premAux q k p).map φ).eval y = (φ q.leadingCoeff) ^ k * (p.map φ).eval y
  | 0, p => by simp [premAux]
  | k + 1, p => by
    unfold premAux
    by_cases hlt : p.natDegree < q.natDegree
    · rw [ite_eq_left hlt, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C,
        eval_premAux_of_root φ q hy k p, pow_succ', mul_assoc]
    · rw [ite_eq_right hlt, eval_premAux_of_root φ q hy k]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        eval_sub, eval_mul, eval_C, hy, mul_zero, sub_zero, pow_succ']
      ring

theorem eval_pseudoRem_of_root {R : Type*} [CommRing R] (φ : R →+* ℝ) (p q : R[X]) {y : ℝ}
    (hy : (q.map φ).eval y = 0) :
    ((pseudoRem p q).map φ).eval y = (φ q.leadingCoeff) ^ (p.natDegree + 1) * (p.map φ).eval y :=
  eval_premAux_of_root φ q hy (p.natDegree + 1) p

/-- Truncate a polynomial `q : R[X]` to terms of degree `≤ k`. -/
noncomputable def truncAt {R : Type*} [CommRing R] (q : R[X]) (k : ℕ) : R[X] :=
  (q.support.filter (· ≤ k)).sum fun i ↦ monomial i (q.coeff i)

theorem coeff_truncAt {R : Type*} [CommRing R] (q : R[X]) (k i : ℕ) :
    (truncAt q k).coeff i = if i ≤ k then q.coeff i else 0 := by
  unfold truncAt; rw [finsetSum_coeff]
  by_cases hik : i ≤ k
  · rw [ite_eq_left hik]
    by_cases hi : i ∈ q.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [coeff_monomial, hji]
      · intro h; exact absurd (mem_filter.mpr ⟨hi, hik⟩) h
    · rw [notMem_support_iff.mp hi]
      exact Finset.sum_eq_zero fun j hj ↦ by
        simp [coeff_monomial, show j ≠ i from fun h ↦ hi (h ▸ (mem_filter.mp hj).1)]
  · rw [ite_eq_right hik]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjk : j ≤ k := (mem_filter.mp hj).2
      simp [coeff_monomial, show j ≠ i by omega]

theorem natDegree_truncAt_le {R : Type*} [CommRing R] (q : R[X]) (k : ℕ) :
    (truncAt q k).natDegree ≤ k := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rw [coeff_truncAt, ite_eq_right (by omega)]

theorem map_truncAt_eq {R : Type*} [CommRing R] (φ : R →+* ℝ) (q : R[X]) (k : ℕ)
    (hhi : ∀ i, k < i → φ (q.coeff i) = 0) :
    (truncAt q k).map φ = q.map φ := by
  ext i; rw [coeff_map, coeff_map, coeff_truncAt]
  by_cases hik : i ≤ k
  · simp [hik]
  · rw [ite_eq_right hik, map_zero, hhi i (by omega)]

theorem leadingCoeff_truncAt_eq {R : Type*} [CommRing R] {q : R[X]} {k : ℕ}
    (hk : q.coeff k ≠ 0) :
    (truncAt q k).natDegree = k ∧ (truncAt q k).leadingCoeff = q.coeff k := by
  have hck : (truncAt q k).coeff k = q.coeff k := by rw [coeff_truncAt, ite_eq_left le_rfl]
  have hne : truncAt q k ≠ 0 := fun h0 ↦ hk (by rw [← hck, h0, coeff_zero])
  have hdeg : (truncAt q k).natDegree = k :=
    le_antisymm (natDegree_truncAt_le q k) (le_natDegree_of_ne_zero (by rwa [hck]))
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hck]⟩

/-- Left boundary sign of `p : ℝ[X]` at `lo : Option ℝ` (`-∞` when `none`). -/
noncomputable def leftSign (p : ℝ[X]) : Option ℝ → Sign
  | some a => signOf (p.eval a)
  | none => (signOf p.leadingCoeff).mul (signOf ((-1 : ℝ) ^ p.natDegree))

/-- Right boundary sign of `p : ℝ[X]` at `hi : Option ℝ` (`+∞` when `none`). -/
noncomputable def rightSign (p : ℝ[X]) : Option ℝ → Sign
  | some b => signOf (p.eval b)
  | none => signOf p.leadingCoeff

/-- Sign-table monotonicity dichotomy on an open interval `(lo, hi)` where `p'` has no roots. -/
theorem poly_ivl_sign_dichotomy {p : ℝ[X]} (hp : p ≠ 0) {lo hi : Option ℝ}
    (hord : ∀ a b, lo = some a → hi = some b → a < b)
    (hnoderiv : ∀ y, Above lo y → Below hi y → p.derivative.eval y ≠ 0) :
    let sL := leftSign p lo
    let sR := rightSign p hi
    (sL ≠ .zero ∧ sR ≠ .zero ∧ sL ≠ sR →
      ∃ c : ℝ, Above lo c ∧ Below hi c ∧ p.eval c = 0 ∧
        (∀ y, Above lo y → y < c → signOf (p.eval y) = sL) ∧
        (∀ y, c < y → Below hi y → signOf (p.eval y) = sR)) ∧
    (¬ (sL ≠ .zero ∧ sR ≠ .zero ∧ sL ≠ sR) →
      (∀ y, Above lo y → Below hi y → p.eval y ≠ 0) ∧
      (∀ y, Above lo y → Below hi y → signOf (p.eval y) = if sL = .zero then sR else sL)) := by
  intro sL sR
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hdeg0 : p.natDegree = 0 →
      (∀ y, p.eval y = p.leadingCoeff) ∧ sL = signOf p.leadingCoeff ∧ sR = signOf p.leadingCoeff :=
    fun hd ↦ by
      have hev : ∀ y, p.eval y = p.leadingCoeff := fun y ↦ by
        have hpc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
        rw [hpc, eval_C, leadingCoeff_C]
      refine ⟨hev, ?_, ?_⟩
      · cases lo with
        | none =>
          dsimp [sL, leftSign]; rw [hd, pow_zero, signOf_one]
          cases signOf p.leadingCoeff <;> rfl
        | some a => dsimp [sL, leftSign]; rw [hev a]
      · cases hi with
        | none => dsimp [sR, rightSign]
        | some b => dsimp [sR, rightSign]; rw [hev b]
  by_cases hd : p.natDegree = 0
  · obtain ⟨hev, hsL, hsR⟩ := hdeg0 hd
    refine ⟨fun ⟨_, _, hne⟩ ↦ absurd (hsL.trans hsR.symm) hne, fun _ ↦ ⟨?_, ?_⟩⟩
    · intro y _ _; rw [hev y]; exact hlc
    · intro y _ _
      rw [hev y, hsL, hsR]
      simp [signOf_eq_zero_iff.not.mpr hlc]
  · -- `p.natDegree ≥ 1`: `p'` is constant nonzero sign on `(lo, hi)`, so `p` is strictly monotone!
    have hderiv_sign : (∀ y, Above lo y → Below hi y → 0 < p.derivative.eval y) ∨
        (∀ y, Above lo y → Below hi y → p.derivative.eval y < 0) := by
      have hmid : ∃ y₀ : ℝ, Above lo y₀ ∧ Below hi y₀ := by
        cases lo with
        | none =>
          cases hi with
          | none => exact ⟨0, trivial, trivial⟩
          | some b => exact ⟨b - 1, trivial, by dsimp [Below]; linarith⟩
        | some a =>
          cases hi with
          | none => exact ⟨a + 1, by dsimp [Above]; linarith, trivial⟩
          | some b =>
            have hab := hord a b rfl rfl
            exact ⟨(a + b) / 2, by dsimp [Above]; linarith, by dsimp [Below]; linarith⟩
      obtain ⟨y₀, hy₀l, hy₀h⟩ := hmid
      have hne0 : p.derivative.eval y₀ ≠ 0 := hnoderiv y₀ hy₀l hy₀h
      have hsame : ∀ y, Above lo y → Below hi y →
          signOf (p.derivative.eval y) = signOf (p.derivative.eval y₀) := fun y hyl hyh ↦
        signOf_poly_eq_of_no_root fun z hz ↦ hnoderiv z
          (by cases lo with | none => trivial | some a => exact (lt_min hyl hy₀l).trans_le hz.1)
          (by cases hi with | none => trivial | some b => exact hz.2.trans_lt (max_lt hyh hy₀h))
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · right; intro y hyl hyh
        exact signOf_eq_neg_iff.mp ((hsame y hyl hyh).trans (signOf_eq_neg_iff.mpr hneg))
      · left; intro y hyl hyh
        exact signOf_eq_pos_iff.mp ((hsame y hyl hyh).trans (signOf_eq_pos_iff.mpr hpos))
    have hmono_pair : ∀ a b : ℝ, a < b →
        (∀ z, a < z → z < b → Above lo z ∧ Below hi z) →
        (∀ y, Above lo y → Below hi y → 0 < p.derivative.eval y) →
        StrictMonoOn (fun y : ℝ ↦ p.eval y) (Set.Icc a b) := fun a b _ hin hp' ↦
      strictMonoOn_of_deriv_pos (convex_Icc a b) (p.continuous_eval₂ (RingHom.id ℝ)).continuousOn
        fun z hz ↦ by
          rw [interior_Icc] at hz
          rw [(Polynomial.hasDerivAt p z).deriv]
          exact hp' z (hin z hz.1 hz.2).1 (hin z hz.1 hz.2).2
    have hanti_pair : ∀ a b : ℝ, a < b →
        (∀ z, a < z → z < b → Above lo z ∧ Below hi z) →
        (∀ y, Above lo y → Below hi y → p.derivative.eval y < 0) →
        StrictAntiOn (fun y : ℝ ↦ p.eval y) (Set.Icc a b) := fun a b _ hin hp' ↦
      strictAntiOn_of_deriv_neg (convex_Icc a b) (p.continuous_eval₂ (RingHom.id ℝ)).continuousOn
        fun z hz ↦ by
          rw [interior_Icc] at hz
          rw [(Polynomial.hasDerivAt p z).deriv]
          exact hp' z (hin z hz.1 hz.2).1 (hin z hz.1 hz.2).2
    -- Any two points `a < b` in the closed interval give `p.eval a ≠ p.eval b`!
    have hstrict_lt : ∀ a b : ℝ, a < b →
        (∀ z, a < z → z < b → Above lo z ∧ Below hi z) →
        ((∀ y, Above lo y → Below hi y → 0 < p.derivative.eval y) → p.eval a < p.eval b) ∧
        ((∀ y, Above lo y → Below hi y → p.derivative.eval y < 0) → p.eval b < p.eval a) :=
      fun a b hab hin ↦
        ⟨fun hp' ↦ hmono_pair a b hab hin hp' ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab,
         fun hp' ↦ hanti_pair a b hab hin hp' ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab⟩
    -- Helper: strict sign bound from left/right endpoint (handles `none` via `eventually_at*`).
    have hleft_cmp : ∀ y : ℝ, Above lo y → Below hi y →
        (sL = .pos → ∃ a < y, 0 < p.eval a ∧ ∀ z, a < z → z < y → Above lo z ∧ Below hi z) ∧
        (sL = .neg → ∃ a < y, p.eval a < 0 ∧ ∀ z, a < z → z < y → Above lo z ∧ Below hi z) ∧
        (sL = .zero → ∃ a < y, p.eval a = 0 ∧ ∀ z, a < z → z < y → Above lo z ∧ Below hi z) := by
      intro y hyl hyh
      cases lo with
      | some a =>
        have hin : ∀ z, a < z → z < y → Above (some a) z ∧ Below hi z := fun z haz hzy ↦
          ⟨haz, by cases hi with | none => trivial | some b => exact hzy.trans hyh⟩
        exact ⟨fun h ↦ ⟨a, hyl, signOf_eq_pos_iff.mp h, hin⟩,
          fun h ↦ ⟨a, hyl, signOf_eq_neg_iff.mp h, hin⟩,
          fun h ↦ ⟨a, hyl, signOf_eq_zero_iff.mp h, hin⟩⟩
      | none =>
        obtain ⟨R, hR⟩ := eventually_atBot_signOf hp
        have hne : sL ≠ .zero := by
          intro h0
          have hs_eq : sL = (signOf p.leadingCoeff).mul (signOf ((-1 : ℝ) ^ p.natDegree)) := rfl
          rw [hs_eq] at h0
          have h1 : signOf p.leadingCoeff ≠ .zero := signOf_eq_zero_iff.not.mpr hlc
          have h2 : signOf ((-1 : ℝ) ^ p.natDegree) ≠ .zero :=
            signOf_eq_zero_iff.not.mpr (pow_ne_zero _ (by norm_num))
          cases h1' : signOf p.leadingCoeff <;> cases h2' : signOf ((-1 : ℝ) ^ p.natDegree) <;>
            simp_all [Sign.mul, Sign.negate]
        set a := min R (y - 1)
        have hay : a < y := (min_le_right _ _).trans_lt (by linarith)
        have hsign : signOf (p.eval a) = sL := hR a (min_le_left _ _)
        have hin : ∀ z, a < z → z < y → Above none z ∧ Below hi z := fun z _ hzy ↦
          ⟨trivial, by cases hi with | none => trivial | some b => exact hzy.trans hyh⟩
        exact ⟨fun h ↦ ⟨a, hay, signOf_eq_pos_iff.mp (hsign.trans h), hin⟩,
          fun h ↦ ⟨a, hay, signOf_eq_neg_iff.mp (hsign.trans h), hin⟩,
          fun h ↦ absurd h hne⟩
    have hright_cmp : ∀ y : ℝ, Above lo y → Below hi y →
        (sR = .pos → ∃ b, y < b ∧ 0 < p.eval b ∧ ∀ z, y < z → z < b → Above lo z ∧ Below hi z) ∧
        (sR = .neg → ∃ b, y < b ∧ p.eval b < 0 ∧ ∀ z, y < z → z < b → Above lo z ∧ Below hi z) ∧
        (sR = .zero → ∃ b, y < b ∧ p.eval b = 0 ∧
          ∀ z, y < z → z < b → Above lo z ∧ Below hi z) := by
      intro y hyl hyh
      cases hi with
      | some b =>
        have hin : ∀ z, y < z → z < b → Above lo z ∧ Below (some b) z := fun z hyz hzb ↦
          ⟨by cases lo with | none => trivial | some a => exact hyl.trans hyz, hzb⟩
        exact ⟨fun h ↦ ⟨b, hyh, signOf_eq_pos_iff.mp h, hin⟩,
          fun h ↦ ⟨b, hyh, signOf_eq_neg_iff.mp h, hin⟩,
          fun h ↦ ⟨b, hyh, signOf_eq_zero_iff.mp h, hin⟩⟩
      | none =>
        obtain ⟨R, hR⟩ := eventually_atTop_signOf hp
        have hne : sR ≠ .zero := signOf_eq_zero_iff.not.mpr hlc
        set b := max R (y + 1)
        have hyb : y < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hsign : signOf (p.eval b) = sR := hR b (le_max_left _ _)
        have hin : ∀ z, y < z → z < b → Above lo z ∧ Below none z := fun z hyz _ ↦
          ⟨by cases lo with | none => trivial | some a => exact hyl.trans hyz, trivial⟩
        exact ⟨fun h ↦ ⟨b, hyb, signOf_eq_pos_iff.mp (hsign.trans h), hin⟩,
          fun h ↦ ⟨b, hyb, signOf_eq_neg_iff.mp (hsign.trans h), hin⟩,
          fun h ↦ absurd h hne⟩
    -- Get `a, b` globally once with exact endpoints.
    have hends : ∃ a b : ℝ, a < b ∧
        (∀ z, a < z → z < b → Above lo z ∧ Below hi z) ∧
        (match lo with | some a' => a = a' | none => Above lo a) ∧
        (match hi with | some b' => b = b' | none => Below hi b) ∧
        signOf (p.eval a) = sL ∧ signOf (p.eval b) = sR := by
      obtain ⟨RL, hRL⟩ := eventually_atBot_signOf hp
      obtain ⟨RR, hRR⟩ := eventually_atTop_signOf hp
      cases lo with
      | some a =>
        cases hi with
        | some b =>
          have hab := hord a b rfl rfl
          exact ⟨a, b, hab, fun z haz hzb ↦ ⟨haz, hzb⟩, rfl, rfl, rfl, rfl⟩
        | none =>
          set b := max RR (a + 1)
          exact ⟨a, b, lt_of_lt_of_le (by linarith) (le_max_right _ _),
            fun z haz _ ↦ ⟨haz, trivial⟩, rfl, trivial, rfl, hRR b (le_max_left _ _)⟩
      | none =>
        cases hi with
        | some b =>
          set a := min RL (b - 1)
          exact ⟨a, b, (min_le_right _ _).trans_lt (by linarith),
            fun z _ hzb ↦ ⟨trivial, hzb⟩, trivial, rfl, hRL a (min_le_left _ _), rfl⟩
        | none =>
          set a := min RL 0
          set b := max RR (a + 1)
          exact ⟨a, b, lt_of_lt_of_le (by linarith) (le_max_right _ _),
            fun _ _ _ ↦ ⟨trivial, trivial⟩, trivial, trivial,
            hRL a (min_le_left _ _), hRR b (le_max_left _ _)⟩
    -- Helper: when `lo = none`, any `y` lies right of some `a ≤ y - 1` with `signOf (p a) = sL`.
    have hsign_between : ∀ y : ℝ, Above lo y → Below hi y →
        (∀ h : sL = .pos, ∀ h' : sR = .pos, 0 < p.eval y) ∧
        (∀ h : sL = .neg, ∀ h' : sR = .neg, p.eval y < 0) ∧
        (∀ h : sL = .zero, (sR = .pos → 0 < p.eval y) ∧ (sR = .neg → p.eval y < 0)) ∧
        (∀ h : sR = .zero, (sL = .pos → 0 < p.eval y) ∧ (sL = .neg → p.eval y < 0)) := by
      intro y hyl hyh
      have hpair : ∀ a b : ℝ, a < y → y < b →
          (∀ z, a < z → z < y → Above lo z ∧ Below hi z) →
          (∀ z, y < z → z < b → Above lo z ∧ Below hi z) →
          ((0 < p.eval a ∧ 0 < p.eval b) → 0 < p.eval y) ∧
          ((p.eval a < 0 ∧ p.eval b < 0) → p.eval y < 0) ∧
          ((p.eval a = 0 ∧ 0 < p.eval b) → 0 < p.eval y) ∧
          ((p.eval a = 0 ∧ p.eval b < 0) → p.eval y < 0) ∧
          ((0 < p.eval a ∧ p.eval b = 0) → 0 < p.eval y) ∧
          ((p.eval a < 0 ∧ p.eval b = 0) → p.eval y < 0) :=
        fun a b hay hyb hia hib ↦ by
          rcases hderiv_sign with hp' | hp'
          · have h1 := (hstrict_lt a y hay hia).1 hp'
            have h2 := (hstrict_lt y b hyb hib).1 hp'
            exact ⟨fun ⟨ha, _⟩ ↦ ha.trans h1, fun ⟨_, hb⟩ ↦ h2.trans hb,
              fun ⟨ha, _⟩ ↦ by linarith, fun ⟨_, hb⟩ ↦ by linarith,
              fun ⟨ha, _⟩ ↦ by linarith, fun ⟨_, hb⟩ ↦ by linarith⟩
          · have h1 := (hstrict_lt a y hay hia).2 hp'
            have h2 := (hstrict_lt y b hyb hib).2 hp'
            exact ⟨fun ⟨_, hb⟩ ↦ hb.trans h2, fun ⟨ha, _⟩ ↦ h1.trans ha,
              fun ⟨_, hb⟩ ↦ by linarith, fun ⟨ha, _⟩ ↦ by linarith,
              fun ⟨_, hb⟩ ↦ by linarith, fun ⟨ha, _⟩ ↦ by linarith⟩
      refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h0 ↦ ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩,
        fun h0 ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩⟩
      · obtain ⟨a, hay, ha, hia⟩ := (hleft_cmp y hyl hyh).1 h1
        obtain ⟨b, hyb, hb, hib⟩ := (hright_cmp y hyl hyh).1 h2
        exact (hpair a b hay hyb hia hib).1 ⟨ha, hb⟩
      · obtain ⟨a, hay, ha, hia⟩ := (hleft_cmp y hyl hyh).2.1 h1
        obtain ⟨b, hyb, hb, hib⟩ := (hright_cmp y hyl hyh).2.1 h2
        exact (hpair a b hay hyb hia hib).2.1 ⟨ha, hb⟩
      · obtain ⟨a, hay, ha, hia⟩ := (hleft_cmp y hyl hyh).2.2 h0
        obtain ⟨b, hyb, hb, hib⟩ := (hright_cmp y hyl hyh).1 h2
        exact (hpair a b hay hyb hia hib).2.2.1 ⟨ha, hb⟩
      · obtain ⟨a, hay, ha, hia⟩ := (hleft_cmp y hyl hyh).2.2 h0
        obtain ⟨b, hyb, hb, hib⟩ := (hright_cmp y hyl hyh).2.1 h2
        exact (hpair a b hay hyb hia hib).2.2.2.1 ⟨ha, hb⟩
      · obtain ⟨a, hay, ha, hia⟩ := (hleft_cmp y hyl hyh).1 h1
        obtain ⟨b, hyb, hb, hib⟩ := (hright_cmp y hyl hyh).2.2 h0
        exact (hpair a b hay hyb hia hib).2.2.2.2.1 ⟨ha, hb⟩
      · obtain ⟨a, hay, ha, hia⟩ := (hleft_cmp y hyl hyh).2.1 h1
        obtain ⟨b, hyb, hb, hib⟩ := (hright_cmp y hyl hyh).2.2 h0
        exact (hpair a b hay hyb hia hib).2.2.2.2.2 ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨hL0, hR0, hne⟩
      obtain ⟨a, b, hab, hin, ha_end, hb_end, hsign_a, hsign_b⟩ := hends
      have hcont := (p.continuous_eval₂ (RingHom.id ℝ)).continuousOn (s := Set.Icc a b)
      have hroot : ∃ c : ℝ, a < c ∧ c < b ∧ p.eval c = 0 := by
        cases hL : sL with
        | zero => exact absurd hL hL0
        | pos =>
          cases hR : sR with
          | zero => exact absurd hR hR0
          | pos => exact absurd (hL.trans hR.symm) hne
          | neg =>
            have ha := signOf_eq_pos_iff.mp (hsign_a.trans hL)
            have hb := signOf_eq_neg_iff.mp (hsign_b.trans hR)
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
            exact ⟨c, lt_of_le_of_ne hc.1
              (fun h ↦ by rw [← h] at hc0; exact ne_of_gt ha hc0),
              lt_of_le_of_ne hc.2
                (fun h ↦ by rw [h] at hc0; exact ne_of_lt hb hc0), hc0⟩
        | neg =>
          cases hR : sR with
          | zero => exact absurd hR hR0
          | neg => exact absurd (hL.trans hR.symm) hne
          | pos =>
            have ha := signOf_eq_neg_iff.mp (hsign_a.trans hL)
            have hb := signOf_eq_pos_iff.mp (hsign_b.trans hR)
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
            exact ⟨c, lt_of_le_of_ne hc.1
              (fun h ↦ by rw [← h] at hc0; exact ne_of_lt ha hc0),
              lt_of_le_of_ne hc.2
                (fun h ↦ by rw [h] at hc0; exact ne_of_gt hb hc0), hc0⟩
      obtain ⟨c, hac, hcb, hc0⟩ := hroot
      have hc_ab : Above lo c ∧ Below hi c := hin c hac hcb
      refine ⟨c, hc_ab.1, hc_ab.2, hc0, ?_, ?_⟩
      · intro y hyl hyc
        have hyh : Below hi y := by
          cases hi with | none => trivial | some b' => exact hyc.trans hc_ab.2
        have hlt_a : ∃ a' < y, signOf (p.eval a') = sL ∧
            ∀ z, a' < z → z < c → Above lo z ∧ Below hi z := by
          cases hL : sL with
          | zero => exact absurd hL hL0
          | pos =>
            obtain ⟨a', hay', ha', hia'⟩ := (hleft_cmp y hyl hyh).1 hL
            exact ⟨a', hay', signOf_eq_pos_iff.mpr ha', fun z haz hzc ↦
              ⟨by cases lo with
                  | none => trivial
                  | some a0 =>
                    have : a0 < y := hyl
                    by_cases hzy : z < y
                    · exact (hia' z haz hzy).1
                    · exact hyl.trans_le (le_of_not_gt hzy),
               by cases hi with | none => trivial | some b0 => exact hzc.trans hc_ab.2⟩⟩
          | neg =>
            obtain ⟨a', hay', ha', hia'⟩ := (hleft_cmp y hyl hyh).2.1 hL
            exact ⟨a', hay', signOf_eq_neg_iff.mpr ha', fun z haz hzc ↦
              ⟨by cases lo with
                  | none => trivial
                  | some a0 =>
                    by_cases hzy : z < y
                    · exact (hia' z haz hzy).1
                    · exact hyl.trans_le (le_of_not_gt hzy),
               by cases hi with | none => trivial | some b0 => exact hzc.trans hc_ab.2⟩⟩
        obtain ⟨a', hay', hpa', hin'⟩ := hlt_a
        have hin1 : ∀ z, a' < z → z < y → Above lo z ∧ Below hi z :=
          fun z h1 h2 ↦ hin' z h1 (h2.trans hyc)
        have hin2 : ∀ z, y < z → z < c → Above lo z ∧ Below hi z :=
          fun z h1 h2 ↦ hin' z (hay'.trans h1) h2
        rcases hderiv_sign with hp' | hp'
        · have h1 := (hstrict_lt a' y hay' hin1).1 hp'
          have h2 := (hstrict_lt y c hyc hin2).1 hp'
          have : p.eval y < 0 := by linarith
          have ha_neg : p.eval a' < 0 := h1.trans this
          rw [signOf_eq_neg_iff.mpr this, ← hpa', signOf_eq_neg_iff.mpr ha_neg]
        · have h1 := (hstrict_lt a' y hay' hin1).2 hp'
          have h2 := (hstrict_lt y c hyc hin2).2 hp'
          have : 0 < p.eval y := by linarith
          have ha_pos : 0 < p.eval a' := this.trans h1
          rw [signOf_eq_pos_iff.mpr this, ← hpa', signOf_eq_pos_iff.mpr ha_pos]
      · intro y hcy hyh
        have hyl : Above lo y := by
          cases lo with | none => trivial | some a' => exact hc_ab.1.trans hcy
        have hgt_b : ∃ b', y < b' ∧ signOf (p.eval b') = sR ∧
            ∀ z, c < z → z < b' → Above lo z ∧ Below hi z := by
          cases hR : sR with
          | zero => exact absurd hR hR0
          | pos =>
            obtain ⟨b', hyb', hb', hib'⟩ := (hright_cmp y hyl hyh).1 hR
            exact ⟨b', hyb', signOf_eq_pos_iff.mpr hb', fun z hcz hzb ↦
              ⟨by cases lo with | none => trivial | some a0 => exact hc_ab.1.trans hcz,
               by cases hi with
                  | none => trivial
                  | some b0 =>
                    by_cases hzy : y < z
                    · exact (hib' z hzy hzb).2
                    · exact (le_of_not_gt hzy).trans_lt hyh⟩⟩
          | neg =>
            obtain ⟨b', hyb', hb', hib'⟩ := (hright_cmp y hyl hyh).2.1 hR
            exact ⟨b', hyb', signOf_eq_neg_iff.mpr hb', fun z hcz hzb ↦
              ⟨by cases lo with | none => trivial | some a0 => exact hc_ab.1.trans hcz,
               by cases hi with
                  | none => trivial
                  | some b0 =>
                    by_cases hzy : y < z
                    · exact (hib' z hzy hzb).2
                    · exact (le_of_not_gt hzy).trans_lt hyh⟩⟩
        obtain ⟨b', hyb', hpb', hin'⟩ := hgt_b
        have hin1 : ∀ z, c < z → z < y → Above lo z ∧ Below hi z :=
          fun z h1 h2 ↦ hin' z h1 (h2.trans hyb')
        have hin2 : ∀ z, y < z → z < b' → Above lo z ∧ Below hi z :=
          fun z h1 h2 ↦ hin' z (hcy.trans h1) h2
        rcases hderiv_sign with hp' | hp'
        · have h1 := (hstrict_lt c y hcy hin1).1 hp'
          have h2 := (hstrict_lt y b' hyb' hin2).1 hp'
          have : 0 < p.eval y := by linarith
          have hb_pos : 0 < p.eval b' := this.trans h2
          rw [signOf_eq_pos_iff.mpr this, ← hpb', signOf_eq_pos_iff.mpr hb_pos]
        · have h1 := (hstrict_lt c y hcy hin1).2 hp'
          have h2 := (hstrict_lt y b' hyb' hin2).2 hp'
          have : p.eval y < 0 := by linarith
          have hb_neg : p.eval b' < 0 := h2.trans this
          rw [signOf_eq_neg_iff.mpr this, ← hpb', signOf_eq_neg_iff.mpr hb_neg]
    · intro hnot
      have hval : ∀ y, Above lo y → Below hi y →
          signOf (p.eval y) = if sL = .zero then sR else sL := fun y hyl hyh ↦ by
        obtain ⟨hPP, hNN, hZ, hRZ⟩ := hsign_between y hyl hyh
        cases hL : sL with
        | pos =>
          cases hR : sR with
          | pos => simpa using signOf_eq_pos_iff.mpr (hPP hL hR)
          | zero => simpa using signOf_eq_pos_iff.mpr ((hRZ hR).1 hL)
          | neg => exact absurd ⟨by simp [hL], by simp [hR], by simp [hL, hR]⟩ hnot
        | neg =>
          cases hR : sR with
          | neg => simpa using signOf_eq_neg_iff.mpr (hNN hL hR)
          | zero => simpa using signOf_eq_neg_iff.mpr ((hRZ hR).2 hL)
          | pos => exact absurd ⟨by simp [hL], by simp [hR], by simp [hL, hR]⟩ hnot
        | zero =>
          cases hR : sR with
          | pos => simpa using signOf_eq_pos_iff.mpr ((hZ hL).1 hR)
          | neg => simpa using signOf_eq_neg_iff.mpr ((hZ hL).2 hR)
          | zero =>
            obtain ⟨a, b, hab, hin, ha_end, hb_end, hsign_a, hsign_b⟩ := hends
            exfalso
            have ha0 := signOf_eq_zero_iff.mp (hsign_a.trans hL)
            have hb0 := signOf_eq_zero_iff.mp (hsign_b.trans hR)
            rcases hderiv_sign with hp' | hp'
            · linarith [(hstrict_lt a b hab hin).1 hp']
            · linarith [(hstrict_lt a b hab hin).2 hp']
      refine ⟨fun y hyl hyh h0 ↦ ?_, hval⟩
      have hs := hval y hyl hyh
      rw [signOf_eq_zero_iff.mpr h0] at hs
      cases hL : sL <;> cases hR : sR <;>
        simp only [hL, hR, ↓reduceIte, ne_eq, not_true_eq_false, reduceCtorEq] at hs hnot ⊢
      obtain ⟨a, b, hab, hin, _, _, hsign_a, hsign_b⟩ := hends
      have ha0 := signOf_eq_zero_iff.mp (hsign_a.trans hL)
      have hb0 := signOf_eq_zero_iff.mp (hsign_b.trans hR)
      rcases hderiv_sign with hp' | hp'
      · linarith [(hstrict_lt a b hab hin).1 hp']
      · linarith [(hstrict_lt a b hab hin).2 hp']

/-- Clean inductive theorem: `insertMono` produces `tableOfPts` over the sorted union of `rs`
and all real roots of `p` (when `p ≠ 0` and `p'` has no roots outside `rs`). -/
theorem insertMono_tableOfPts {α : Type*} (f : ℝ → α) (p : ℝ[X])
    (setVal : Sign → α → α)
    (hp : p ≠ 0) {rs : List ℝ} (hsort : rs.Pairwise (· < ·))
    (hconst : ConstOff f rs)
    (hnoderiv : ∀ y : ℝ, y ∉ rs → p.derivative.eval y ≠ 0) :
    let sNeg := (signOf p.leadingCoeff).mul (signOf ((-1 : ℝ) ^ p.natDegree))
    let sPos := signOf p.leadingCoeff
    let g := fun y ↦ setVal (signOf (p.eval y)) (f y)
    ∃ rs' : List ℝ,
      rs'.Pairwise (· < ·) ∧
      (∀ y, y ∈ rs' ↔ y ∈ rs ∨ p.eval y = 0) ∧
      insertMono setVal sPos sNeg (tableOfTag f (fun y ↦ signOf (p.eval y)) rs) =
        tableOfPts g rs' := by
  intro sNeg sPos g
  let hpSign : ℝ → Sign := fun y ↦ signOf (p.eval y)
  have hrec : ∀ (bs : List ℝ) (lo : Option ℝ) (sL : Sign) (iv : α),
      bs.Pairwise (· < ·) →
      (∀ b ∈ bs, Above lo b) →
      (∀ x y, Above lo x → Above lo y →
        (∀ r ∈ bs, ¬ (min x y ≤ r ∧ r ≤ max x y)) → f x = f y) →
      (∀ y, Above lo y → (∀ b ∈ bs, y < b) → iv = f y) →
      (∀ y, Above lo y → y ∉ bs → p.derivative.eval y ≠ 0) →
      sL = (match lo with
        | some a => signOf (p.eval a)
        | none => sNeg) →
      ∃ rs' : List ℝ,
        rs'.Pairwise (· < ·) ∧
        (∀ y ∈ rs', Above lo y) ∧
        (∀ y, Above lo y → (y ∈ rs' ↔ y ∈ bs ∨ p.eval y = 0)) ∧
        insertMono setVal sPos sL
          (iv, match bs with | [] => [] | r :: rs => tableOfTagAux f hpSign r rs) =
        match rs' with
        | [] => (g (match lo with | none => 0 | some a => a + 1), [])
        | r :: rs =>
          let leftPt := match lo with | none => r - 1 | some a => (a + r) / 2
          (g leftPt, tableOfPtsAux g r rs) := by
    intro bs; induction bs with
    | nil =>
      intro lo sL iv _ _ hcl hiv hnd hsL
      have hd := poly_ivl_sign_dichotomy hp (lo := lo) (hi := none) (by simp)
        (fun y hy _ ↦ hnd y hy (by simp))
      set sample : ℝ := match lo with | none => 0 | some a => a + 1
      have hsam_lo : Above lo sample := by
        cases lo with | none => trivial | some a => dsimp [Above, sample]; linarith
      have hiv_sam : iv = f sample := hiv sample hsam_lo (by simp)
      by_cases hcond : sL ≠ .zero ∧ sPos ≠ .zero ∧ sL ≠ sPos
      · have hcond_hd : leftSign p lo ≠ .zero ∧ rightSign p none ≠ .zero ∧
            leftSign p lo ≠ rightSign p none := by
          have hls : sL = leftSign p lo := by cases lo <;> exact hsL
          rwa [← hls]
        obtain ⟨c, hcl_c, _, hc0, hlt, hgt⟩ := hd.1 hcond_hd
        refine ⟨[c], List.pairwise_singleton _ _,
          fun y hy ↦ by simp only [List.mem_singleton] at hy; subst hy; exact hcl_c,
          fun y hy ↦ ?_, ?_⟩
        · simp only [List.mem_singleton, List.not_mem_nil, false_or]
          constructor
          · rintro rfl; exact hc0
          · intro hy0; by_contra hne
            rcases lt_or_gt_of_ne hne with hyc | hcy
            · exact hcond_hd.1 ((hlt y hy hyc).symm.trans (signOf_eq_zero_iff.mpr hy0))
            · exact hcond_hd.2.1 ((hgt y hcy trivial).symm.trans (signOf_eq_zero_iff.mpr hy0))
        · simp only [insertMono, expandIvl, tableOfPtsAux]
          rw [ite_eq_left hcond]
          set leftPt := match lo with | none => c - 1 | some a => (a + c) / 2
          have hlp_lo : Above lo leftPt := by
            cases lo with | none => trivial | some a => dsimp [Above, leftPt] at hcl_c ⊢; linarith
          have hlp_lt : leftPt < c := by
            cases lo with
            | none => dsimp [leftPt]; linarith
            | some a => dsimp [Above, leftPt] at hcl_c ⊢; linarith
          have hf_lp : iv = f leftPt := hiv leftPt hlp_lo (by simp)
          have hf_c : iv = f c := hiv c hcl_c (by simp)
          have hf_r : iv = f (c + 1) := hiv (c + 1) (by
            cases lo with | none => trivial | some a => dsimp [Above] at hcl_c ⊢; linarith)
            (by simp)
          have hp_lp : signOf (p.eval leftPt) = sL := by
            have hls : sL = leftSign p lo := by cases lo <;> exact hsL
            rw [hls]; exact hlt leftPt hlp_lo hlp_lt
          have hp_r : signOf (p.eval (c + 1)) = sPos := hgt (c + 1) (by linarith) trivial
          have hp_c : signOf (p.eval c) = .zero := signOf_eq_zero_iff.mpr hc0
          simp only [g, ← hf_lp, ← hf_c, ← hf_r, hp_lp, hp_c, hp_r]
      · have hcond_hd : ¬ (leftSign p lo ≠ .zero ∧ rightSign p none ≠ .zero ∧
            leftSign p lo ≠ rightSign p none) := by
          have hls : sL = leftSign p lo := by cases lo <;> exact hsL
          rwa [← hls]
        obtain ⟨hno, hval⟩ := hd.2 hcond_hd
        refine ⟨[], List.Pairwise.nil, by simp,
          fun y hy ↦ by simp [hno y hy trivial], ?_⟩
        simp only [insertMono, expandIvl]
        rw [ite_eq_right hcond]
        have hp_sam : signOf (p.eval sample) = if sL = .zero then sPos else sL := by
          have hls : sL = leftSign p lo := by cases lo <;> exact hsL
          rw [hls]; exact hval sample hsam_lo trivial
        have heq_iv : setVal (if sL = .zero then sPos else sL) iv =
            g (match lo with | none => 0 | some a => a + 1) := by
          dsimp only [g]
          exact congrArg₂ setVal (hp_sam.symm.trans (by cases lo <;> rfl))
            (hiv_sam.trans (by cases lo <;> rfl))
        cases lo <;> exact Prod.ext (by simpa using heq_iv) rfl
    | cons b bs ih =>
      intro lo sL iv hs hlo hcl hiv hnd hsL
      have hb_lo : Above lo b := hlo b (by simp)
      set sR : Sign := hpSign b
      have hsR : sR = signOf (p.eval b) := rfl
      set ivNext : α := match bs with | [] => f (b + 1) | c :: _ => f ((b + c) / 2)
      have hcl_tail : ∀ x y, b < x → b < y →
          (∀ r ∈ bs, ¬ (min x y ≤ r ∧ r ≤ max x y)) → f x = f y := fun x y hx hy hno ↦ by
        refine hcl x y
          (by cases lo with | none => trivial | some a => exact hb_lo.trans hx)
          (by cases lo with | none => trivial | some a => exact hb_lo.trans hy)
          fun r hr hmem ↦ ?_
        rcases List.mem_cons.mp hr with rfl | hr'
        · have hm : r < min x y := lt_min hx hy; linarith [hmem.1]
        · exact hno r hr' hmem
      have hiv_next : ∀ y, b < y → (∀ c ∈ bs, y < c) → ivNext = f y := fun y hby hybs ↦ by
        cases bs with
        | nil => exact hcl_tail (b + 1) y (by linarith) hby (by simp)
        | cons c cs =>
          have hbc : b < c := (List.pairwise_cons.mp hs).1 c (by simp)
          have hyc : y < c := hybs c (by simp)
          refine hcl_tail ((b + c) / 2) y (by linarith) hby fun r hr hmem ↦ ?_
          have hcr : c ≤ r := by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact le_rfl
            · exact ((List.pairwise_cons.mp hs.tail).1 r hr').le
          have hmax : max ((b + c) / 2) y < c := max_lt (by linarith) hyc
          linarith [hmem.2]
      obtain ⟨tail', ht_sort, ht_gt, ht_mem, ht_eq⟩ := ih (some b) sR ivNext hs.tail
        (fun c hc ↦ (List.pairwise_cons.mp hs).1 c hc) hcl_tail hiv_next
        (fun y hby hny ↦ hnd y
          (by cases lo with | none => trivial | some a => exact hb_lo.trans hby)
          (fun hmem ↦ by
            rcases List.mem_cons.mp hmem with rfl | hm'
            · exact lt_irrefl _ hby
            · exact hny hm'))
        hsR
      have hd := poly_ivl_sign_dichotomy hp (lo := lo) (hi := some b)
        (fun a b' hla hhb ↦ by subst hla; cases hhb; exact hb_lo)
        (fun y hy hyb ↦ hnd y hy (fun hmem ↦ by
          rcases List.mem_cons.mp hmem with rfl | hm'
          · exact lt_irrefl _ hyb
          · exact not_lt_of_gt hyb ((List.pairwise_cons.mp hs).1 y hm')))
      have hstep : insertMono setVal sPos sL (iv, tableOfTagAux f hpSign b bs) =
          joinTable (expandIvl setVal sL sR iv) (setVal sR (f b))
            (insertMono setVal sPos sR (ivNext, tableTagTail f hpSign bs)) := by
        rw [tableOfTagAux_eq_cons, show f (sampleAfter b bs) = ivNext by cases bs <;> rfl,
          show hpSign b = sR from rfl]
        exact insertMono.eq_2 setVal sPos sL iv (f b) sR ivNext (tableTagTail f hpSign bs)
      have ht_eq' : insertMono setVal sPos sR (ivNext, tableTagTail f hpSign bs) =
          match tail' with
          | [] => (g (b + 1), [])
          | r :: rs => (g ((b + r) / 2), tableOfPtsAux g r rs) := by
        cases tail' with
        | nil =>
          convert ht_eq using 2
          cases bs <;> rfl
        | cons r rs =>
          convert ht_eq using 2
          cases bs <;> rfl
      change ∃ rs' : List ℝ, rs'.Pairwise (· < ·) ∧ (∀ y ∈ rs', Above lo y) ∧
        (∀ y, Above lo y → (y ∈ rs' ↔ y ∈ b :: bs ∨ p.eval y = 0)) ∧
        insertMono setVal sPos sL (iv, tableOfTagAux f hpSign b bs) = _
      rw [hstep, ht_eq']
      by_cases hcond : sL ≠ .zero ∧ sR ≠ .zero ∧ sL ≠ sR
      · have hcond' : leftSign p lo ≠ .zero ∧ rightSign p (some b) ≠ .zero ∧
            leftSign p lo ≠ rightSign p (some b) := by
          have hls : sL = leftSign p lo := by cases lo <;> exact hsL
          have hrs : sR = rightSign p (some b) := hsR
          rwa [← hls, ← hrs]
        obtain ⟨c, hcl_c, hcb, hc0, hlt, hgt⟩ := hd.1 hcond'
        refine ⟨c :: b :: tail', ?_, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
            List.pairwise_cons.mpr ⟨ht_gt, ht_sort⟩⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hcb
          · exact hcb.trans (ht_gt y hy')
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hcl_c
          · rcases List.mem_cons.mp hy' with rfl | hy''
            · exact hb_lo
            · cases lo with | none => trivial | some a => exact hb_lo.trans (ht_gt y hy'')
        · intro y hy
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | rfl | hyt)
            · exact Or.inr hc0
            · exact Or.inl (Or.inl rfl)
            · rcases (ht_mem y (ht_gt y hyt)).mp hyt with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          · rintro ((rfl | hybs) | hy0)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ((ht_mem y (List.rel_of_pairwise_cons hs hybs)).mpr
                (Or.inl hybs)))
            · rcases lt_trichotomy y b with hyb | rfl | hby
              · left; by_contra hne
                rcases lt_or_gt_of_ne hne with hyc | hcy
                · exact hcond'.1 ((hlt y hy hyc).symm.trans (signOf_eq_zero_iff.mpr hy0))
                · exact hcond'.2.1 ((hgt y hcy hyb).symm.trans (signOf_eq_zero_iff.mpr hy0))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ((ht_mem y hby).mpr (Or.inr hy0)))
        · have hcb' : c < b := hcb
          set leftPt := match lo with | none => c - 1 | some a => (a + c) / 2
          have hlp_lo : Above lo leftPt := by
            cases lo with
            | none => trivial
            | some a => dsimp [Above, leftPt] at hcl_c ⊢; linarith
          have hlp_lt : leftPt < c := by
            cases lo with
            | none => dsimp [leftPt]; linarith
            | some a => dsimp [Above, leftPt] at hcl_c ⊢; linarith
          have hf_lp : iv = f leftPt := hiv leftPt hlp_lo fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hlp_lt.trans hcb'
            · exact (hlp_lt.trans hcb').trans (List.rel_of_pairwise_cons hs hu')
          have hf_c : iv = f c := hiv c hcl_c fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hcb'
            · exact hcb'.trans (List.rel_of_pairwise_cons hs hu')
          have hf_mid : iv = f ((c + b) / 2) := hiv ((c + b) / 2)
            (by cases lo with | none => trivial | some a => dsimp [Above] at hcl_c ⊢; linarith)
            fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | hu'
              · linarith
              · exact (by linarith : (c + b) / 2 < b).trans (List.rel_of_pairwise_cons hs hu')
          have hp_lp : signOf (p.eval leftPt) = sL := by
            have hls : sL = leftSign p lo := by cases lo <;> exact hsL
            rw [hls]; exact hlt leftPt hlp_lo hlp_lt
          have hp_mid : signOf (p.eval ((c + b) / 2)) = sR := by
            rw [hsR]
            exact hgt ((c + b) / 2) (by linarith) (by dsimp [Below]; linarith)
          simp only [expandIvl, joinTable]
          rw [ite_eq_left hcond]
          simp only [List.cons_append, List.nil_append, tableOfPtsAux]
          refine Prod.ext (by
            dsimp only [g]
            cases lo <;> exact congrArg₂ setVal
              (by simpa [leftPt] using hp_lp.symm)
              (by simpa [leftPt] using hf_lp)) ?_
          refine congrArg₂ List.cons
            (Prod.ext (by simp [g, hf_c, signOf_eq_zero_iff.mpr hc0])
              (by simp [g, hf_mid, hp_mid])) ?_
          cases tail' with
          | nil => simp [tableOfPtsAux, g, hsR]
          | cons r rs => simp [tableOfPtsAux, g, hsR]
      · have hcond' : ¬ (leftSign p lo ≠ .zero ∧ rightSign p (some b) ≠ .zero ∧
            leftSign p lo ≠ rightSign p (some b)) := by
          have hls : sL = leftSign p lo := by cases lo <;> exact hsL
          have hrs : sR = rightSign p (some b) := hsR
          rwa [← hls, ← hrs]
        obtain ⟨hno, hval⟩ := hd.2 hcond'
        refine ⟨b :: tail', List.pairwise_cons.mpr ⟨ht_gt, ht_sort⟩, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hb_lo
          · cases lo with | none => trivial | some a => exact hb_lo.trans (ht_gt y hy')
        · intro y hy
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hyt)
            · exact Or.inl (Or.inl rfl)
            · rcases (ht_mem y (ht_gt y hyt)).mp hyt with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          · rintro ((rfl | hybs) | hy0)
            · exact Or.inl rfl
            · exact Or.inr ((ht_mem y (List.rel_of_pairwise_cons hs hybs)).mpr (Or.inl hybs))
            · rcases lt_trichotomy y b with hyb | rfl | hby
              · exact absurd hy0 (hno y hy hyb)
              · exact Or.inl rfl
              · exact Or.inr ((ht_mem y hby).mpr (Or.inr hy0))
        · simp only [expandIvl, joinTable]
          rw [ite_eq_right hcond]
          simp only [List.nil_append]
          set leftPt := match lo with | none => b - 1 | some a => (a + b) / 2
          have hlp_lo : Above lo leftPt := by
            cases lo with
            | none => trivial
            | some a => dsimp [Above, leftPt] at hb_lo ⊢; linarith
          have hlp_lt : leftPt < b := by
            cases lo with
            | none => dsimp [leftPt]; linarith
            | some a => dsimp [Above, leftPt] at hb_lo ⊢; linarith
          have hf_lp : iv = f leftPt := hiv leftPt hlp_lo fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hlp_lt
            · exact hlp_lt.trans (List.rel_of_pairwise_cons hs hu')
          have hp_lp : signOf (p.eval leftPt) = if sL = .zero then sR else sL := by
            have hls : sL = leftSign p lo := by cases lo <;> exact hsL
            have hrs : sR = rightSign p (some b) := hsR
            rw [hls, hrs]; exact hval leftPt hlp_lo hlp_lt
          congr 1
          · simp [g, hf_lp, hp_lp]
          · cases tail' with
            | nil => simp [tableOfPtsAux, g, hsR]
            | cons r rs => simp [tableOfPtsAux, g, hsR]
  have hiv0 : ∀ y, Above none y → (∀ b ∈ rs, y < b) → (tableOfPts f rs).1 = f y := by
    intro y _ hy
    cases rs with
    | nil => exact hconst 0 y (by simp)
    | cons r rs' =>
      refine hconst (r - 1) y fun u hu hmem ↦ ?_
      have hru : r ≤ u := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons hsort hu').le
      have hmax : max (r - 1) y < r := max_lt (by linarith) (hy r (by simp))
      linarith [hmem.2]
  obtain ⟨rs', hrs'_sort, _, hrs'_mem, hrs'_eq⟩ := hrec rs none sNeg (tableOfPts f rs).1
    hsort (fun _ _ ↦ trivial) (fun x y _ _ hno ↦ hconst x y hno) hiv0
    (fun y _ hny ↦ hnoderiv y hny) rfl
  refine ⟨rs', hrs'_sort, fun y ↦ hrs'_mem y trivial, ?_⟩
  cases rs with
  | nil =>
    change insertMono setVal sPos sNeg ((tableOfPts f []).1, []) = tableOfPts g rs'
    rw [hrs'_eq]; cases rs' <;> rfl
  | cons r rs0 =>
    change insertMono setVal sPos sNeg ((tableOfPts f (r :: rs0)).1, tableOfTagAux f hpSign r rs0) =
      tableOfPts g rs'
    rw [hrs'_eq]; cases rs' <;> rfl

/-- Evaluate a polynomial in `(MvPolynomial (Fin n) ℝ)[X]` at `x : Fin n → ℝ`. -/
noncomputable def evalPoly {n : ℕ} (x : Fin n → ℝ) :
    Polynomial (MvPolynomial (Fin n) ℝ) →+* ℝ[X] :=
  Polynomial.mapRingHom (MvPolynomial.eval x)

/-- Sign vector of `F` at `(x, y)` (zero outside `F`). -/
noncomputable def signAt {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) (y : ℝ) : Polynomial (MvPolynomial (Fin n) ℝ) → Sign :=
  fun q ↦ if q ∈ F then signOf ((evalPoly x q).eval y) else .zero

/-- The canonical sign table of a finite family `F` at parameter `x : Fin n → ℝ`. -/
noncomputable def signTableOf {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) : SignTable (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) :=
  tableOfPts (signAt F x) (rootList (F.image (evalPoly x)))

/-- All coefficients of all polynomials in `F`. -/
noncomputable def allCoeffs {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    Finset (MvPolynomial (Fin n) ℝ) :=
  F.biUnion fun q ↦ (range (q.natDegree + 1)).image q.coeff

/-- `G` determines the exact sign table of `F`. -/
def DeterminesSignTable {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℝ))
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) : Prop :=
  ∀ x x' : Fin n → ℝ,
    (∀ g ∈ G, signOf (g.eval x) = signOf (g.eval x')) →
    signTableOf F x = signTableOf F x'

/-- **Cohen–Hörmander Sign-Table Determinacy Theorem**:
for every finite set `F` of polynomials in `y` with coefficients in `ℝ[x₁, …, xₙ]`,
there exists a finite set `G` of polynomials in `ℝ[x₁, …, xₙ]` whose signs at `x`
completely determine `signTableOf F x`! -/
theorem exists_signTable_det {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    ∃ G : Finset (MvPolynomial (Fin n) ℝ), DeterminesSignTable G F := by
  classical
  -- Strong induction on the lex measure `(maxDeg F, countAtMaxDeg F)`.
  let maxDeg : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) → ℕ :=
    fun S ↦ S.sup Polynomial.natDegree
  let maxCnt : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) → ℕ :=
    fun S ↦ (S.filter fun q ↦ q.natDegree = maxDeg S).card
  let rank : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) → ℕ ×ₗ ℕ :=
    fun S ↦ toLex (maxDeg S, maxCnt S)
  suffices h : ∀ (r : ℕ ×ₗ ℕ) (S : Finset (Polynomial (MvPolynomial (Fin n) ℝ))),
      rank S = r → ∃ G : Finset (MvPolynomial (Fin n) ℝ), DeterminesSignTable G S by
    exact h (rank F) F rfl
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro S hr
    set d := maxDeg S
    by_cases hd : d = 0
    · -- Base case: every `q ∈ S` is constant in `y`.
      refine ⟨allCoeffs S, fun x x' hagree ↦ ?_⟩
      have hroot_empty : ∀ z : Fin n → ℝ, rootList (S.image (evalPoly z)) = [] := fun z ↦ by
        by_contra hne
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨p, hp, hp0, hpy⟩ := mem_rootList.mp hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have hqd : q.natDegree = 0 := Nat.eq_zero_of_le_zero ((Finset.le_sup hq).trans_eq hd)
        have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqd
        have hconst : evalPoly z q = C ((q.coeff 0).eval z) := by
          rw [hqC]; simp [evalPoly]
        rw [hconst] at hp0 hpy
        rw [eval_C] at hpy
        exact hp0 (by simp [hpy])
      simp only [signTableOf, hroot_empty, tableOfPts, Prod.mk.injEq, and_true]
      funext q
      by_cases hq : q ∈ S
      · simp only [signAt, hq, ↓reduceIte]
        have hqd : q.natDegree = 0 := Nat.eq_zero_of_le_zero ((Finset.le_sup hq).trans_eq hd)
        have hc_mem : q.coeff 0 ∈ allCoeffs S :=
          Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩⟩
        rw [eq_C_of_natDegree_eq_zero hqd]
        simpa [evalPoly] using hagree (q.coeff 0) hc_mem
      · simp [signAt, hq]
    · -- Inductive step: pick `p ∈ S` with `p.natDegree = d ≥ 1`.
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd
      have hS_ne : S.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        subst he; exact hd (by simp [d, maxDeg])
      obtain ⟨p, hp_mem, hp_deg⟩ := Finset.exists_mem_eq_sup S hS_ne Polynomial.natDegree
      change d = p.natDegree at hp_deg
      have hp_deg' : p.natDegree = d := hp_deg.symm
      let F_rest := S.erase p
      let p_lo := truncAt p (d - 1)
      let S₁ := insert p_lo F_rest
      let p' := p.derivative
      let F₂_prems : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
        F_rest.biUnion fun q ↦
          (((Finset.Icc 1 q.natDegree).image (truncAt q)).filter (fun t ↦ 1 ≤ t.natDegree)).image
            (pseudoRem p)
      let F₂_dp : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
        if 2 ≤ d then {pseudoRem p p'} else ∅
      let S₂ := F_rest ∪ {p'} ∪ F₂_dp ∪ F₂_prems
      -- Both `S₁` and `S₂` have strictly smaller lex rank than `S`.
      have hrank_lt : ∀ T : Finset (Polynomial (MvPolynomial (Fin n) ℝ)),
          (∀ q ∈ T, q ∈ F_rest ∨ q.natDegree < d) → rank T < rank S := fun T hT ↦ by
        have hmd : maxDeg T ≤ d := Finset.sup_le fun q hq ↦ by
          rcases hT q hq with h1 | h2
          · exact Finset.le_sup (Finset.mem_of_mem_erase h1)
          · exact h2.le
        change toLex (maxDeg T, maxCnt T) < toLex (maxDeg S, maxCnt S)
        rw [Prod.Lex.lt_iff]
        by_cases heq : maxDeg T = d
        · right; refine ⟨heq, ?_⟩
          have hsub : T.filter (fun q ↦ q.natDegree = maxDeg T) ⊂
              S.filter (fun q ↦ q.natDegree = d) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun hEq ↦ ?_⟩
            · obtain ⟨hqT, hqd⟩ := mem_filter.mp hq
              rw [heq] at hqd
              rcases hT q hqT with h1 | h2
              · exact mem_filter.mpr ⟨Finset.mem_of_mem_erase h1, hqd⟩
              · omega
            · have hp_in : p ∈ T.filter (fun q ↦ q.natDegree = maxDeg T) := by
                rw [hEq]; exact mem_filter.mpr ⟨hp_mem, hp_deg'⟩
              obtain ⟨hpT, _⟩ := mem_filter.mp hp_in
              rcases hT p hpT with h1 | h2
              · exact (Finset.mem_erase.mp h1).1 rfl
              · omega
          exact Finset.card_lt_card hsub
        · left; exact lt_of_le_of_ne hmd heq
      have hlt₁ : rank S₁ < r := hr ▸ hrank_lt S₁ fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · right; exact (natDegree_truncAt_le p (d - 1)).trans_lt (by omega)
        · left; exact hq'
      have hlt₂ : rank S₂ < r := hr ▸ hrank_lt S₂ fun q hq ↦ by
        simp only [S₂, Finset.mem_union, Finset.mem_singleton] at hq
        rcases hq with ((h1 | rfl) | h2) | h3
        · left; exact h1
        · right; exact (Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)).trans_le
            hp_deg'.le
        · right
          by_cases h2d : 2 ≤ d
          · simp only [F₂_dp, h2d, ↓reduceIte, Finset.mem_singleton] at h2
            subst h2
            have hp'_deg : p'.natDegree = d - 1 := by
              have hc : p'.coeff (d - 1) = (d : MvPolynomial (Fin n) ℝ) * p.coeff d := by
                rw [show p' = p.derivative from rfl, coeff_derivative, Nat.sub_add_cancel hd_pos,
                  Nat.cast_sub hd_pos, Nat.cast_one, sub_add_cancel]; ring
              have hp_lc : p.coeff d ≠ 0 := by
                rw [← hp_deg']; exact leadingCoeff_ne_zero.mpr (fun h0 ↦ by
                  rw [h0, natDegree_zero] at hp_deg'; omega)
              have hc_ne : p'.coeff (d - 1) ≠ 0 := by
                rw [hc]; intro hz
                have hd_ne : (d : MvPolynomial (Fin n) ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                exact hp_lc ((mul_eq_zero.mp hz).resolve_left hd_ne)
              have hle : p'.natDegree ≤ d - 1 :=
                (Polynomial.natDegree_derivative_le p).trans (by omega)
              exact le_antisymm hle (le_natDegree_of_ne_zero hc_ne)
            have h1 : 1 ≤ p'.natDegree := by omega
            exact (natDegree_pseudoRem_lt p h1).trans_le (by omega)
          · simp [F₂_dp, h2d] at h2
        · right
          obtain ⟨q₀, hq₀, hrem⟩ := Finset.mem_biUnion.mp h3
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hrem
          obtain ⟨ht_mem, ht_deg⟩ := mem_filter.mp ht
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht_mem
          have hk_le : k ≤ q₀.natDegree := (Finset.mem_Icc.mp hk).2
          have hq₀_le : q₀.natDegree ≤ d := Finset.le_sup (Finset.mem_of_mem_erase hq₀)
          exact (natDegree_pseudoRem_lt p ht_deg).trans_le
            ((natDegree_truncAt_le q₀ k).trans (hk_le.trans hq₀_le))
      obtain ⟨G₁, hG₁⟩ := ih (rank S₁) hlt₁ S₁ rfl
      obtain ⟨G₂, hG₂⟩ := ih (rank S₂) hlt₂ S₂ rfl
      refine ⟨allCoeffs S ∪ G₁ ∪ G₂, fun x x' hagree ↦ ?_⟩
      have hcoeff_eq : ∀ q ∈ S, ∀ i : ℕ,
          signOf ((q.coeff i).eval x) = signOf ((q.coeff i).eval x') := fun q hq i ↦ by
        by_cases hi : i ≤ q.natDegree
        · exact hagree (q.coeff i) (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨i, mem_range.mpr (by omega),
              rfl⟩⟩)))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i), map_zero, map_zero]
      have hG₁_eq : signTableOf S₁ x = signTableOf S₁ x' :=
        hG₁ x x' fun g hg ↦ hagree g (Finset.mem_union_left _ (Finset.mem_union_right _ hg))
      have hG₂_eq : signTableOf S₂ x = signTableOf S₂ x' :=
        hG₂ x x' fun g hg ↦ hagree g (Finset.mem_union_right _ hg)
      have heval_zero_iff : ∀ q ∈ S, evalPoly x q = 0 ↔ evalPoly x' q = 0 := fun q hq ↦ by
        have h1 : ∀ z : Fin n → ℝ, evalPoly z q = 0 ↔ ∀ i, (q.coeff i).eval z = 0 := fun z ↦ by
          constructor
          · intro hz i; have := congrArg (fun r : ℝ[X] ↦ r.coeff i) hz
            simpa [evalPoly, coeff_map] using this
          · intro hall; ext i; simp [evalPoly, coeff_map, hall i]
        rw [h1 x, h1 x']
        refine forall_congr' fun i ↦ ?_
        rw [← signOf_eq_zero_iff, ← signOf_eq_zero_iff, hcoeff_eq q hq i]
      by_cases hplc : (p.coeff d).eval x = 0
      · -- Case 1: `p.coeff d = 0` at both `x` and `x'`; reduce to `S₁`.
        have hplc' : (p.coeff d).eval x' = 0 :=
          signOf_eq_zero_iff.mp ((hcoeff_eq p hp_mem d).symm.trans (signOf_eq_zero_iff.mpr hplc))
        have hrem_eq : ∀ z : Fin n → ℝ, (p.coeff d).eval z = 0 →
            (signTableOf S₁ z).map
              (fun v q ↦ if q = p then v p_lo else if q ∈ F_rest then v q else .zero) =
              signTableOf S z := fun z hz ↦ by
          have hp_eq : evalPoly z p_lo = evalPoly z p :=
            map_truncAt_eq (MvPolynomial.eval z) p (d - 1) fun i hi ↦ by
              by_cases hid : i = d
              · subst hid; exact hz
              · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
          have himg_eq : S₁.image (evalPoly z) = S.image (evalPoly z) := by
            ext r; simp only [Finset.mem_image, S₁, F_rest, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨q, rfl | ⟨_, hq⟩, rfl⟩
              · exact ⟨p, hp_mem, hp_eq.symm⟩
              · exact ⟨q, hq, rfl⟩
            · rintro ⟨q, hq, rfl⟩
              by_cases hqp : q = p
              · subst hqp; exact ⟨p_lo, Or.inl rfl, hp_eq⟩
              · exact ⟨q, Or.inr ⟨hqp, hq⟩, rfl⟩
          have hfn_eq : ∀ y : ℝ, (fun q ↦ if q = p then signAt S₁ z y p_lo
              else if q ∈ F_rest then signAt S₁ z y q else .zero) = signAt S z y := fun y ↦ by
            funext q
            by_cases hqp : q = p
            · subst hqp; simp [signAt, S₁, hp_mem, hp_eq]
            · by_cases hqr : q ∈ F_rest
              · have hqS : q ∈ S := Finset.mem_of_mem_erase hqr
                simp [signAt, S₁, hqp, hqr, hqS]
              · have hqS : q ∉ S := fun hm ↦ hqr (Finset.mem_erase.mpr ⟨hqp, hm⟩)
                simp [signAt, hqp, hqr, hqS]
          let remapFn : (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) →
              (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) :=
            fun v q ↦ if q = p then v p_lo else if q ∈ F_rest then v q else .zero
          have hmap_tbl : ∀ (f : ℝ → Polynomial (MvPolynomial (Fin n) ℝ) → Sign) (rs : List ℝ),
              (tableOfPts f rs).map remapFn =
              tableOfPts (fun y ↦ remapFn (f y)) rs := fun f rs ↦ by
            have haux : ∀ a bs, (tableOfPtsAux f a bs).map
                (fun u ↦ (remapFn u.1, remapFn u.2)) =
                  tableOfPtsAux (fun y ↦ remapFn (f y)) a bs := fun a bs ↦ by
              induction bs generalizing a with
              | nil => rfl
              | cons b bs ih => simp [tableOfPtsAux, ih]
            cases rs with
            | nil => rfl
            | cons r rs => simp [tableOfPts, SignTable.map, haux]
          unfold signTableOf
          change (tableOfPts (signAt S₁ z) (rootList (S₁.image (evalPoly z)))).map remapFn = _
          rw [hmap_tbl, himg_eq]
          have : (fun y q ↦ if q = p then signAt S₁ z y p_lo
              else if q ∈ F_rest then signAt S₁ z y q else .zero) = signAt S z :=
            funext hfn_eq
          rw [show (fun y ↦ remapFn (signAt S₁ z y)) = signAt S z from this]
        rw [← hrem_eq x hplc, ← hrem_eq x' hplc', hG₁_eq]
      · -- Case 2: `(p.coeff d).eval x ≠ 0` (and likewise at `x'`).
        have hplc_s : signOf ((p.coeff d).eval x) = signOf ((p.coeff d).eval x') :=
          hcoeff_eq p hp_mem d
        have hplc_ne : signOf ((p.coeff d).eval x) ≠ .zero := signOf_eq_zero_iff.not.mpr hplc
        have hplc'_ne : signOf ((p.coeff d).eval x') ≠ .zero := hplc_s ▸ hplc_ne
        have hplc' : (p.coeff d).eval x' ≠ 0 := signOf_eq_zero_iff.not.mp hplc'_ne
        have hpx_info : ∀ z : Fin n → ℝ, (p.coeff d).eval z ≠ 0 →
            evalPoly z p ≠ 0 ∧ (evalPoly z p).natDegree = d ∧
            (evalPoly z p).leadingCoeff = (p.coeff d).eval z ∧
            evalPoly z p' = (evalPoly z p).derivative ∧
            evalPoly z p' ≠ 0 ∧
            (evalPoly z p').natDegree = d - 1 ∧
            (evalPoly z p').leadingCoeff = (d : ℝ) * (p.coeff d).eval z := fun z hz ↦ by
          have hc : (evalPoly z p).coeff d = (p.coeff d).eval z := by simp [evalPoly, coeff_map]
          have hne : evalPoly z p ≠ 0 := fun h0 ↦ hz (by rw [← hc, h0, coeff_zero])
          have hle : (evalPoly z p).natDegree ≤ d := natDegree_map_le.trans hp_deg'.le
          have hdeg : (evalPoly z p).natDegree = d :=
            le_antisymm hle (le_natDegree_of_ne_zero (by rwa [hc]))
          have hlc_eq : (evalPoly z p).leadingCoeff = (p.coeff d).eval z := by
            rw [leadingCoeff, hdeg, hc]
          have hp'_eq : evalPoly z p' = (evalPoly z p).derivative := by
            simp [evalPoly, p', Polynomial.derivative_map]
          have hpc : (evalPoly z p').coeff (d - 1) = (d : ℝ) * (p.coeff d).eval z := by
            rw [hp'_eq, coeff_derivative, Nat.sub_add_cancel hd_pos, ← hdeg, coeff_natDegree,
              Nat.cast_sub (by omega : 1 ≤ (evalPoly z p).natDegree), Nat.cast_one, sub_add_cancel,
              hdeg, hlc_eq]; ring
          have hd_rpos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpc_ne : (evalPoly z p').coeff (d - 1) ≠ 0 := by
            rw [hpc]; exact mul_ne_zero hd_rpos hz
          have hp'_ne : evalPoly z p' ≠ 0 := fun h0 ↦ hpc_ne (by rw [h0, coeff_zero])
          have hp'_deg : (evalPoly z p').natDegree = d - 1 :=
            le_antisymm
              (by rw [hp'_eq]; exact (Polynomial.natDegree_derivative_le _).trans (by omega))
              (le_natDegree_of_ne_zero hpc_ne)
          have hp'_lc : (evalPoly z p').leadingCoeff = (d : ℝ) * (p.coeff d).eval z := by
            rw [leadingCoeff, hp'_deg, hpc]
          exact ⟨hne, hdeg, hlc_eq, hp'_eq, hp'_ne, hp'_deg, hp'_lc⟩
        -- Define `filterTag` locally via a clean helper: filter points by `keepH`,
        -- compute `getPt` BEFORE dropping `pseudoRem` keys, and project base vectors to `H`.
        let H := F_rest ∪ {p'}
        have hH_sub : H ⊆ S₂ :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have hp_not_H : p ∉ H := by
          simp only [H, F_rest, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, not_or]
          refine ⟨fun h ↦ h.1 rfl, fun heq ↦ ?_⟩
          have hlt := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
          have heqd : p.natDegree = p'.natDegree := congrArg Polynomial.natDegree heq
          exact ne_of_lt hlt heqd.symm
        let keepH : (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) → Bool :=
          fun v ↦ decide (∃ q ∈ H, evalPoly x q ≠ 0 ∧ v q = .zero)
        let keepS : (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) → Bool :=
          fun v ↦ decide (∃ q ∈ S, evalPoly x q ≠ 0 ∧ v q = .zero)
        let sPos := signOf ((p.coeff d).eval x)
        let sNeg := sPos.mul (signOf ((-1 : ℝ) ^ d))
        let getPt : (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) → Sign := fun v ↦
          if hq : ∃ q ∈ F_rest, evalPoly x q ≠ 0 ∧ v q = .zero then
            let q := Classical.choose hq
            let k := (evalPoly x q).natDegree
            let t := truncAt q k
            ((signOf ((q.coeff k).eval x)).pow (p.natDegree + 1)).mul (v (pseudoRem p t))
          else
            (sPos.pow (p.natDegree + 1)).mul (v (pseudoRem p p'))
        let projH : (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) →
            (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) :=
          fun v q ↦ if q ∈ H then v q else .zero
        let restrictS : (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) →
            (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) :=
          fun v q ↦ if q ∈ S then v q else .zero
        let setP : Sign → (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) →
            (Polynomial (MvPolynomial (Fin n) ℝ) → Sign) :=
          fun s v ↦ Function.update v p s
        -- Show applying the exact same pipeline (`filterTag` -> `insertMono` -> `map restrictS`
        -- -> `filterPoints keepS`) to `signTableOf S₂ z` yields `signTableOf S z`.
        have hpipeline : ∀ z : Fin n → ℝ,
            (p.coeff d).eval z ≠ 0 →
            (∀ q ∈ S, evalPoly z q ≠ 0 ↔ evalPoly x q ≠ 0) →
            (∀ q ∈ S, ∀ i, signOf ((q.coeff i).eval z) = signOf ((q.coeff i).eval x)) →
            filterPoints keepS
              ((insertMono setP sPos sNeg
                (filterTag keepH getPt projH (signTableOf S₂ z))).map restrictS) =
              signTableOf S z := fun z hz hnz hcs ↦ by
          obtain ⟨hp_ne, hp_d, hp_lc, hp'_eq, hp'_ne, hp'_d, hp'_lc⟩ := hpx_info z hz
          have hsPos_z : signOf ((evalPoly z p).leadingCoeff) = sPos := by
            rw [hp_lc, hcs p hp_mem d]
          have hsNeg_z : (signOf (evalPoly z p).leadingCoeff).mul
              (signOf ((-1 : ℝ) ^ (evalPoly z p).natDegree)) = sNeg := by
            rw [hsPos_z, hp_d]
          have hkeepH_eq : ∀ r : ℝ, keepH (signAt S₂ z r) = true ↔
              ∃ q ∈ H, evalPoly z q ≠ 0 ∧ (evalPoly z q).eval r = 0 := fun r ↦ by
            simp only [keepH, decide_eq_true_eq]
            refine exists_congr fun q ↦ and_congr_right fun hqH ↦ ?_
            have hqS2 : q ∈ S₂ := hH_sub hqH
            have hq_nz : evalPoly z q ≠ 0 ↔ evalPoly x q ≠ 0 := by
              simp only [H, Finset.mem_union, Finset.mem_singleton] at hqH
              rcases hqH with hqR | rfl
              · exact hnz q (Finset.mem_of_mem_erase hqR)
              · exact ⟨fun _ ↦ (hpx_info x hplc).2.2.2.2.1, fun _ ↦ hp'_ne⟩
            rw [hq_nz]
            simp [signAt, hqS2, signOf_eq_zero_iff]
          set rsH := rootList (H.image (evalPoly z))
          have hgetPt_eq : ∀ r ∈ rsH,
              getPt (signAt S₂ z r) = signOf ((evalPoly z p).eval r) := fun r hr ↦ by
            dsimp only [getPt]
            by_cases hq : ∃ q ∈ F_rest, evalPoly x q ≠ 0 ∧ signAt S₂ z r q = .zero
            · rw [dite_eq_left hq]
              set q := Classical.choose hq
              obtain ⟨hqR, hqx_ne, hqz_zero⟩ := Classical.choose_spec hq
              have hqS : q ∈ S := Finset.mem_of_mem_erase hqR
              have hqS2 : q ∈ S₂ := hH_sub (Finset.mem_union_left _ hqR)
              have hqz_ne : evalPoly z q ≠ 0 := (hnz q hqS).mpr hqx_ne
              have hq_root : (evalPoly z q).eval r = 0 := by
                change (if q ∈ S₂ then signOf ((evalPoly z q).eval r)
                  else .zero) = .zero at hqz_zero
                rw [ite_eq_left hqS2] at hqz_zero
                exact signOf_eq_zero_iff.mp hqz_zero
              set k := (evalPoly x q).natDegree
              have hkz_eq : (evalPoly z q).natDegree = k := by
                have hnz_i : ∀ i, (q.coeff i).eval z ≠ 0 ↔ (q.coeff i).eval x ≠ 0 := fun i ↦ by
                  have := hcs q hqS i
                  constructor <;> intro h0 h1
                  · exact h0 (signOf_eq_zero_iff.mp
                      (this.trans (signOf_eq_zero_iff.mpr h1)))
                  · exact h0 (signOf_eq_zero_iff.mp
                      (this.symm.trans (signOf_eq_zero_iff.mpr h1)))
                refine le_antisymm ?_ ?_
                · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
                  simp only [evalPoly, Polynomial.coe_mapRingHom, coeff_map]
                  by_contra h0
                  have hx0 : (evalPoly x q).coeff i ≠ 0 := by
                    simpa [evalPoly, coeff_map] using (hnz_i i).mp h0
                  exact not_lt_of_ge (le_natDegree_of_ne_zero hx0) hi
                · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
                  simp only [evalPoly, Polynomial.coe_mapRingHom, coeff_map]
                  by_contra h0
                  have hz0 : (evalPoly z q).coeff i ≠ 0 := by
                    simpa [evalPoly, coeff_map] using (hnz_i i).mpr h0
                  exact not_lt_of_ge (le_natDegree_of_ne_zero hz0) hi
              have hk_pos : 1 ≤ k := by
                by_contra h0; push Not at h0
                have hdeg0 : (evalPoly z q).natDegree = 0 := by omega
                rw [eq_C_of_natDegree_eq_zero hdeg0, eval_C] at hq_root
                exact hqz_ne (by rw [eq_C_of_natDegree_eq_zero hdeg0, hq_root, map_zero])
              have hck_x : (q.coeff k).eval x ≠ 0 := by
                have hlc_ne := leadingCoeff_ne_zero.mpr hqx_ne
                change (evalPoly x q).coeff k ≠ 0 at hlc_ne
                change (Polynomial.map (MvPolynomial.eval x) q).coeff k ≠ 0 at hlc_ne
                rwa [coeff_map] at hlc_ne
              have hck_z : (q.coeff k).eval z ≠ 0 := fun h0 ↦
                hck_x (signOf_eq_zero_iff.mp
                  ((hcs q hqS k).symm.trans (signOf_eq_zero_iff.mpr h0)))
              have hck_s : signOf ((q.coeff k).eval x) = signOf ((q.coeff k).eval z) :=
                (hcs q hqS k).symm
              set t := truncAt q k
              have htz_eq : evalPoly z t = evalPoly z q :=
                map_truncAt_eq (MvPolynomial.eval z) q k fun i hi ↦ by
                  have := coeff_eq_zero_of_natDegree_lt (by omega : (evalPoly z q).natDegree < i)
                  simpa [evalPoly, coeff_map] using this
              have ht_mem : pseudoRem p t ∈ S₂ := by
                refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqR, ?_⟩)
                refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
                have hk_le : k ≤ q.natDegree := natDegree_map_le
                have ht_deg : 1 ≤ t.natDegree := by
                  have htc : t.coeff k = q.coeff k := by rw [coeff_truncAt, ite_eq_left le_rfl]
                  have hne_c : q.coeff k ≠ 0 := fun h0 ↦ hck_x (by simp [h0])
                  have := le_natDegree_of_ne_zero (by rwa [htc] : t.coeff k ≠ 0)
                  omega
                exact mem_filter.mpr ⟨Finset.mem_image.mpr
                  ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩, ht_deg⟩
              have ht_lc : t.leadingCoeff = q.coeff k :=
                (leadingCoeff_truncAt_eq (fun h0 ↦ hck_x (by simp [h0]))).2
              have hrem := eval_pseudoRem_of_root (MvPolynomial.eval z) p t
                (y := r) (by
                  change (evalPoly z t).eval r = 0
                  rw [htz_eq]; exact hq_root)
              have hrem_s : signAt S₂ z r (pseudoRem p t) =
                  ((signOf ((q.coeff k).eval z)).pow (p.natDegree + 1)).mul
                    (signOf ((evalPoly z p).eval r)) := by
                change (if pseudoRem p t ∈ S₂ then
                  signOf (((pseudoRem p t).map (MvPolynomial.eval z)).eval r) else .zero) = _
                rw [ite_eq_left ht_mem, hrem, ht_lc, signOf_mul, signOf_pow]
                rfl
              rw [hrem_s, hck_s]
              exact Sign.pow_mul_cancel (signOf_eq_zero_iff.not.mpr hck_z) (p.natDegree + 1)
            · rw [dite_eq_right hq]
              obtain ⟨pH, hpH, hpH_ne, hpH_r⟩ := mem_rootList.mp hr
              obtain ⟨q, hqH, rfl⟩ := Finset.mem_image.mp hpH
              have hqp' : q = p' := by
                simp only [H, Finset.mem_union, Finset.mem_singleton] at hqH
                rcases hqH with hqR | rfl
                · exfalso; apply hq
                  exact ⟨q, hqR, (hnz q (Finset.mem_of_mem_erase hqR)).mp hpH_ne, by
                    simp [signAt, hH_sub (Finset.mem_union_left _ hqR), signOf_eq_zero_iff, hpH_r]⟩
                · rfl
              subst hqp'
              have h2d : 2 ≤ d := by
                by_contra hlt; push Not at hlt
                have hd0 : (evalPoly z p').natDegree = 0 := by omega
                rw [eq_C_of_natDegree_eq_zero hd0, eval_C] at hpH_r
                exact hp'_ne (by rw [eq_C_of_natDegree_eq_zero hd0, hpH_r, map_zero])
              have hdp_mem : pseudoRem p p' ∈ S₂ :=
                Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [F₂_dp, h2d]))
              have hp'_lc_mv : p'.leadingCoeff = (d : MvPolynomial (Fin n) ℝ) * p.coeff d := by
                have hc : p'.coeff (d - 1) = (d : MvPolynomial (Fin n) ℝ) * p.coeff d := by
                  rw [show p' = p.derivative from rfl, coeff_derivative, Nat.sub_add_cancel hd_pos,
                    Nat.cast_sub hd_pos, Nat.cast_one, sub_add_cancel]; ring
                have hp_lc0 : p.coeff d ≠ 0 := by
                  have hp_ne : p ≠ 0 := fun h0 ↦ by
                    have := hp_deg'; rw [h0, natDegree_zero] at this; omega
                  have hlc_ne := leadingCoeff_ne_zero.mpr hp_ne
                  rwa [leadingCoeff, hp_deg'] at hlc_ne
                have hcn : p'.coeff (d - 1) ≠ 0 := by
                  rw [hc]; intro hz0
                  exact hp_lc0 ((mul_eq_zero.mp hz0).resolve_left (Nat.cast_ne_zero.mpr (by omega)))
                have hd_eq : p'.natDegree = d - 1 :=
                  le_antisymm ((Polynomial.natDegree_derivative_le p).trans (by omega))
                    (le_natDegree_of_ne_zero hcn)
                rw [leadingCoeff, hd_eq, hc]
              have hlc_sign : signOf (p'.leadingCoeff.eval z) = sPos := by
                rw [hp'_lc_mv, map_mul, map_natCast, signOf_mul,
                  signOf_eq_pos_iff.mpr (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < d)]
                have hcs' : signOf ((p.coeff d).eval z) = sPos := hcs p hp_mem d
                rw [hcs']; cases sPos <;> rfl
              have hrem := eval_pseudoRem_of_root (MvPolynomial.eval z) p p' hpH_r
              have hrem_s : signAt S₂ z r (pseudoRem p p') =
                  (sPos.pow (p.natDegree + 1)).mul (signOf ((evalPoly z p).eval r)) := by
                change (if pseudoRem p p' ∈ S₂ then
                  signOf (((pseudoRem p p').map (MvPolynomial.eval z)).eval r) else .zero) = _
                rw [ite_eq_left hdp_mem, hrem, signOf_mul, signOf_pow, hlc_sign]
                rfl
              rw [hrem_s]
              exact Sign.pow_mul_cancel hplc_ne (p.natDegree + 1)
          -- 1. `filterTag` produces `tableOfTag (signAt H z) (signOf ∘ evalPoly z p) rsH`.
          have hproj_eq : ∀ y, projH (signAt S₂ z y) = signAt H z y := fun y ↦ by
            funext q; by_cases hq : q ∈ H
            · simp [projH, signAt, hq, hH_sub hq]
            · simp [projH, signAt, hq]
          have hconstH : ConstOff (signAt H z) rsH := fun a b hno ↦ by
            funext q; by_cases hq : q ∈ H
            · simp only [signAt, hq, ↓reduceIte]
              by_cases hq0 : evalPoly z q = 0
              · simp [hq0]
              · exact signOf_poly_eq_of_no_root fun y hy hy0 ↦
                  hno y (mem_rootList.mpr
                    ⟨evalPoly z q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, hq0, hy0⟩) hy
            · simp [signAt, hq]
          have hrs_filt : (rootList (S₂.image (evalPoly z))).filter
              (fun r ↦ keepH (signAt S₂ z r)) = rsH := by
            refine list_eq_of_pairwise_lt
              ((pairwise_lt_rootList _).filter _) (pairwise_lt_rootList _) fun r ↦ ?_
            simp only [List.mem_filter, hkeepH_eq, mem_rootList, Finset.mem_image, rsH]
            constructor
            · rintro ⟨_, q, hqH, hqne, hqr⟩; exact ⟨evalPoly z q, ⟨q, hqH, rfl⟩, hqne, hqr⟩
            · rintro ⟨_, ⟨q, hqH, rfl⟩, hqne, hqr⟩
              exact ⟨⟨evalPoly z q, ⟨q, hH_sub hqH, rfl⟩, hqne, hqr⟩, q, hqH, hqne, hqr⟩
          have hfilt_eq : filterTag keepH getPt projH (signTableOf S₂ z) =
              tableOfTag (signAt H z) (fun y ↦ signOf ((evalPoly z p).eval y)) rsH := by
            have h := filterTag_tableOfPts (signAt S₂ z) keepH getPt projH
              (fun y ↦ signOf ((evalPoly z p).eval y)) (pairwise_lt_rootList _)
              (by rw [hrs_filt]; intro a b hno; dsimp only
                  rw [hproj_eq a, hproj_eq b]; exact hconstH a b hno)
              (fun r _ hr ↦ hgetPt_eq r (hrs_filt ▸ List.mem_filter.mpr
                ⟨by
                  obtain ⟨q, hqH, hqne, hqr⟩ := (hkeepH_eq r).mp hr
                  exact mem_rootList.mpr
                    ⟨evalPoly z q, Finset.mem_image.mpr ⟨q, hH_sub hqH, rfl⟩, hqne, hqr⟩, hr⟩))
            rw [signTableOf, h, hrs_filt]
            congr 1; funext y; exact hproj_eq y
          -- 2. `insertMono` inserts all roots of `evalPoly z p`.
          have hnoderiv : ∀ y : ℝ, y ∉ rsH → (evalPoly z p).derivative.eval y ≠ 0 :=
            fun y hy hy0 ↦ hy (mem_rootList.mpr
              ⟨evalPoly z p', Finset.mem_image.mpr ⟨p', Finset.mem_union_right _
                (Finset.mem_singleton_self p'), rfl⟩, hp'_ne, by rwa [hp'_eq]⟩)
          obtain ⟨rs', hrs'_sort, hrs'_mem, hrs'_eq⟩ :=
            insertMono_tableOfPts (signAt H z) (evalPoly z p) setP hp_ne
              (pairwise_lt_rootList _) hconstH hnoderiv
          rw [hfilt_eq, ← hsPos_z, ← hsNeg_z, hrs'_eq]
          -- 3. `SignTable.map restrictS` yields `tableOfPts (signAt S z) rs'`.
          have hfn_S : ∀ y, restrictS (setP (signOf ((evalPoly z p).eval y)) (signAt H z y)) =
              signAt S z y := fun y ↦ by
            funext q
            by_cases hqp : q = p
            · subst hqp; simp [restrictS, setP, signAt, hp_mem]
            · by_cases hqS : q ∈ S
              · have hqH : q ∈ H := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqp, hqS⟩)
                simp [restrictS, setP, signAt, hqp, hqS, hqH]
              · simp [restrictS, signAt, hqS]
          have hmap_eq : (tableOfPts (fun y ↦ setP (signOf ((evalPoly z p).eval y))
              (signAt H z y)) rs').map restrictS = tableOfPts (signAt S z) rs' := by
            have haux : ∀ (f : ℝ → Polynomial (MvPolynomial (Fin n) ℝ) → Sign) a bs,
                (tableOfPtsAux f a bs).map (fun u ↦ (restrictS u.1, restrictS u.2)) =
                  tableOfPtsAux (fun y ↦ restrictS (f y)) a bs := fun f a bs ↦ by
              induction bs generalizing a with
              | nil => rfl
              | cons b bs ih => simp [tableOfPtsAux, ih]
            cases rs' with
            | nil => simp [tableOfPts, SignTable.map, hfn_S]
            | cons r rs0 => simp [tableOfPts, SignTable.map, haux, hfn_S]
          rw [hmap_eq]
          -- 4. `filterPoints keepS` drops roots of `p'` outside `S.image (evalPoly z)`.
          have hrs'_filt : rs'.filter (fun r ↦ keepS (signAt S z r)) =
              rootList (S.image (evalPoly z)) := by
            refine list_eq_of_pairwise_lt
              (hrs'_sort.filter _) (pairwise_lt_rootList _) fun r ↦ ?_
            simp only [List.mem_filter, hrs'_mem, keepS, decide_eq_true_eq, mem_rootList,
              Finset.mem_image]
            constructor
            · rintro ⟨_, q, hqS, hqx, hqz⟩
              exact ⟨evalPoly z q, ⟨q, hqS, rfl⟩, (hnz q hqS).mpr hqx,
                by simpa [signAt, hqS, signOf_eq_zero_iff] using hqz⟩
            · rintro ⟨_, ⟨q, hqS, rfl⟩, hqne, hqr⟩
              refine ⟨?_, q, hqS, (hnz q hqS).mp hqne,
                by simp [signAt, hqS, signOf_eq_zero_iff, hqr]⟩
              by_cases hqp : q = p
              · subst hqp; exact Or.inr hqr
              · left; exact ⟨evalPoly z q,
                  ⟨q, Finset.mem_union_left {p'} (Finset.mem_erase.mpr ⟨hqp, hqS⟩), rfl⟩,
                  hqne, hqr⟩
          have hconstS : ConstOff (signAt S z) (rootList (S.image (evalPoly z))) := fun a b hno ↦ by
            funext q; by_cases hq : q ∈ S
            · simp only [signAt, hq, ↓reduceIte]
              by_cases hq0 : evalPoly z q = 0
              · simp [hq0]
              · exact signOf_poly_eq_of_no_root fun y hy hy0 ↦
                  hno y (mem_rootList.mpr
                    ⟨evalPoly z q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, hq0, hy0⟩) hy
            · simp [signAt, hq]
          rw [filterPoints_tableOfPts (signAt S z) keepS hrs'_sort (by rwa [hrs'_filt]), hrs'_filt]
          rfl
        rw [← hpipeline x hplc (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl),
          ← hpipeline x' hplc' (fun q hq ↦ (heval_zero_iff q hq).symm.not)
            (fun q hq i ↦ (hcoeff_eq q hq i).symm), hG₂_eq]

/-- Quantifier-free semi-algebraic formulas in `n` real variables. -/
inductive SAFormula : ℕ → Type where
  | zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : SAFormula n
  | pos {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : SAFormula n
  | not {n : ℕ} (φ : SAFormula n) : SAFormula n
  | and {n : ℕ} (φ ψ : SAFormula n) : SAFormula n
  | or {n : ℕ} (φ ψ : SAFormula n) : SAFormula n

/-- Truth evaluation of an `SAFormula n` at `x : Fin n → ℝ`. -/
noncomputable def SAFormula.eval {n : ℕ} : SAFormula n → (Fin n → ℝ) → Prop
  | .zero p, x => p.eval x = 0
  | .pos p, x => 0 < p.eval x
  | .not φ, x => ¬ φ.eval x
  | .and φ ψ, x => φ.eval x ∧ ψ.eval x
  | .or φ ψ, x => φ.eval x ∨ ψ.eval x

/-- Convenience constructors for `SAFormula`. -/
noncomputable def SAFormula.tt {n : ℕ} : SAFormula n := .zero 0
/-- False semi-algebraic formula. -/
noncomputable def SAFormula.ff {n : ℕ} : SAFormula n := .not .tt
/-- Strict-inequality atomic semi-algebraic formula `p < 0`. -/
noncomputable def SAFormula.lt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : SAFormula n := .pos (-p)
/-- Non-strict inequality atomic semi-algebraic formula `p ≤ 0`. -/
noncomputable def SAFormula.le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : SAFormula n :=
  .or (.lt p) (.zero p)
/-- Non-strict inequality atomic semi-algebraic formula `p ≥ 0`. -/
noncomputable def SAFormula.ge {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : SAFormula n :=
  .or (.pos p) (.zero p)
/-- Equality atomic semi-algebraic formula `p = q`. -/
noncomputable def SAFormula.eq {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) : SAFormula n :=
  .zero (p - q)
/-- Binary inequality atomic semi-algebraic formula `p ≤ q`. -/
noncomputable def SAFormula.le₂ {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) : SAFormula n :=
  .le (p - q)

/-- Conjunction of a list of semi-algebraic formulas. -/
noncomputable def SAFormula.andList {n : ℕ} : List (SAFormula n) → SAFormula n
  | [] => .tt
  | φ :: φs => .and φ (andList φs)

/-- Disjunction of a list of semi-algebraic formulas. -/
noncomputable def SAFormula.orList {n : ℕ} : List (SAFormula n) → SAFormula n
  | [] => .ff
  | φ :: φs => .or φ (orList φs)

/-- Atomic formula asserting `sign(p) = s`. -/
noncomputable def SAFormula.signEq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Sign → SAFormula n
  | .neg => .lt p
  | .zero => .zero p
  | .pos => .pos p

theorem SAFormula.eval_andList {n : ℕ} (φs : List (SAFormula n)) (x : Fin n → ℝ) :
    (SAFormula.andList φs).eval x ↔ ∀ φ ∈ φs, φ.eval x := by
  induction φs with
  | nil => simp [andList, tt, eval]
  | cons φ φs ih => simp [andList, eval, ih]

theorem SAFormula.eval_orList {n : ℕ} (φs : List (SAFormula n)) (x : Fin n → ℝ) :
    (SAFormula.orList φs).eval x ↔ ∃ φ ∈ φs, φ.eval x := by
  induction φs with
  | nil => simp [orList, ff, tt, eval]
  | cons φ φs ih => simp [orList, eval, ih]

theorem SAFormula.eval_signEq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Sign) (x : Fin n → ℝ) :
    (SAFormula.signEq p s).eval x ↔ signOf (p.eval x) = s := by
  cases s <;> simp [signEq, lt, eval, signOf_eq_neg_iff, signOf_eq_zero_iff, signOf_eq_pos_iff]

/-- Finite set of all polynomials appearing in an `SAFormula`. -/
noncomputable def SAFormula.polys {n : ℕ} : SAFormula n → Finset (MvPolynomial (Fin n) ℝ)
  | .zero p => {p}
  | .pos p => {p}
  | .not φ => φ.polys
  | .and φ ψ => φ.polys ∪ ψ.polys
  | .or φ ψ => φ.polys ∪ ψ.polys

/-- Truth of `φ` at `x` depends only on the signs of `φ.polys` at `x`. -/
theorem SAFormula.eval_congr_signs {n : ℕ} (φ : SAFormula n) {x x' : Fin n → ℝ}
    (h : ∀ p ∈ φ.polys, signOf (p.eval x) = signOf (p.eval x')) :
    φ.eval x ↔ φ.eval x' := by
  induction φ with
  | zero p =>
    have hp := h p (by simp [polys])
    simp only [eval, ← signOf_eq_zero_iff, hp]
  | pos p =>
    have hp := h p (by simp [polys])
    simp only [eval, ← signOf_eq_pos_iff, hp]
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ihψ fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | or φ ψ ihφ ihψ =>
    exact or_congr
      (ihφ fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ihψ fun p hp ↦ h p (Finset.mem_union_right _ hp))

/-- **Tarski–Seidenberg Quantifier Elimination (single existential variable)**:
for every quantifier-free semi-algebraic formula `φ` in `n + 1` real variables,
there exists a quantifier-free formula `ψ` in `n` real variables equivalent to
`∃ y : ℝ, φ(y, x)`. -/
@[main_result, folklore]
theorem tarski_seidenberg_qe_step {n : ℕ} (φ : SAFormula (n + 1)) :
    ∃ ψ : SAFormula n, ∀ x : Fin n → ℝ,
      ψ.eval x ↔ ∃ y : ℝ, φ.eval (Fin.cons y x) := by
  classical
  let F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
    φ.polys.image (MvPolynomial.finSuccEquiv ℝ n)
  obtain ⟨G, hG⟩ := exists_signTable_det F
  -- Enumerate all realizable sign assignments `τ : G → Sign` where `∃ y, φ(y, x)` holds.
  let tauFormula : (G → Sign) → SAFormula n := fun τ ↦
    SAFormula.andList (G.attach.toList.map fun g ↦ SAFormula.signEq g.1 (τ g))
  have htau_eval : ∀ (τ : G → Sign) (x : Fin n → ℝ),
      (tauFormula τ).eval x ↔ ∀ g : G, signOf (g.1.eval x) = τ g := fun τ x ↦ by
    simp only [tauFormula, SAFormula.eval_andList, List.mem_map, Finset.mem_toList,
      Finset.mem_attach, true_and]
    constructor
    · intro h g; exact (SAFormula.eval_signEq g.1 (τ g) x).mp (h _ ⟨g, rfl⟩)
    · rintro h _ ⟨g, rfl⟩; exact (SAFormula.eval_signEq g.1 (τ g) x).mpr (h g)
  have : Fintype Sign :=
    Fintype.ofList [.neg, .zero, .pos] (fun s ↦ by cases s <;> simp)
  let realizable : Finset (G → Sign) :=
    Finset.univ.filter fun τ ↦
      ∃ x : Fin n → ℝ, (∀ g : G, signOf (g.1.eval x) = τ g) ∧ ∃ y : ℝ, φ.eval (Fin.cons y x)
  refine ⟨SAFormula.orList (realizable.toList.map tauFormula), fun x ↦ ?_⟩
  simp only [SAFormula.eval_orList, List.mem_map, Finset.mem_toList, exists_exists_and_eq_and,
    htau_eval]
  constructor
  · rintro ⟨τ, hτ_mem, hτ_x⟩
    obtain ⟨_, x', hτ_x', y', hy'⟩ := mem_filter.mp hτ_mem
    have htab : signTableOf F x = signTableOf F x' :=
      hG x x' fun g hg ↦ (hτ_x ⟨g, hg⟩).trans (hτ_x' ⟨g, hg⟩).symm
    have hcov' : CoversRoots (F.image (evalPoly x')) (rootList (F.image (evalPoly x'))) :=
      coversRoots_rootList _
    have hconst' : ConstOff (signAt F x') (rootList (F.image (evalPoly x'))) :=
      fun a b hno ↦ by
        funext q; by_cases hq : q ∈ F
        · simp only [signAt, hq, ↓reduceIte]
          by_cases hq0 : evalPoly x' q = 0
          · simp [hq0]
          · exact signOf_poly_eq_of_no_root fun z hz hz0 ↦
              hno z (hcov' (evalPoly x' q) (Finset.mem_image.mpr ⟨q, hq, rfl⟩) hq0 z hz0) hz
        · simp [signAt, hq]
    obtain ⟨s, hs_mem', hs_eq'⟩ := exists_mem_tableOfPts_of_constOff
      (pairwise_lt_rootList _) hconst' y'
    have hs_mem : s ∈ (signTableOf F x).toList := by rw [htab]; exact hs_mem'
    obtain ⟨y, hy_eq⟩ := mem_tableOfPts_exists (signAt F x) (rootList (F.image (evalPoly x))) hs_mem
    refine ⟨y, (φ.eval_congr_signs (x := Fin.cons y' x') (x' := Fin.cons y x) fun r hr ↦ ?_).mp hy'⟩
    have hq_mem : MvPolynomial.finSuccEquiv ℝ n r ∈ F := Finset.mem_image.mpr ⟨r, hr, rfl⟩
    have hs_q := congrFun (hy_eq.trans hs_eq') (MvPolynomial.finSuccEquiv ℝ n r)
    simp only [signAt, hq_mem, ↓reduceIte, evalPoly] at hs_q
    rw [MvPolynomial.eval_eq_eval_mv_eval' x' y' r, MvPolynomial.eval_eq_eval_mv_eval' x y r]
    exact hs_q.symm
  · intro hex
    let τ : G → Sign := fun g ↦ signOf (g.1.eval x)
    exact ⟨τ, mem_filter.mpr ⟨Finset.mem_univ τ, x, fun _ ↦ rfl, hex⟩, fun _ ↦ rfl⟩

/-- Cast an `SAFormula` along a propositional dimension equality. -/
noncomputable def SAFormula.castDim {m₁ m₂ : ℕ} (h : m₁ = m₂) (φ : SAFormula m₁) : SAFormula m₂ :=
  h ▸ φ

theorem SAFormula.eval_castDim {m₁ m₂ : ℕ} (h : m₁ = m₂) (φ : SAFormula m₁)
    (v : Fin m₂ → ℝ) :
    (φ.castDim h).eval v ↔ φ.eval (fun i ↦ v (Fin.cast h i)) := by
  subst h; rfl

/-- **Full Tarski–Seidenberg Quantifier Elimination (arbitrary block of existential variables)**:
eliminates `∃ z : Fin k → ℝ` from any `SAFormula (k + n)`. -/
@[main_result, folklore]
theorem tarski_seidenberg_qe {n : ℕ} : ∀ (k : ℕ) (φ : SAFormula (k + n)),
    ∃ ψ : SAFormula n, ∀ x : Fin n → ℝ,
      ψ.eval x ↔ ∃ z : Fin k → ℝ, φ.eval (Fin.append z x)
  | 0, φ => by
    refine ⟨φ.castDim (Nat.zero_add n), fun x ↦ ?_⟩
    rw [SAFormula.eval_castDim]
    constructor
    · intro h; refine ⟨Fin.elim0, ?_⟩
      have heq : (fun i : Fin (0 + n) ↦ x (Fin.cast (Nat.zero_add n) i)) =
          Fin.append (Fin.elim0 : Fin 0 → ℝ) x := by
        funext i; simp [Fin.append, Fin.addCases]
      rwa [← heq]
    · rintro ⟨z, hz⟩
      have heq : (fun i : Fin (0 + n) ↦ x (Fin.cast (Nat.zero_add n) i)) =
          Fin.append z x := by
        funext i; simp [Fin.append, Fin.addCases]
      rwa [heq]
  | k + 1, φ => by
    let φ' : SAFormula ((k + n) + 1) := φ.castDim (Nat.succ_add k n)
    have hcast : ∀ (y : ℝ) (u : Fin (k + n) → ℝ),
        φ'.eval (Fin.cons (α := fun _ ↦ ℝ) y u) ↔
          φ.eval (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) y u (Fin.cast (Nat.succ_add k n) i)) :=
      fun y u ↦ SAFormula.eval_castDim (Nat.succ_add k n) φ (Fin.cons (α := fun _ ↦ ℝ) y u)
    obtain ⟨ψ₁, hψ₁⟩ := tarski_seidenberg_qe_step φ'
    obtain ⟨ψ₂, hψ₂⟩ := tarski_seidenberg_qe k ψ₁
    refine ⟨ψ₂, fun x ↦ (hψ₂ x).trans ?_⟩
    have happ_cons : ∀ (y : ℝ) (z' : Fin k → ℝ),
        (fun i : Fin (k + 1 + n) ↦
          Fin.cons (α := fun _ ↦ ℝ) y (Fin.append z' x) (Fin.cast (Nat.succ_add k n) i)) =
        Fin.append (Fin.cons (α := fun _ ↦ ℝ) y z') x := fun y z' ↦ by
      funext i
      by_cases h0 : i.val = 0
      · have hi : Fin.cast (Nat.succ_add k n) i = 0 := Fin.ext h0
        rw [hi, Fin.cons_zero]
        have h0_lt : i.val < k + 1 := by omega
        simp only [Fin.append, Fin.addCases, dite_eq_left h0_lt]
        rw [show i.castLT h0_lt = 0 from Fin.ext h0, Fin.cons_zero]
      · have hi : Fin.cast (Nat.succ_add k n) i =
            Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi, Fin.cons_succ]
        by_cases hlt : i.val < k + 1
        · simp only [Fin.append, Fin.addCases, dite_eq_left hlt,
            dite_eq_left (by omega : i.val - 1 < k)]
          have hcast : i.castLT hlt = Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hcast, Fin.cons_succ]; rfl
        · simp only [Fin.append, Fin.addCases, dite_eq_right hlt,
            dite_eq_right (by omega : ¬ (i.val - 1 < k))]
          let j : Fin (k + n) := ⟨i.val - 1, by omega⟩
          have hj_ge : k ≤ (Fin.cast (Nat.add_comm k n) j).val := by
            simp only [Fin.val_cast, j]; omega
          have hi_ge : k + 1 ≤ (Fin.cast (Nat.add_comm (k + 1) n) i).val := by
            simp only [Fin.val_cast]; omega
          have hsub :
              (Fin.subNat k (Fin.cast (Nat.add_comm k n) j) hj_ge).val =
              (Fin.subNat (k + 1) (Fin.cast (Nat.add_comm (k + 1) n) i) hi_ge).val := by
            simp only [Fin.val_subNat, Fin.val_cast, j]; omega
          convert congrArg x (Fin.ext hsub)
          · simp only [Fin.cast_mk, Fin.subNat_mk, Fin.natAdd_mk, eq_rec_constant]
            exact congrArg x (Fin.ext (by simp [j]))
          · simp
    constructor
    · rintro ⟨z', hz'⟩
      obtain ⟨y, hy⟩ := (hψ₁ (Fin.append z' x)).mp hz'
      refine ⟨Fin.cons y z', ?_⟩
      rw [← happ_cons y z']
      exact (hcast y (Fin.append z' x)).mp hy
    · rintro ⟨z, hz⟩
      refine ⟨Fin.tail z, (hψ₁ (Fin.append (Fin.tail z) x)).mpr ⟨z 0, ?_⟩⟩
      exact (hcast (z 0) (Fin.append (Fin.tail z) x)).mpr (by
        have hz_eq : Fin.cons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
        rw [happ_cons (z 0) (Fin.tail z), hz_eq]
        exact hz)

/-- Convert an `SAFormula n` to DNF (disjunction of conjunctions of signed polynomial atoms). -/
def SAFormula.toDNF {n : ℕ} : SAFormula n → List (List (MvPolynomial (Fin n) ℝ × Sign))
  | .zero p => [[(p, .zero)]]
  | .pos p => [[(p, .pos)]]
  | .or φ ψ => φ.toDNF ++ ψ.toDNF
  | .and φ ψ => φ.toDNF.flatMap fun c₁ ↦ ψ.toDNF.map fun c₂ ↦ c₁ ++ c₂
  | .not φ =>
    let rec negDNF : List (List (MvPolynomial (Fin n) ℝ × Sign)) →
        List (List (MvPolynomial (Fin n) ℝ × Sign))
      | [] => [[]]
      | c :: cs =>
        let negC := c.flatMap fun ⟨p, s⟩ ↦
          match s with
          | .zero => [(p, .neg), (p, .pos)]
          | .pos => [(p, .neg), (p, .zero)]
          | .neg => [(p, .zero), (p, .pos)]
        negC.flatMap fun a ↦ (negDNF cs).map fun c' ↦ a :: c'
    negDNF φ.toDNF

theorem SAFormula.eval_toDNF {n : ℕ} (φ : SAFormula n) (x : Fin n → ℝ) :
    φ.eval x ↔ ∃ c ∈ φ.toDNF, ∀ a ∈ c, signOf (a.1.eval x) = a.2 := by
  have hneg : ∀ (d : List (List (MvPolynomial (Fin n) ℝ × Sign))),
      (¬ ∃ c ∈ d, ∀ a ∈ c, signOf (a.1.eval x) = a.2) ↔
      ∃ c ∈ (SAFormula.toDNF.negDNF d), ∀ a ∈ c, signOf (a.1.eval x) = a.2 := by
    intro d; induction d with
    | nil => simp [SAFormula.toDNF.negDNF]
    | cons c cs ih =>
      simp only [List.mem_cons, exists_eq_or_imp, not_or, not_forall, SAFormula.toDNF.negDNF,
        List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨⟨⟨p, s⟩, hps, hne⟩, hcs⟩
        obtain ⟨c', hc', hc'_ok⟩ := ih.mp hcs
        have halt : ∃ s' : Sign, s' ≠ s ∧ signOf (p.eval x) = s' :=
          ⟨signOf (p.eval x), hne, rfl⟩
        obtain ⟨s', hs'_ne, hs'_eq⟩ := halt
        refine ⟨(p, s') :: c', ⟨(p, s'), ?_, c', hc', rfl⟩, ?_⟩
        · exact ⟨(p, s), hps, by cases s <;> cases s' <;> simp_all⟩
        · intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
          · exact hs'_eq
          · exact hc'_ok a ha'
      · rintro ⟨_, ⟨⟨p, s'⟩, ⟨⟨p₀, s⟩, hps, hs'⟩, c', hc', rfl⟩, hall⟩
        refine ⟨?_, ih.mpr ⟨c', hc', fun a ha ↦ hall a (List.mem_cons_of_mem _ ha)⟩⟩
        have heq : p = p₀ ∧ s' ≠ s := by cases s <;> cases s' <;> simp_all
        refine ⟨(p₀, s), hps, ?_⟩
        rw [← heq.1, hall (p, s') (by simp)]
        exact heq.2
  induction φ with
  | zero p => simp [toDNF, eval, signOf_eq_zero_iff]
  | pos p => simp [toDNF, eval, signOf_eq_pos_iff]
  | not φ ih => exact (not_congr ih).trans (hneg φ.toDNF)
  | or φ ψ ihφ ihψ =>
    simp only [eval, toDNF, List.mem_append, ihφ, ihψ]
    constructor
    · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩) <;> exact ⟨c, by simp [hc], h⟩
    · rintro ⟨c, hc | hc, h⟩ <;> [left; right] <;> exact ⟨c, hc, h⟩
  | and φ ψ ihφ ihψ =>
    simp only [eval, toDNF, List.mem_flatMap, List.mem_map, ihφ, ihψ]
    constructor
    · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
      exact ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha ↦ by
        rcases List.mem_append.mp ha with h | h
        · exact h₁ a h
        · exact h₂ a h⟩
    · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
      exact ⟨⟨c₁, hc₁, fun a ha ↦ hall a (List.mem_append_left _ ha)⟩,
             ⟨c₂, hc₂, fun a ha ↦ hall a (List.mem_append_right _ ha)⟩⟩

/-- Every function `f : ℝ → ℝ` whose graph on `(0, 1]` is definable by a quantifier-free
`SAFormula 2` (in `![w, l]`) satisfies a single nonzero bivariate polynomial equation
`bivEval P l (f l) = 0` for all `l ∈ (0, 1]`. -/
theorem algebraic_of_sa_graph {f : ℝ → ℝ} {ψ : SAFormula 2}
    (hdef : ∀ l w : ℝ, ψ.eval ![w, l] ↔ 0 < l ∧ l ≤ 1 ∧ w = f l) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ l ∈ Set.Ioo (0 : ℝ) 1, bivEval P l (f l) = 0 := by
  classical
  let eqPolys : Finset (MvPolynomial (Fin 2) ℝ) :=
    (ψ.toDNF.flatMap fun c ↦ c.filterMap fun a ↦
      if a.2 = .zero ∧ a.1 ≠ 0 then some a.1 else none).toFinset
  have hev_mem : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∃ p ∈ eqPolys, p.eval ![f l, l] = 0 := by
    intro l hl
    have hsat : ψ.eval ![f l, l] := (hdef l (f l)).mpr ⟨hl.1, hl.2.le, rfl⟩
    obtain ⟨c, hc_mem, hc_ok⟩ := (ψ.eval_toDNF ![f l, l]).mp hsat
    by_contra hnone
    push Not at hnone
    -- If `c` has no nonzero equality atom, `{w | ∀ a ∈ c, sgn(a(w,l)) = a.2}` is open!
    have hopen : IsOpen {w : ℝ | ∀ a ∈ c, signOf (a.1.eval ![w, l]) = a.2} := by
      have hsub : {w : ℝ | ∀ a ∈ c, signOf (a.1.eval ![w, l]) = a.2} =
          ⋂ a ∈ c.toFinset, {w : ℝ | signOf (a.1.eval ![w, l]) = a.2} := by ext w; simp
      rw [hsub]
      refine isOpen_biInter_finset fun a ha ↦ ?_
      have ha_ok := hc_ok a (List.mem_toFinset.mp ha)
      have hcont : Continuous (fun w : ℝ ↦ a.1.eval ![w, l]) := by
        have hvec : Continuous (fun w : ℝ ↦ (![w, l] : Fin 2 → ℝ)) :=
          continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
        have hce : Continuous (fun v : Fin 2 → ℝ ↦ a.1.eval v) := by
          have : (fun v : Fin 2 → ℝ ↦ a.1.eval v) =
              fun v ↦ ∑ m ∈ a.1.support, a.1.coeff m * ∏ i ∈ m.support, v i ^ m i := by
            funext v; rw [MvPolynomial.eval_eq]
          rw [this]
          exact continuous_finsetSum _ fun m _ ↦
            continuous_const.mul
              (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (m i))
        exact hce.comp hvec
      cases hs : a.2 with
      | zero =>
        by_cases ha0 : a.1 = 0
        · convert isOpen_univ; simp [ha0, signOf_zero]
        · exfalso
          have hmem : a.1 ∈ eqPolys := List.mem_toFinset.mpr
            (List.mem_flatMap.mpr ⟨c, hc_mem, List.mem_filterMap.mpr ⟨a, List.mem_toFinset.mp ha,
              by simp [hs, ha0]⟩⟩)
          exact hnone a.1 hmem (signOf_eq_zero_iff.mp (ha_ok.trans hs))
      | pos =>
        simpa [signOf_eq_pos_iff] using isOpen_lt continuous_const hcont
      | neg =>
        simpa [signOf_eq_neg_iff] using isOpen_lt hcont continuous_const
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (f l) hc_ok
    have hmem : f l + ε / 2 ∈ Metric.ball (f l) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    have hsat' : ψ.eval ![f l + ε / 2, l] := (ψ.eval_toDNF _).mpr ⟨c, hc_mem, hball hmem⟩
    have := ((hdef l (f l + ε / 2)).mp hsat').2.2
    linarith
  let Pmv : MvPolynomial (Fin 2) ℝ := ∏ p ∈ eqPolys, p
  have hPmv_ne : Pmv ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hp)
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hc
    split_ifs at ha with h
    cases ha; exact h.2
  let e1 : MvPolynomial (Fin 1) ℝ ≃+* ℝ[X] :=
    (MvPolynomial.finSuccEquiv ℝ 0).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)))
  let toBiv : MvPolynomial (Fin 2) ℝ ≃+* ℝ[X][X] :=
    (MvPolynomial.finSuccEquiv ℝ 1).toRingEquiv.trans (Polynomial.mapEquiv e1)
  let P : ℝ[X][X] := toBiv Pmv
  have hP_ne : P ≠ 0 := (map_ne_zero_iff toBiv toBiv.injective).mpr hPmv_ne
  refine ⟨P, hP_ne, fun l hl ↦ ?_⟩
  obtain ⟨p, hp, hpe⟩ := hev_mem l hl
  have hzero : Pmv.eval ![f l, l] = 0 := by
    rw [map_prod]; exact Finset.prod_eq_zero hp hpe
  have hmap_eq : bivEval P l (f l) = Pmv.eval ![f l, l] := by
    have h1 := MvPolynomial.eval_eq_eval_mv_eval' ![l] (f l) Pmv
    have hcons : Fin.cons (f l) (![l] : Fin 1 → ℝ) = ![f l, l] := by
      funext i; fin_cases i <;> rfl
    rw [hcons] at h1
    rw [h1]
    have he1_ev : ∀ q : MvPolynomial (Fin 1) ℝ,
        Polynomial.eval l (e1 q) = MvPolynomial.eval ![l] q := fun q ↦ by
      have hq := MvPolynomial.eval_eq_eval_mv_eval' (Fin.elim0 : Fin 0 → ℝ) l q
      have hc0 : Fin.cons l (Fin.elim0 : Fin 0 → ℝ) = ![l] := by funext i; fin_cases i; rfl
      rw [hc0] at hq; rw [hq]
      change Polynomial.eval l (Polynomial.map
        (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).toRingHom (MvPolynomial.finSuccEquiv ℝ 0 q)) = _
      congr 1; apply Polynomial.ext; intro i
      simp only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      change (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)) _ = MvPolynomial.eval Fin.elim0 _
      rw [MvPolynomial.isEmptyRingEquiv_apply ℝ (Fin 0), MvPolynomial.eval_eq]
      by_cases h0 : (0 : Fin 0 →₀ ℕ) ∈ ((MvPolynomial.finSuccEquiv ℝ 0 q).coeff i).support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm; exact absurd (Subsingleton.elim m 0) hm
        · intro h; exact absurd h0 h
      · rw [MvPolynomial.notMem_support_iff.mp h0]
        symm; exact Finset.sum_eq_zero fun m hm ↦ by
          rw [Subsingleton.elim m 0] at hm; exact absurd hm h0
    unfold bivEval P toBiv
    change Polynomial.eval (f l) (Polynomial.map (Polynomial.evalRingHom l)
      (Polynomial.map e1.toRingHom (MvPolynomial.finSuccEquiv ℝ 1 Pmv))) = _
    congr 1; apply Polynomial.ext; intro i
    simp only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coe_evalRingHom]
    exact he1_ev _
  rw [hmap_eq, hzero]

/-- **Unconditional algebraicity of Shapley discounted values** (discharges `halg` for EVERY
finite zero-sum stochastic game `G` with zero extra hypotheses!):
via the saddle-point characterization + Banach fixed-point uniqueness + Cohen–Hörmander
Tarski–Seidenberg quantifier elimination.
Adapted from [bewleykohlberg1976]; differs from the cited statement in formalization scope. -/
@[main_result, cite bewleykohlberg1976
  "Theorem 1 (Semi-algebraicity of discounted value)" (relation := adapted), nolint unusedArguments]
theorem discVal_algebraic {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty S] [Nonempty A] [Nonempty B] (G : StochGame S A B) (s₀ : S) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ l ∈ Set.Ioo (0 : ℝ) 1, bivEval P l (discVal G l s₀) = 0 := by
  classical
  let eS := Fintype.equivFin S
  let eA := Fintype.equivFin A
  let eB := Fintype.equivFin B
  set m := Fintype.card S
  set nA := Fintype.card A
  set nB := Fintype.card B
  set k := m + m * nA + m * nB
  -- Variable layout in `Fin (k + 2)`:
  --   `vIdx s`    ∈ `[0, m)`
  --   `xIdx s a`  ∈ `[m, m + m * nA)`
  --   `yIdx s b`  ∈ `[m + m * nA, k)`
  --   `wIdx`      = `k` (value at target state `s₀`)
  --   `lIdx`      = `k + 1` (discount factor `l`)
  let vIdx (s : S) : Fin (k + 2) := ⟨(eS s).val, by have := (eS s).isLt; omega⟩
  let xIdx (s : S) (a : A) : Fin (k + 2) := ⟨m + (eS s).val * nA + (eA a).val, by
    have hs := (eS s).isLt; have ha := (eA a).isLt
    have h1 : (eS s).val * nA + (eA a).val < m * nA := by
      calc (eS s).val * nA + (eA a).val < (eS s).val * nA + nA := by omega
        _ = ((eS s).val + 1) * nA := by ring
        _ ≤ m * nA := Nat.mul_le_mul_right nA hs
    omega⟩
  let yIdx (s : S) (b : B) : Fin (k + 2) := ⟨m + m * nA + (eS s).val * nB + (eB b).val, by
    have hs := (eS s).isLt; have hb := (eB b).isLt
    have h1 : (eS s).val * nB + (eB b).val < m * nB := by
      calc (eS s).val * nB + (eB b).val < (eS s).val * nB + nB := by omega
        _ = ((eS s).val + 1) * nB := by ring
        _ ≤ m * nB := Nat.mul_le_mul_right nB hs
    omega⟩
  let wIdx : Fin (k + 2) := ⟨k, by omega⟩
  let lIdx : Fin (k + 2) := ⟨k + 1, by omega⟩
  let V (s : S) : MvPolynomial (Fin (k + 2)) ℝ := MvPolynomial.X (vIdx s)
  let Xv (s : S) (a : A) : MvPolynomial (Fin (k + 2)) ℝ := MvPolynomial.X (xIdx s a)
  let Yv (s : S) (b : B) : MvPolynomial (Fin (k + 2)) ℝ := MvPolynomial.X (yIdx s b)
  let Wv : MvPolynomial (Fin (k + 2)) ℝ := MvPolynomial.X wIdx
  let Lv : MvPolynomial (Fin (k + 2)) ℝ := MvPolynomial.X lIdx
  let entry (s : S) (a : A) (b : B) : MvPolynomial (Fin (k + 2)) ℝ :=
    Lv * MvPolynomial.C (G.reward s a b) +
      (1 - Lv) * ∑ s' : S, MvPolynomial.C (G.trans s a b s') * V s'
  let listS := (Finset.univ : Finset S).toList
  let listA := (Finset.univ : Finset A).toList
  let listB := (Finset.univ : Finset B).toList
  let φ_l : SAFormula (k + 2) := .and (.pos Lv) (.le₂ Lv 1)
  let φ_w : SAFormula (k + 2) := .eq (V s₀) Wv
  let φ_xmix : SAFormula (k + 2) := SAFormula.andList (listS.map fun s ↦
    .and (SAFormula.andList (listA.map fun a ↦ .ge (Xv s a)))
         (.eq (∑ a : A, Xv s a) 1))
  let φ_ymix : SAFormula (k + 2) := SAFormula.andList (listS.map fun s ↦
    .and (SAFormula.andList (listB.map fun b ↦ .ge (Yv s b)))
         (.eq (∑ b : B, Yv s b) 1))
  let φ_bell1 : SAFormula (k + 2) := SAFormula.andList (listS.map fun s ↦
    SAFormula.andList (listB.map fun b ↦ .le₂ (V s) (∑ a : A, Xv s a * entry s a b)))
  let φ_bell2 : SAFormula (k + 2) := SAFormula.andList (listS.map fun s ↦
    SAFormula.andList (listA.map fun a ↦ .le₂ (∑ b : B, Yv s b * entry s a b) (V s)))
  let φ : SAFormula (k + 2) :=
    SAFormula.andList [φ_l, φ_w, φ_xmix, φ_ymix, φ_bell1, φ_bell2]
  obtain ⟨ψ, hψ⟩ := tarski_seidenberg_qe k φ
  refine algebraic_of_sa_graph (ψ := ψ) fun l w ↦ ?_
  rw [show (![w, l] : Fin 2 → ℝ) = ![w, l] from rfl, hψ ![w, l]]
  have hw_app : ∀ (z : Fin k → ℝ), Fin.append z ![w, l] wIdx = w := fun z ↦ by
    simp [wIdx, Fin.append, Fin.addCases]
  have hl_app : ∀ (z : Fin k → ℝ), Fin.append z ![w, l] lIdx = l := fun z ↦ by
    simp [lIdx, Fin.append, Fin.addCases]
  have hev_entry : ∀ (z : Fin k → ℝ) (s : S) (a : A) (b : B),
      (entry s a b).eval (Fin.append z ![w, l]) =
        l * G.reward s a b +
          (1 - l) * ∑ s' : S, G.trans s a b s' * (V s').eval (Fin.append z ![w, l]) := by
    intro z s a b
    simp [entry, Lv, hl_app]
  constructor
  · rintro ⟨z, hz⟩
    simp only [φ, SAFormula.eval_andList, List.mem_cons, List.not_mem_nil, or_false] at hz
    have hφ_l := hz φ_l (Or.inl rfl)
    have hl_pos : 0 < l := by
      have h := hφ_l.1
      simp only [SAFormula.eval, Lv, MvPolynomial.eval_X, hl_app] at h
      exact h
    have hl_le : l ≤ 1 := by
      rcases hφ_l.2 with h | h
      · simp only [SAFormula.lt, SAFormula.eval, map_neg, map_sub, map_one, Lv,
          MvPolynomial.eval_X, hl_app] at h; linarith
      · simp only [SAFormula.eval, map_sub, map_one, Lv, MvPolynomial.eval_X, hl_app] at h
        linarith
    have hw_eq : (V s₀).eval (Fin.append z ![w, l]) = w := by
      have hφ_w := hz φ_w (Or.inr (Or.inl rfl))
      simp only [φ_w, SAFormula.eq, SAFormula.eval, map_sub, Wv, MvPolynomial.eval_X,
        hw_app, sub_eq_zero] at hφ_w
      exact hφ_w
    let v : S → ℝ := fun s ↦ (V s).eval (Fin.append z ![w, l])
    let x : S → A → ℝ := fun s a ↦ (Xv s a).eval (Fin.append z ![w, l])
    let y : S → B → ℝ := fun s b ↦ (Yv s b).eval (Fin.append z ![w, l])
    have hx_mix : ∀ s : S, IsMix (x s) := fun s ↦ by
      have h := (SAFormula.eval_andList _ _).mp (hz φ_xmix (Or.inr (Or.inr (Or.inl rfl)))) _
        (List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩)
      refine ⟨fun a ↦ ?_, ?_⟩
      · have ha := (SAFormula.eval_andList _ _).mp h.1 _
          (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩)
        rcases ha with hp | hz0
        · exact (show 0 < x s a from hp).le
        · exact (show x s a = 0 from hz0).ge
      · simpa [SAFormula.eq, SAFormula.eval, sub_eq_zero, map_sum, x] using h.2
    have hy_mix : ∀ s : S, IsMix (y s) := fun s ↦ by
      have h := (SAFormula.eval_andList _ _).mp
        (hz φ_ymix (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _
        (List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩)
      refine ⟨fun b ↦ ?_, ?_⟩
      · have hb := (SAFormula.eval_andList _ _).mp h.1 _
          (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩)
        rcases hb with hp | hz0
        · exact (show 0 < y s b from hp).le
        · exact (show y s b = 0 from hz0).ge
      · simpa [SAFormula.eq, SAFormula.eval, sub_eq_zero, map_sum, y] using h.2
    have hfix : shapleyOp G l v = v := by
      funext s
      set C : A → B → ℝ :=
        fun a b ↦ -(l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * v s')
      let sd := matSaddle C
      have hval_eq : shapleyOp G l v s = -matPayoff C sd.row.1 sd.col.1 := rfl
      have hlo : v s ≤ shapleyOp G l v s := by
        have h1 := (SAFormula.eval_andList _ _).mp
          (hz φ_bell1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) _
          (List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩)
        have hb : ∀ b : B, v s ≤ ∑ a : A, x s a * (-C a b) := fun b ↦ by
          have := (SAFormula.eval_andList _ _).mp h1 _
            (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩)
          rcases this with hlt | heq
          · simp only [SAFormula.lt, SAFormula.eval, map_neg, map_sub, map_sum,
              map_mul, hev_entry] at hlt
            dsimp only [C, v, x] at hlt ⊢; simp_rw [neg_neg]; linarith
          · simp only [SAFormula.eval, map_sub, map_sum, map_mul, hev_entry] at heq
            dsimp only [C, v, x] at heq ⊢; simp_rw [neg_neg]; linarith
        have havg : v s ≤ ∑ b : B, sd.col.1 b * ∑ a : A, x s a * (-C a b) := by
          calc v s = ∑ b : B, sd.col.1 b * v s := by rw [← sum_mul, sd.col.2.2, one_mul]
            _ ≤ _ := sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hb b) (sd.col.2.1 b)
        have hswap : ∑ b : B, sd.col.1 b * ∑ a : A, x s a * (-C a b) =
            -matPayoff C (x s) sd.col.1 := by
          unfold matPayoff; simp_rw [mul_sum, mul_neg]; rw [sum_comm, ← sum_neg_distrib]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [← sum_neg_distrib]; exact sum_congr rfl fun b _ ↦ by ring
        have hsad := sd.isSaddle (x s) (hx_mix s) sd.col.1 sd.col.2
        linarith
      have hhi : shapleyOp G l v s ≤ v s := by
        have h2 := (SAFormula.eval_andList _ _).mp
          (hz φ_bell2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) _
          (List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩)
        have ha : ∀ a : A, ∑ b : B, y s b * (-C a b) ≤ v s := fun a ↦ by
          have := (SAFormula.eval_andList _ _).mp h2 _
            (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩)
          rcases this with hlt | heq
          · simp only [SAFormula.lt, SAFormula.eval, map_neg, map_sub, map_sum,
              map_mul, hev_entry] at hlt
            dsimp only [C, v, y] at hlt ⊢; simp_rw [neg_neg]; linarith
          · simp only [SAFormula.eval, map_sub, map_sum, map_mul, hev_entry] at heq
            dsimp only [C, v, y] at heq ⊢; simp_rw [neg_neg]; linarith
        have havg : -matPayoff C sd.row.1 (y s) ≤ v s := by
          have h1 : ∑ a : A, sd.row.1 a * ∑ b : B, y s b * (-C a b) ≤ v s := by
            calc ∑ a : A, sd.row.1 a * ∑ b : B, y s b * (-C a b)
                ≤ ∑ a : A, sd.row.1 a * v s :=
                  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ha a) (sd.row.2.1 a)
              _ = v s := by rw [← sum_mul, sd.row.2.2, one_mul]
          have hneg : -matPayoff C sd.row.1 (y s) =
              ∑ a : A, sd.row.1 a * ∑ b : B, y s b * (-C a b) := by
            unfold matPayoff; rw [← sum_neg_distrib]
            exact sum_congr rfl fun a _ ↦ by
              rw [← mul_neg, ← sum_neg_distrib]; congr 1
              exact sum_congr rfl fun b _ ↦ by ring
          rwa [hneg]
        have hsad := sd.isSaddle sd.row.1 sd.row.2 (y s) (hy_mix s)
        linarith
      exact le_antisymm hhi hlo
    have hveq : v = discVal G l := discVal_unique G hl_pos hl_le hfix
    refine ⟨hl_pos, hl_le, ?_⟩
    rw [← hw_eq]; exact congrFun hveq s₀
  · rintro ⟨hl_pos, hl_le, rfl⟩
    let v := discVal G l
    let sd (s : S) := matSaddle (fun a b ↦
      -(l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * v s'))
    let z : Fin k → ℝ := fun i ↦
      if h1 : i.val < m then v (eS.symm ⟨i.val, h1⟩)
      else if h2 : i.val < m + m * nA then
        let off := i.val - m
        have hlt_off : off < nA * m := by
          have := i.isLt; rw [Nat.mul_comm]; omega
        (sd (eS.symm ⟨off / nA, Nat.div_lt_of_lt_mul hlt_off⟩)).row.1
          (eA.symm ⟨off % nA, Nat.mod_lt _ Fintype.card_pos⟩)
      else
        let off := i.val - (m + m * nA)
        have hlt_off : off < nB * m := by
          have := i.isLt; rw [Nat.mul_comm]; omega
        (sd (eS.symm ⟨off / nB, Nat.div_lt_of_lt_mul hlt_off⟩)).col.1
          (eB.symm ⟨off % nB, Nat.mod_lt _ Fintype.card_pos⟩)
    have hzv : ∀ s : S, (V s).eval (Fin.append z ![discVal G l s₀, l]) = v s := fun s ↦ by
      have hs := (eS s).isLt
      have hlt : (eS s).val < k := by omega
      simp [V, vIdx, Fin.append, Fin.addCases, dite_eq_left hlt, z, hs]
    have hzx : ∀ s a, (Xv s a).eval (Fin.append z ![discVal G l s₀, l]) = (sd s).row.1 a := by
      intro s a
      have hs := (eS s).isLt; have ha := (eA a).isLt
      have hsub_lt : (eS s).val * nA + (eA a).val < m * nA := by
        calc (eS s).val * nA + (eA a).val < (eS s).val * nA + nA := by omega
          _ = ((eS s).val + 1) * nA := by ring
          _ ≤ m * nA := Nat.mul_le_mul_right nA hs
      have hlt : m + (eS s).val * nA + (eA a).val < k := by omega
      have h1 : ¬ (m + (eS s).val * nA + (eA a).val < m) := by omega
      have h2 : m + (eS s).val * nA + (eA a).val < m + m * nA := by omega
      have hdiv : ((eS s).val * nA + (eA a).val) / nA = (eS s).val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos, Nat.div_eq_of_lt ha,
          Nat.zero_add]
      have hmod : ((eS s).val * nA + (eA a).val) % nA = (eA a).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      simp only [Xv, xIdx, MvPolynomial.eval_X, Fin.append, Fin.addCases, dite_eq_left hlt]
      have hsub_off :
          m + (eS s).val * nA + (eA a).val - m = (eS s).val * nA + (eA a).val := by
        omega
      have hdiv' : (m + (eS s).val * nA + (eA a).val - m) / nA = (eS s).val := by
        rw [hsub_off, hdiv]
      have hmod' : (m + (eS s).val * nA + (eA a).val - m) % nA = (eA a).val := by
        rw [hsub_off, hmod]
      simp only [z, Fin.val_castLT, h1, h2, hmod', ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      rw [show eS.symm ⟨(m + (eS s).val * nA + (eA a).val - m) / nA, _⟩ = s from
        eS.symm_apply_eq.mpr (Fin.ext hdiv')]
    have hzy : ∀ s b, (Yv s b).eval (Fin.append z ![discVal G l s₀, l]) = (sd s).col.1 b := by
      intro s b
      have hs := (eS s).isLt; have hb := (eB b).isLt
      have hsub_lt : (eS s).val * nB + (eB b).val < m * nB := by
        calc (eS s).val * nB + (eB b).val < (eS s).val * nB + nB := by omega
          _ = ((eS s).val + 1) * nB := by ring
          _ ≤ m * nB := Nat.mul_le_mul_right nB hs
      have hlt : m + m * nA + (eS s).val * nB + (eB b).val < k := by omega
      have h1 : ¬ (m + m * nA + (eS s).val * nB + (eB b).val < m) := by omega
      have h2 : ¬ (m + m * nA + (eS s).val * nB + (eB b).val < m + m * nA) := by omega
      have hdiv : ((eS s).val * nB + (eB b).val) / nB = (eS s).val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos, Nat.div_eq_of_lt hb,
          Nat.zero_add]
      have hmod : ((eS s).val * nB + (eB b).val) % nB = (eB b).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      simp only [Yv, yIdx, MvPolynomial.eval_X, Fin.append, Fin.addCases, dite_eq_left hlt]
      have hsub_off :
          m + m * nA + (eS s).val * nB + (eB b).val - (m + m * nA) =
          (eS s).val * nB + (eB b).val := by omega
      have hdiv' : (m + m * nA + (eS s).val * nB + (eB b).val - (m + m * nA)) / nB =
          (eS s).val := by rw [hsub_off, hdiv]
      have hmod' : (m + m * nA + (eS s).val * nB + (eB b).val - (m + m * nA)) % nB =
          (eB b).val := by rw [hsub_off, hmod]
      simp only [z, Fin.val_castLT, h1, h2, hmod', ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      rw [show eS.symm ⟨(m + m * nA + (eS s).val * nB + (eB b).val - (m + m * nA)) / nB, _⟩ = s
        from eS.symm_apply_eq.mpr (Fin.ext hdiv')]
    refine ⟨z, (SAFormula.eval_andList _ _).mpr ?_⟩
    intro ψ' hψ'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ'
    rcases hψ' with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [SAFormula.eval, Lv, MvPolynomial.eval_X, hl_app]; exact hl_pos
      · rcases lt_or_eq_of_le hl_le with h | h
        · left; simp only [SAFormula.lt, SAFormula.eval, map_neg, map_sub, map_one, Lv,
            MvPolynomial.eval_X]; rw [hl_app]; linarith
        · right
          change (Lv - 1).eval (Fin.append z ![discVal G l s₀, l]) = 0
          rw [map_sub, map_one, MvPolynomial.eval_X, hl_app, h, sub_self]
    · simp only [φ_w, SAFormula.eq, SAFormula.eval, map_sub, hzv, Wv, MvPolynomial.eval_X,
        hw_app, v, sub_self]
    · refine (SAFormula.eval_andList _ _).mpr fun _ h ↦ ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      refine ⟨(SAFormula.eval_andList _ _).mpr fun _ ha ↦ ?_, ?_⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
        have hnn := (sd s).row.2.1 a
        rcases lt_or_eq_of_le hnn with hp | hz0
        · left; simpa [SAFormula.eval, hzx] using hp
        · right; simpa [SAFormula.eval, hzx] using hz0.symm
      · simpa [SAFormula.eq, SAFormula.eval, sub_eq_zero, map_sum, hzx] using (sd s).row.2.2
    · refine (SAFormula.eval_andList _ _).mpr fun _ h ↦ ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      refine ⟨(SAFormula.eval_andList _ _).mpr fun _ hb ↦ ?_, ?_⟩
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
        have hnn := (sd s).col.2.1 b
        rcases lt_or_eq_of_le hnn with hp | hz0
        · left; simpa [SAFormula.eval, hzy] using hp
        · right; simpa [SAFormula.eval, hzy] using hz0.symm
      · simpa [SAFormula.eq, SAFormula.eval, sub_eq_zero, map_sum, hzy] using (sd s).col.2.2
    · refine (SAFormula.eval_andList _ _).mpr fun _ h ↦ ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      refine (SAFormula.eval_andList _ _).mpr fun _ hb ↦ ?_
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
      have hpure : (Pi.single b (1 : ℝ) : B → ℝ) ∈ simplexSet B :=
        ⟨fun b' ↦ by by_cases h : b' = b <;> simp [h], by simp⟩
      have hfix := congrFun (discVal_fixed G hl_pos hl_le) s
      have hsad := (sd s).isSaddle (sd s).row.1 (sd s).row.2 (Pi.single b 1) hpure
      have hle : v s ≤ ∑ a : A, (sd s).row.1 a *
          (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * v s') := by
        have hval : v s = -matPayoff (fun a b' ↦
            -(l * G.reward s a b' + (1 - l) * ∑ s', G.trans s a b' s' * v s'))
            (sd s).row.1 (sd s).col.1 := hfix.symm
        have hpay : matPayoff (fun a b' ↦
            -(l * G.reward s a b' + (1 - l) * ∑ s', G.trans s a b' s' * v s'))
            (sd s).row.1 (Pi.single b 1) =
            -(∑ a : A, (sd s).row.1 a *
              (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * v s')) := by
          simp only [matPayoff, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [← sum_neg_distrib]; exact sum_congr rfl fun a _ ↦ by ring
        linarith
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; simp only [SAFormula.lt, SAFormula.eval, map_neg, map_sub, map_sum, map_mul,
          hev_entry, hzv, hzx]; linarith
      · right; simp only [SAFormula.eval, map_sub, map_sum, map_mul, hev_entry,
          hzv, hzx]; linarith
    · refine (SAFormula.eval_andList _ _).mpr fun _ h ↦ ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      refine (SAFormula.eval_andList _ _).mpr fun _ ha ↦ ?_
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
      have hpure : (Pi.single a (1 : ℝ) : A → ℝ) ∈ simplexSet A :=
        ⟨fun a' ↦ by by_cases h : a' = a <;> simp [h], by simp⟩
      have hfix := congrFun (discVal_fixed G hl_pos hl_le) s
      have hsad := (sd s).isSaddle (Pi.single a 1) hpure (sd s).col.1 (sd s).col.2
      have hle : ∑ b : B, (sd s).col.1 b *
          (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * v s') ≤ v s := by
        have hval : v s = -matPayoff (fun a' b ↦
            -(l * G.reward s a' b + (1 - l) * ∑ s', G.trans s a' b s' * v s'))
            (sd s).row.1 (sd s).col.1 := hfix.symm
        have hpay : matPayoff (fun a' b ↦
            -(l * G.reward s a' b + (1 - l) * ∑ s', G.trans s a' b s' * v s'))
            (Pi.single a 1) (sd s).col.1 =
            -(∑ b : B, (sd s).col.1 b *
              (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * v s')) := by
          simp only [matPayoff, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [← sum_neg_distrib]; exact sum_congr rfl fun b _ ↦ by ring
        linarith
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; simp only [SAFormula.lt, SAFormula.eval, map_neg, map_sub, map_sum, map_mul,
          hev_entry, hzv, hzy]; linarith
      · right; simp only [SAFormula.eval, map_sub, map_sum, map_mul, hev_entry,
          hzv, hzy]; linarith

/-- **Unconditional Bewley–Kohlberg (1976) Theorem 1**: for every finite zero-sum stochastic game
`G` and every state `s : S`, the discounted value `l ↦ discVal G l s` converges as `l → 0⁺`,
admits a `1/K`-Puiseux Hölder modulus, and has finite total variation near `0⁺`.
Adapted from [bewleykohlberg1976]; differs from the cited statement in formalization scope. -/
@[main_result, cite bewleykohlberg1976
  "Theorem 1 (Asymptotic value & Puiseux modulus)" (relation := adapted)]
theorem discVal_puiseux_holder {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty S] [Nonempty A] [Nonempty B] (G : StochGame S A B) (s : S) :
    ∃ (vStar : ℝ) (K : ℕ) (C δ : ℝ),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 vStar) ∧
      (∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
        |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))|) ∧
      (∀ (n : ℕ) (t : ℕ → ℝ), (∀ k ≤ n, t k ∈ Set.Ioo 0 δ) →
        (∀ k < n, t k ≤ t (k + 1)) →
        ∑ k ∈ range n, |discVal G (t (k + 1)) s - discVal G (t k) s| ≤ C * δ ^ (1 / (K : ℝ))) := by
  classical
  obtain ⟨P, hP, heq⟩ := discVal_algebraic G s
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ s' a b, |G.reward s' a b| ≤ M := by
    refine ⟨∑ s' : S, ∑ a : A, ∑ b : B, |G.reward s' a b|,
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun s' a b ↦ ?_⟩
    calc |G.reward s' a b|
        ≤ ∑ b' : B, |G.reward s' a b'| :=
          single_le_sum (f := fun b' : B ↦ |G.reward s' a b'|) (fun _ _ ↦ abs_nonneg _) (mem_univ b)
      _ ≤ ∑ a' : A, ∑ b' : B, |G.reward s' a' b'| :=
          single_le_sum (f := fun a' : A ↦ ∑ b' : B, |G.reward s' a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ a)
      _ ≤ ∑ s'' : S, ∑ a' : A, ∑ b' : B, |G.reward s'' a' b'| :=
          single_le_sum (f := fun s'' : S ↦ ∑ a' : A, ∑ b' : B, |G.reward s'' a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s')
  obtain ⟨M, hM, hrew⟩ := hM_ex
  have hcont : ContinuousOn (fun l ↦ discVal G l s) (Set.Ioo 0 1) := fun l hl ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set Lc : ℝ := 2 * M / l + 1
    have hLc_pos : 0 < Lc := by have : 0 ≤ 2 * M / l := div_nonneg (by linarith) hl.1.le; linarith
    refine ⟨ε / Lc, by positivity, fun μ hμ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip := discVal_lip G hrew hμ.1 hμ.2.le hl.1 hl.2.le s
    have hdiv_le : 2 * M / max μ l ≤ 2 * M / l :=
      div_le_div_of_nonneg_left (by positivity) hl.1 (le_max_right μ l)
    calc |discVal G μ s - discVal G l s|
        ≤ (2 * M / max μ l) * |μ - l| := hlip
      _ ≤ Lc * |μ - l| := mul_le_mul_of_nonneg_right (by dsimp [Lc]; linarith) (abs_nonneg _)
      _ < Lc * (ε / Lc) := mul_lt_mul_of_pos_left hdist hLc_pos
      _ = ε := by field_simp [hLc_pos.ne']
  exact real_algebraic_puiseux_holder hP zero_lt_one hcont
    (fun l hl ↦ discVal_abs_le G hM hrew hl.1 hl.2.le s) heq

/-- **Unconditional Mertens–Neyman (1981) Uniform Value Existence Theorem**
for EVERY finite-state, finite-action zero-sum stochastic game `G` — zero `halg`, zero `hpuiseux`,
zero `hshap`, zero `hvar` hypotheses! Ref: [mertensneyman1981]. -/
@[main_result, cite mertensneyman1981 "Main theorem (Existence of uniform value)"]
theorem mertens_neyman_uniform_value_unconditional
    {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty S] [Nonempty A] [Nonempty B]
    (G : StochGame S A B) :
    ∃ vStar : S → ℝ,
      (∀ s : S, Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 (vStar s))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat S A B A, ∃ N₁ : ℕ,
        ∀ n ≥ N₁, ∀ τ : HistStrat S A B B, ∀ s₀ : S,
          vStar s₀ - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat S A B B, ∃ N₂ : ℕ,
        ∀ n ≥ N₂, ∀ σ : HistStrat S A B A, ∀ s₀ : S,
          gameTreeExpect G σ τ n [] s₀ / n ≤ vStar s₀ + ε) :=
  mertens_neyman_uniform_value_of_algebraic G zero_lt_one le_rfl (discVal_algebraic G)

end TarskiSeidenberg

/-! ### Part 3: Adaptive update, explicit Puiseux class & Vigeral (2013) contrast -/

/-- Exact pathwise telescoping lower bound for the dual-sign update. -/
theorem mn_dual_update_payoff_lb {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ) (g z : ℝ) (s : S) :
    let z' := max L (z + (v (1 / z) s - g) + δ)
    v (1 / z) s + δ - (z' - z) ≤ g := by
  intro z'
  have h : z + (v (1 / z) s - g) + δ ≤ z' := le_max_right _ _
  linarith

/-- Unconditional `n`-stage pathwise average-payoff lower bound from telescoping `z_t`. -/
@[main_result, folklore]
theorem mn_pathwise_avg_payoff_lb {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ)
    (g z : ℕ → ℝ) (s : ℕ → S) {n : ℕ} (hn : 1 ≤ n)
    (hstep : ∀ t < n, z (t + 1) = max L (z t + (v (1 / z t) (s t) - g t) + δ)) :
    (∑ t ∈ range n, v (1 / z t) (s t)) / n + δ - (z n - z 0) / n ≤
      (∑ t ∈ range n, g t) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ t ∈ range n, (v (1 / z t) (s t) + δ - (z (t + 1) - z t)) ≤
      ∑ t ∈ range n, g t :=
    sum_le_sum fun t ht ↦ by
      have ht' := hstep t (mem_range.mp ht)
      have := mn_dual_update_payoff_lb L δ v (g t) (z t) (s t)
      rw [← ht'] at this; exact this
  have htel : ∑ t ∈ range n, (z (t + 1) - z t) = z n - z 0 := sum_range_sub z n
  have hlhs : ∑ t ∈ range n, (v (1 / z t) (s t) + δ - (z (t + 1) - z t)) =
      (∑ t ∈ range n, v (1 / z t) (s t)) + n * δ - (z n - z 0) := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, htel]
  rw [hlhs] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
  refine le_trans ?_ hdiv
  field_simp [hn_pos.ne']; exact le_rfl

/-- Exact Mean-Value `1/M`-Puiseux step variation bound. -/
@[main_result, folklore]
theorem puiseux_rpow_step_bound {M L z₁ z₂ : ℝ} (hM : 1 ≤ M) (hL : 0 < L)
    (hz₁ : L ≤ z₁) (hz₂ : L ≤ z₂) :
    |z₁ ^ (-(1 / M)) - z₂ ^ (-(1 / M))| ≤
      (1 / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂| := by
  have hM_pos : 0 < M := by linarith
  have hp_pos : 0 < 1 / M := by positivity
  let f : ℝ → ℝ := fun x ↦ x ^ (-(1 / M))
  have hf_d : ∀ x ∈ Set.Ici L, HasDerivAt f (-(1 / M) * x ^ (-(1 / M) - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hL hx).ne')
  have hbd : ∀ x ∈ Set.Ici L, ‖-(1 / M) * x ^ (-(1 / M) - 1)‖ ≤
      (1 / M) * L ^ (-(1 + 1 / M)) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hL hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp_pos,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    rw [show -(1 / M) - 1 = -(1 + 1 / M) by ring]
    exact Real.rpow_le_rpow_of_nonpos hL hx (by linarith)
  simpa [Real.norm_eq_abs, f] using
    (convex_Ici L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hf_d x hx).hasDerivWithinAt) hbd hz₂ hz₁

/-- Elementary power difference bound: for `a, b ∈ [0, 1]`, `|a ^ p - b ^ p| ≤ p * |a - b|`. -/
theorem pow_sub_le_mul_abs_sub {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (p : ℕ) :
    |a ^ p - b ^ p| ≤ (p : ℝ) * |a - b| := by
  induction p with
  | zero => simp
  | succ p ih =>
    have heq : a ^ (p + 1) - b ^ (p + 1) = a * (a ^ p - b ^ p) + (a - b) * b ^ p := by ring
    rw [heq]
    calc |a * (a ^ p - b ^ p) + (a - b) * b ^ p|
        ≤ |a * (a ^ p - b ^ p)| + |(a - b) * b ^ p| := abs_add_le _ _
      _ = a * |a ^ p - b ^ p| + |a - b| * b ^ p := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 p)]
      _ ≤ 1 * ((p : ℝ) * |a - b|) + |a - b| * 1 :=
            add_le_add (mul_le_mul ha1 ih (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hb0 hb1) (abs_nonneg _))
      _ = ((p + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- Every finite fractional-power expansion `v(λ) = v* + ∑_{j < K} c_j * λ ^ (p_j / M)` satisfies
the exact `1/M`-Puiseux Hölder condition on `[0, 1]` with constant `∑ |c_j| * p_j`. -/
@[main_result, folklore]
theorem puiseux_sum_holder {K : ℕ} (vStar : ℝ) (c : Fin K → ℝ) (p : Fin K → ℕ)
    {M : ℝ} (hM : 1 ≤ M) {lam μ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    let v : ℝ → ℝ := fun t ↦ vStar + ∑ j : Fin K, c j * t ^ ((p j : ℝ) / M)
    |v lam - v μ| ≤ (∑ j : Fin K, |c j| * (p j : ℝ)) * |lam ^ (1 / M) - μ ^ (1 / M)| := by
  intro v
  have hM_pos : 0 < M := by linarith
  have hpow_nat : ∀ (t : ℝ), 0 ≤ t → ∀ j : Fin K,
      t ^ ((p j : ℝ) / M) = (t ^ (1 / M)) ^ p j := fun t ht j ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; ring
  have ha0 : 0 ≤ lam ^ (1 / M) := Real.rpow_nonneg hlam0 _
  have ha1 : lam ^ (1 / M) ≤ 1 := Real.rpow_le_one hlam0 hlam1 (by positivity)
  have hb0 : 0 ≤ μ ^ (1 / M) := Real.rpow_nonneg hμ0 _
  have hb1 : μ ^ (1 / M) ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  calc |v lam - v μ|
      = |∑ j : Fin K, c j * (lam ^ ((p j : ℝ) / M) - μ ^ ((p j : ℝ) / M))| := by
          dsimp [v]; rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
          congr 1; exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin K, |c j * (lam ^ ((p j : ℝ) / M) - μ ^ ((p j : ℝ) / M))| :=
          abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin K, |c j| * |(lam ^ (1 / M)) ^ p j - (μ ^ (1 / M)) ^ p j| :=
          sum_congr rfl fun j _ ↦ by
            rw [abs_mul, hpow_nat lam hlam0 j, hpow_nat μ hμ0 j]
    _ ≤ ∑ j : Fin K, |c j| * ((p j : ℝ) * |lam ^ (1 / M) - μ ^ (1 / M)|) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (pow_sub_le_mul_abs_sub ha0 ha1 hb0 hb1 (p j)) (abs_nonneg _)
    _ = (∑ j : Fin K, |c j| * (p j : ℝ)) * |lam ^ (1 / M) - μ ^ (1 / M)| := by
          rw [sum_mul]; exact sum_congr rfl fun j _ ↦ by ring

/-- The Vigeral (2013) oscillating discounted value function `v_V(λ) = (1 / 10) * sin (log λ) + √λ`.
-/
noncomputable def vigeralVal (lam : ℝ) : ℝ :=
  (1 / 10 : ℝ) * Real.sin (Real.log lam) + Real.sqrt lam

/-- **Unbounded total variation of the Vigeral (2013) value on `(0, 1 / 100]`**. -/
@[main_result, folklore]
theorem vigeral_unbounded_variation (N : ℕ) :
    let lamPt : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi))
    let muPt : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 7 / 2) * Real.pi))
    (∀ k : ℕ, 0 < muPt k ∧ muPt k < lamPt k ∧ lamPt k ≤ 1 / 100) ∧
    (N : ℝ) / 10 ≤ ∑ k ∈ range N, |vigeralVal (lamPt k) - vigeralVal (muPt k)| := by
  intro lamPt muPt
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hbounds : ∀ k : ℕ, 0 < muPt k ∧ muPt k < lamPt k ∧ lamPt k ≤ 1 / 100 := fun k ↦ by
    refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by nlinarith), ?_⟩
    have hlog : Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi)) ≤ Real.exp (-7) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have he7 : Real.exp (-7 : ℝ) ≤ 1 / 100 := by
      have h1 : (100 : ℝ) ≤ Real.exp 7 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow; linarith
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    exact hlog.trans he7
  refine ⟨hbounds, ?_⟩
  have hterm : ∀ k : ℕ, (1 / 10 : ℝ) ≤ |vigeralVal (lamPt k) - vigeralVal (muPt k)| := fun k ↦ by
    have hsin1 : Real.sin (Real.log (lamPt k)) = -1 := by
      dsimp [lamPt]; rw [Real.log_exp]
      have : -((2 * (k : ℝ) + 5 / 2) * Real.pi) =
          -(Real.pi / 2) - ((k : ℝ) + 1) * (2 * Real.pi) := by ring
      rw [this, show -(Real.pi / 2) - ((k : ℝ) + 1) * (2 * Real.pi) =
        -(Real.pi / 2) + ((-(k + 1 : ℤ)) : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hsin2 : Real.sin (Real.log (muPt k)) = 1 := by
      dsimp [muPt]; rw [Real.log_exp]
      have : -((2 * (k : ℝ) + 7 / 2) * Real.pi) =
          Real.pi / 2 + ((-(k + 2 : ℤ)) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    have hb := hbounds k
    have hs1 : Real.sqrt (lamPt k) ≤ 1 / 10 := by
      calc Real.sqrt (lamPt k) ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hb.2.2
        _ = 1 / 10 := by rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hs2 : 0 ≤ Real.sqrt (muPt k) := Real.sqrt_nonneg _
    have hval : vigeralVal (lamPt k) - vigeralVal (muPt k) =
        -(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)) := by
      dsimp [vigeralVal]; rw [hsin1, hsin2]; ring
    rw [hval]
    have hneg : -(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)) ≤ -(1 / 10 : ℝ) := by
      linarith
    have := neg_le_abs (-(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)))
    linarith
  calc (N : ℝ) / 10 = ∑ _k ∈ range N, (1 / 10 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ k ∈ range N, |vigeralVal (lamPt k) - vigeralVal (muPt k)| :=
          sum_le_sum fun k _ ↦ hterm k

attribute [nolint docBlame] SAFormula.toDNF.negDNF

end OptimizationDynamics.Game.Stochastic.MertensNeyman
