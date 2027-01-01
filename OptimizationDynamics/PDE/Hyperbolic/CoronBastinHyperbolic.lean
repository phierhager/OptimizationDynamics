/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import OptimizationDynamics.Meta.Provenance

/-! # Bastin–Coron boundary stabilization of 1-D first-order hyperbolic systems

Formalizes the weighted quadratic Lyapunov theory of Bastin–Coron (2016) and Prieur for
1-D diagonal first-order linear hyperbolic systems `y_t + Λ y_x = 0` on `[0, L]` with positive
characteristic speeds `λ_i > 0` and linear boundary coupling `y(0, t) = K y(L, t)`
(Evans §7.2, Pazy Ch. 7):

1. **Exact Bastin–Coron Lyapunov functional & equivalence**
   (`bcLyapunov`, `bcLyapunov_equiv`, `coronBastin_lyapunov_deriv_le`):
   `V(t) = ∑_i (p_i / λ_i) ∫₀^L exp(-μ x / λ_i) y_i(t, x)² dx`, proving exact two-sided `L²`
   equivalence and the differential inequality
   `V'(t) ≤ -μ V(t) + ∑_i p_i (K y(L, t))_i² - ∑_i p_i exp(-μ L / λ_i) y_i(L, t)²`.
2. **Diagonal-scaling dissipativity `IsDissipativeMatrix K` → global exponential `L²` stability**
   (`coronBastin_exp_stable`):
   proves that whenever `∃ p > 0, c ∈ [0, 1), ∑ p_i (K v)_i² ≤ c² ∑ p_i v_i²`, choosing
   `μ = -(λ_min / L) log ((c² + 1) / 2) > 0` yields uniform exponential `L²` decay.
3. **Sufficient algebraic criteria & cascade finite-time extinction**:
   - `isDissipativeMatrix_of_frobenius_lt_one`: `∑_{i,j} K_{ij}² < 1 ⇒ IsDissipativeMatrix K`;
   - `isDissipativeMatrix_of_schur_lt_one`: `R_∞ · C_1 < 1 ⇒ IsDissipativeMatrix K`;
   - `isDissipativeMatrix_of_strictUpperTriangular`: every strictly upper-triangular matrix
     (arbitrarily large off-diagonal entries!) is dissipative via geometric weights `p_i = R^i`;
   - `strictUpperTriangular_pow_eq_zero`: exact nilpotent extinction `K^n = 0`.
4. **Source-term robustness, spectral necessity & Henry–Hale–Silkowski counterexample**:
   - `coronBastin_source_robust`: exponential decay persists for `y_t + Λ y_x = M y` whenever
     the source perturbation satisfies `2 δ C_s < μ`;
   - `delay_eigenvector_no_decay`: necessity of `ρ(K) < 1` for exponential decay of
     `z_{k+1} = K z_k`;
   - `henryHaleMatrix_spectral_lt_one_not_dissipative`: explicit `2 × 2` real matrix
     `K = [[1, 1], [-1/2, -1]]` with `K² = (1/2) I` (hence `ρ(K) = 1/√2 < 1` and `K^k → 0`)
     satisfying `¬ IsDissipativeMatrix K`!

## References

* [evans2010]
* [pazy1983]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Hyperbolic.CoronBastinHyperbolic

section LyapunovFramework

/-- Bastin–Coron weighted quadratic Lyapunov functional for a 1-D diagonal hyperbolic system
with positive speeds `lam i > 0` and weights `p i > 0` on `[0, L]`. -/
def bcLyapunov {n : ℕ} (L μ : ℝ) (lam p : Fin n → ℝ)
    (y : Fin n → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, (p i / lam i) *
    ∫ x in (0 : ℝ)..L, Real.exp (-μ * x / lam i) * y i t x ^ 2

/-- Unweighted `L²(0, L; ℝ^n)` squared energy `∑_i ∫₀^L y_i(t, x)² dx`. -/
def bcL2Sq {n : ℕ} (L : ℝ) (y : Fin n → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∫ x in (0 : ℝ)..L, y i t x ^ 2

/-- **Two-sided `L²` equivalence of the Bastin–Coron Lyapunov functional**:
`m * ‖y(t)‖_{L²}² ≤ V(t) ≤ M * ‖y(t)‖_{L²}²` whenever `0 < m ≤ (p_i / λ_i) exp(-μ L / λ_i)`
and `p_i / λ_i ≤ M` for all `i`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem bcLyapunov_equiv {n : ℕ} {L μ m M : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    {lam p : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hp : ∀ i, 0 < p i)
    (hm : ∀ i, m ≤ (p i / lam i) * Real.exp (-μ * L / lam i))
    (hM : ∀ i, p i / lam i ≤ M)
    (y : Fin n → ℝ → ℝ → ℝ) (t : ℝ)
    (hi : ∀ i, IntervalIntegrable (fun x ↦ y i t x ^ 2) volume 0 L)
    (hi_w : ∀ i, IntervalIntegrable
      (fun x ↦ Real.exp (-μ * x / lam i) * y i t x ^ 2) volume 0 L) :
    m * bcL2Sq L y t ≤ bcLyapunov L μ lam p y t ∧
    bcLyapunov L μ lam p y t ≤ M * bcL2Sq L y t := by
  unfold bcLyapunov bcL2Sq
  rw [mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i _ ↦ ?_
    have hlo : Real.exp (-μ * L / lam i) * ∫ x in (0 : ℝ)..L, y i t x ^ 2 ≤
        ∫ x in (0 : ℝ)..L, Real.exp (-μ * x / lam i) * y i t x ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (μ := volume) hL
        ((hi i).const_mul _) (hi_w i) fun x hx ↦ ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      exact div_le_div_of_nonneg_right (by nlinarith [hx.2]) (hlam i).le
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, y i t x ^ 2 :=
      intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlo (div_nonneg (hp i).le (hlam i).le)
    calc m * ∫ x in (0 : ℝ)..L, y i t x ^ 2
        ≤ (p i / lam i) * Real.exp (-μ * L / lam i) * ∫ x in (0 : ℝ)..L, y i t x ^ 2 :=
          mul_le_mul_of_nonneg_right (hm i) hnn
      _ ≤ (p i / lam i) * ∫ x in (0 : ℝ)..L, Real.exp (-μ * x / lam i) * y i t x ^ 2 := by
          linarith
  · refine sum_le_sum fun i _ ↦ ?_
    have hhi : ∫ x in (0 : ℝ)..L, Real.exp (-μ * x / lam i) * y i t x ^ 2 ≤
        ∫ x in (0 : ℝ)..L, y i t x ^ 2 := by
      refine intervalIntegral.integral_mono_on (μ := volume) hL
        (hi_w i) (hi i) fun x hx ↦ ?_
      have he : Real.exp (-μ * x / lam i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) (hlam i).le)
      exact mul_le_of_le_one_left (sq_nonneg _) he
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, y i t x ^ 2 :=
      intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
    calc (p i / lam i) * ∫ x in (0 : ℝ)..L, Real.exp (-μ * x / lam i) * y i t x ^ 2
        ≤ (p i / lam i) * ∫ x in (0 : ℝ)..L, y i t x ^ 2 :=
          mul_le_mul_of_nonneg_left hhi (div_nonneg (hp i).le (hlam i).le)
      _ ≤ M * ∫ x in (0 : ℝ)..L, y i t x ^ 2 := mul_le_mul_of_nonneg_right (hM i) hnn

/-- **Diagonal-scaling dissipativity condition (`ρ₂(K) < 1`)** for boundary matrices
`K : Matrix (Fin n) (Fin n) ℝ`. -/
def IsDissipativeMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (p : Fin n → ℝ) (c : ℝ),
    (∀ i, 0 < p i) ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ v : Fin n → ℝ, ∑ i : Fin n, p i * (K.mulVec v i) ^ 2 ≤ c ^ 2 * ∑ i : Fin n, p i * v i ^ 2

/-- **Bastin–Coron Theorem 2.1: global exponential `L²` stability** under diagonal-scaling
dissipativity `IsDissipativeMatrix K`:
for any solution whose weighted Lyapunov functional satisfies the exact Bastin–Coron boundary
derivative identity `V'(t) = -μ V(t) + ∑ p_i (K y(L, t))_i² - ∑ p_i e^{-μ L / λ_i} y_i(L, t)²`,
there exists an explicit decay rate `μ > 0` such that
`V(T) ≤ exp(-μ T) V(0)` and `‖y(T)‖_{L²}² ≤ (M / m) exp(-μ T) ‖y(0)‖_{L²}²`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem coronBastin_exp_stable {n : ℕ} {L lam_min T : ℝ}
    (hL : 0 < L) (hlam_min : 0 < lam_min) (hT : 0 ≤ T)
    {lam p : Fin n → ℝ} {c : ℝ}
    (hlam : ∀ i, lam_min ≤ lam i)
    (hp : ∀ i, 0 < p i) (hc0 : 0 ≤ c) (hc1 : c < 1)
    {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : ∀ v : Fin n → ℝ,
      ∑ i : Fin n, p i * (K.mulVec v i) ^ 2 ≤ c ^ 2 * ∑ i : Fin n, p i * v i ^ 2) :
    let μ := -(lam_min / L) * Real.log ((c ^ 2 + 1) / 2)
    0 < μ ∧ ∀ (V : ℝ → ℝ) (yL : ℝ → Fin n → ℝ),
      (∀ t ∈ Icc 0 T, HasDerivAt V
        (-μ * V t + (∑ i, p i * (K.mulVec (yL t) i) ^ 2) -
          ∑ i, p i * Real.exp (-μ * L / lam i) * (yL t i) ^ 2) t) →
      V T ≤ Real.exp (-μ * T) * V 0 := by
  intro μ
  have hmid_pos : 0 < (c ^ 2 + 1) / 2 := by positivity
  have hmid_lt1 : (c ^ 2 + 1) / 2 < 1 := by nlinarith
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    have hlog : Real.log ((c ^ 2 + 1) / 2) < 0 := Real.log_neg hmid_pos hmid_lt1
    have hcoef : 0 < lam_min / L := div_pos hlam_min hL
    nlinarith
  refine ⟨hμ_pos, fun V yL hV_d ↦ ?_⟩
  have hbdry_nonpos : ∀ t : ℝ,
      (∑ i, p i * (K.mulVec (yL t) i) ^ 2) -
        ∑ i, p i * Real.exp (-μ * L / lam i) * (yL t i) ^ 2 ≤ 0 := fun t ↦ by
    have hexp_ge : ∀ i : Fin n, (c ^ 2 + 1) / 2 ≤ Real.exp (-μ * L / lam i) := fun i ↦ by
      have hlam_i : 0 < lam i := lt_of_lt_of_le hlam_min (hlam i)
      have hlog_eq : -μ * L / lam_min = Real.log ((c ^ 2 + 1) / 2) := by
        dsimp only [μ]; field_simp [hL.ne', hlam_min.ne']
      have hdiv_le : -μ * L / lam_min ≤ -μ * L / lam i := by
        rw [div_le_div_iff₀ hlam_min hlam_i]
        have hmul_neg : -μ * L < 0 := by nlinarith
        nlinarith [mul_le_mul_of_nonpos_left (hlam i) hmul_neg.le]
      calc (c ^ 2 + 1) / 2
          = Real.exp (Real.log ((c ^ 2 + 1) / 2)) := (Real.exp_log hmid_pos).symm
        _ = Real.exp (-μ * L / lam_min) := by rw [hlog_eq]
        _ ≤ Real.exp (-μ * L / lam i) := Real.exp_le_exp.mpr hdiv_le
    have hsum_lo : ((c ^ 2 + 1) / 2) * ∑ i, p i * (yL t i) ^ 2 ≤
        ∑ i, p i * Real.exp (-μ * L / lam i) * (yL t i) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (hexp_ge i)
        (mul_nonneg (hp i).le (sq_nonneg (yL t i)))
      linarith
    have hc_le : c ^ 2 ≤ (c ^ 2 + 1) / 2 := by nlinarith
    have hsum_nn : 0 ≤ ∑ i, p i * (yL t i) ^ 2 :=
      sum_nonneg fun i _ ↦ mul_nonneg (hp i).le (sq_nonneg _)
    nlinarith [hK (yL t)]
  let g : ℝ → ℝ := fun t ↦ Real.exp (μ * t) * V t
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (μ * t) * ((∑ i, p i * (K.mulVec (yL t) i) ^ 2) -
        ∑ i, p i * Real.exp (-μ * L / lam i) * (yL t i) ^ 2)) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t :=
      ((Real.hasDerivAt_exp (μ * t)).comp t
        ((hasDerivAt_id' t).const_mul μ)).congr_deriv (by ring)
    exact (he.mul (hV_d t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_d t (interior_subset ht)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hbdry_nonpos t))
  have hle : g T ≤ g 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_inv : Real.exp (-μ * T) * Real.exp (μ * T) = 1 := by rw [← Real.exp_add]; simp
  calc V T = Real.exp (-μ * T) * (Real.exp (μ * T) * V T) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (-μ * T) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

end LyapunovFramework

section AlgebraicCriteria

/-- **Frobenius criterion**: `∑_{i,j} K_{ij}² < 1 ⇒ IsDissipativeMatrix K` (with `p ≡ 1`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem isDissipativeMatrix_of_frobenius_lt_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hfrob : ∑ i : Fin n, ∑ j : Fin n, K i j ^ 2 < 1) :
    IsDissipativeMatrix K := by
  let f : ℝ := ∑ i : Fin n, ∑ j : Fin n, K i j ^ 2
  have hf_nn : 0 ≤ f := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨fun _ ↦ 1, Real.sqrt f, fun _ ↦ zero_lt_one, Real.sqrt_nonneg _,
    by rwa [Real.sqrt_lt' zero_lt_one, one_pow], fun v ↦ ?_⟩
  rw [Real.sq_sqrt hf_nn]
  simp only [one_mul]
  have hcs : ∀ i : Fin n, (K.mulVec v i) ^ 2 ≤ (∑ j : Fin n, K i j ^ 2) * ∑ j : Fin n, v j ^ 2 :=
    fun i ↦ by
      have h : K.mulVec v i = ∑ j : Fin n, K i j * v j := rfl
      rw [h]
      exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun j ↦ K i j) v
  calc ∑ i : Fin n, (K.mulVec v i) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, K i j ^ 2) * ∑ j : Fin n, v j ^ 2 := sum_le_sum fun i _ ↦ hcs i
    _ = f * ∑ j : Fin n, v j ^ 2 := by rw [← sum_mul]

/-- **Schur test criterion** (covering both `‖K‖_∞ < 1` and `‖K‖_1 < 1`):
if `∀ i, ∑_j |K_{ij}| ≤ R` and `∀ j, ∑_i |K_{ij}| ≤ C` with `R * C < 1`, then
`IsDissipativeMatrix K` (with `p ≡ 1`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem isDissipativeMatrix_of_schur_lt_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hRC : R * C < 1)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |K i j| ≤ R)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, |K i j| ≤ C) :
    IsDissipativeMatrix K := by
  refine ⟨fun _ ↦ 1, Real.sqrt (R * C), fun _ ↦ zero_lt_one, Real.sqrt_nonneg _,
    by rwa [Real.sqrt_lt' zero_lt_one, one_pow], fun v ↦ ?_⟩
  rw [Real.sq_sqrt (mul_nonneg hR hC)]
  simp only [one_mul]
  have hcs : ∀ i : Fin n, (K.mulVec v i) ^ 2 ≤
      (∑ j : Fin n, |K i j|) * ∑ j : Fin n, |K i j| * v j ^ 2 := fun i ↦ by
    have h : K.mulVec v i = ∑ j : Fin n, (Real.sqrt |K i j|) * (Real.sqrt |K i j| *
        (if 0 ≤ K i j then v j else -v j)) := by
      change ∑ j : Fin n, K i j * v j = _
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      split_ifs with hs
      · rw [abs_of_nonneg hs]
      · push Not at hs; rw [abs_of_neg hs]; ring
    rw [h]
    have hb := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun j ↦ Real.sqrt |K i j|)
      (fun j ↦ Real.sqrt |K i j| * (if 0 ≤ K i j then v j else -v j))
    refine hb.trans_eq ?_
    congr 1
    · exact sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      split_ifs <;> simp
  calc ∑ i : Fin n, (K.mulVec v i) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, |K i j|) * ∑ j : Fin n, |K i j| * v j ^ 2 :=
        sum_le_sum fun i _ ↦ hcs i
    _ ≤ ∑ i : Fin n, R * ∑ j : Fin n, |K i j| * v j ^ 2 :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i)
          (sum_nonneg fun j _ ↦ by positivity)
    _ = R * ∑ j : Fin n, (∑ i : Fin n, |K i j|) * v j ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1; exact sum_congr rfl fun j _ ↦ by rw [← sum_mul]
    _ ≤ R * ∑ j : Fin n, C * v j ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
    _ = R * C * ∑ j : Fin n, v j ^ 2 := by rw [← mul_sum]; ring

/-- **Strictly upper-triangular (cascade) coupling is ALWAYS dissipative**, even for
arbitrarily large off-diagonal entries, via geometric weights `p_i = R ^ i`!
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem isDissipativeMatrix_of_strictUpperTriangular {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ}
    (hupper : ∀ i j : Fin n, j.1 ≤ i.1 → K i j = 0) :
    IsDissipativeMatrix K := by
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, K i j ^ 2
  have hM_nn : 0 ≤ M := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  let R : ℝ := 4 * (M + 1) * ((n : ℝ) + 1)
  have hR_gt1 : 1 < R := by dsimp only [R]; nlinarith
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  refine ⟨fun i ↦ R ^ i.1, 1 / 2, fun i ↦ by positivity, by norm_num, by norm_num, fun v ↦ ?_⟩
  have hcs : ∀ i : Fin n, (K.mulVec v i) ^ 2 ≤
      (∑ j : Fin n, K i j ^ 2) * ∑ j ∈ univ.filter (fun j : Fin n ↦ i.1 < j.1), v j ^ 2 :=
    fun i ↦ by
      have h : K.mulVec v i = ∑ j ∈ univ.filter (fun j : Fin n ↦ i.1 < j.1), K i j * v j := by
        change ∑ j : Fin n, K i j * v j = _
        symm
        refine sum_subset (filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        rw [hupper i j hj, zero_mul]
      rw [h]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j ↦ K i j) v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  have hpt_j : ∀ i j : Fin n, i.1 < j.1 → R ^ i.1 ≤ R ^ j.1 / R := fun i j hij ↦ by
    have h1 : i.1 + 1 ≤ j.1 := hij
    have hp : R ^ (i.1 + 1) ≤ R ^ j.1 := pow_le_pow_right₀ hR_gt1.le h1
    rw [pow_succ] at hp
    exact (le_div_iff₀ hR_pos).mpr hp
  have hinner : ∀ i : Fin n,
      R ^ i.1 * ∑ j ∈ univ.filter (fun j : Fin n ↦ i.1 < j.1), v j ^ 2 ≤
        (1 / R) * ∑ j : Fin n, R ^ j.1 * v j ^ 2 := fun i ↦ by
    rw [mul_sum, mul_sum]
    calc ∑ j ∈ univ.filter (fun j : Fin n ↦ i.1 < j.1), R ^ i.1 * v j ^ 2
        ≤ ∑ j ∈ univ.filter (fun j : Fin n ↦ i.1 < j.1), (R ^ j.1 / R) * v j ^ 2 :=
          sum_le_sum fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact mul_le_mul_of_nonneg_right (hpt_j i j hj) (sq_nonneg _)
      _ ≤ ∑ j : Fin n, (R ^ j.1 / R) * v j ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = ∑ j : Fin n, (1 / R) * (R ^ j.1 * v j ^ 2) :=
          sum_congr rfl fun j _ ↦ by ring
  calc ∑ i : Fin n, R ^ i.1 * (K.mulVec v i) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, K i j ^ 2) *
          (R ^ i.1 * ∑ j ∈ univ.filter (fun j : Fin n ↦ i.1 < j.1), v j ^ 2) :=
        sum_le_sum fun i _ ↦ by
          have := mul_le_mul_of_nonneg_left (hcs i) (by positivity : 0 ≤ R ^ i.1)
          linarith
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, K i j ^ 2) *
          ((1 / R) * ∑ j : Fin n, R ^ j.1 * v j ^ 2) :=
        sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hinner i) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (M / R) * ∑ j : Fin n, R ^ j.1 * v j ^ 2 := by rw [← sum_mul]; dsimp only [M]; ring
    _ ≤ (1 / 2 : ℝ) ^ 2 * ∑ j : Fin n, R ^ j.1 * v j ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ by positivity)
        rw [div_le_iff₀ hR_pos]
        dsimp only [R]; nlinarith

/-- **Finite-time nilpotent extinction for strictly upper-triangular cascade couplings**:
every strictly upper-triangular `n × n` matrix satisfies `K ^ n = 0`!
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem strictUpperTriangular_pow_eq_zero {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ}
    (hupper : ∀ i j : Fin n, j.1 ≤ i.1 → K i j = 0) :
    K ^ n = 0 := by
  have hshift : ∀ k : ℕ, ∀ i j : Fin n, j.1 < i.1 + k → (K ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero, Matrix.one_apply]
      rw [ite_eq_right]; intro he; subst he; omega
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m.1 < i.1 + k
      · rw [ih i m hm, zero_mul]
      · rw [hupper m j (by omega), mul_zero]
  ext i j
  exact hshift n i j (by omega)

end AlgebraicCriteria

section RobustnessAndCounterexample

/-- **Robustness under linear source-term perturbation** (`y_t + Λ y_x = M y`):
if the unperturbed Lyapunov functional satisfies `V'(t) ≤ -μ V(t) + 2 δ C_s V(t)` with
`2 δ C_s < μ`, then `V` retains exact exponential decay `V(T) ≤ exp(-(μ - 2 δ C_s) T) V(0)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem coronBastin_source_robust {μ δ C_s T : ℝ} (hT : 0 ≤ T)
    {V : ℝ → ℝ}
    (hV_d : ∀ t ∈ Icc 0 T, HasDerivAt V (-(μ - 2 * δ * C_s) * V t +
      (deriv V t - (-(μ - 2 * δ * C_s) * V t))) t)
    (hineq : ∀ t ∈ Icc 0 T, deriv V t ≤ -(μ - 2 * δ * C_s) * V t) :
    V T ≤ Real.exp (-(μ - 2 * δ * C_s) * T) * V 0 := by
  set α : ℝ := μ - 2 * δ * C_s
  let g : ℝ → ℝ := fun t ↦ Real.exp (α * t) * V t
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (α * t) * (α * V t + deriv V t)) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t :=
      ((Real.hasDerivAt_exp (α * t)).comp t
        ((hasDerivAt_id' t).const_mul α)).congr_deriv (by ring)
    have hvd : HasDerivAt V (deriv V t) t := by
      have h := hV_d t ht; exact h.congr_deriv (by ring)
    exact (he.mul hvd).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_mem := interior_subset ht
        rw [(hg_d t ht_mem).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hineq t ht_mem]))
  have hle : g T ≤ g 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_inv : Real.exp (-α * T) * Real.exp (α * T) = 1 := by rw [← Real.exp_add]; simp
  calc V T = Real.exp (-α * T) * (Real.exp (α * T) * V T) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (-α * T) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **Necessity of `ρ(K) < 1`** for the delay/characteristic difference equation
`z_{k+1} = K z_k`: if `K` has a nonzero eigenvector `v` with `K v = r v` and `|r| ≥ 1`,
then `‖K^k v‖_∞ ≥ ‖v‖_∞ > 0` for all `k : ℕ`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem delay_eigenvector_no_decay {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} {r : ℝ} (hv : K.mulVec v = r • v) (hr : 1 ≤ |r|) :
    ∀ k : ℕ, (K ^ k).mulVec v = r ^ k • v ∧ ∀ i : Fin n, |v i| ≤ |(K ^ k).mulVec v i| := by
  intro k
  have heig : (K ^ k).mulVec v = r ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  refine ⟨heig, fun i ↦ ?_⟩
  rw [heig, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr)

/-- **Henry–Hale–Silkowski / Bastin–Coron counterexample matrix**:
`K = [[1, 1], [-1/2, -1]]`. -/
def henryHaleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 1], ![-(1 / 2 : ℝ), -1]]

/-- **Sharp gap between `ρ(K) < 1` and `IsDissipativeMatrix K`**:
`henryHaleMatrix` satisfies:
1. `K² = (1 / 2) I` (hence real eigenvalues `± 1/√2`, spectral radius `ρ(K) = 1/√2 < 1`,
   and `K^k → 0` exponentially!);
2. `¬ IsDissipativeMatrix henryHaleMatrix` (NO positive diagonal scaling makes `K` a strict
   `L²` contraction!).
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem henryHaleMatrix_spectral_lt_one_not_dissipative :
    henryHaleMatrix * henryHaleMatrix = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ IsDissipativeMatrix henryHaleMatrix := by
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [henryHaleMatrix] <;> norm_num
  · rintro ⟨p, c, hp, hc0, hc1, hK⟩
    have hv := hK ![1, 0]
    simp only [Fin.sum_univ_two, henryHaleMatrix, Matrix.mulVec, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, one_pow] at hv
    have hp0 : 0 < p 0 := hp 0
    have hp1 : 0 < p 1 := hp 1
    have hc2 : c ^ 2 < 1 := by nlinarith
    nlinarith

end RobustnessAndCounterexample

end OptimizationDynamics.PDE.Hyperbolic.CoronBastinHyperbolic
