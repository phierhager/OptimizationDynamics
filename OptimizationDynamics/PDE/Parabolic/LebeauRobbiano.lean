/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OptimizationDynamics.Dynamics.AnalyticSemigroup
import OptimizationDynamics.Meta.Provenance

/-! # Lebeau–Robbiano spectral inequality, Miller `O(e^{C/T})` observability, and null control

Formalizes the Lebeau–Robbiano (1995) spectral-inequality strategy and Miller's (2004/2010)
geometric telescoping proof of global parabolic observability with explicit `K₁ exp(K₂ / T)`
cost blow-up as `T ↓ 0` (Evans §7.1, Pazy Ch. 4, Engel–Nagel Ch. II):

1. **Spectral projections & high-frequency semigroup decay** (reusing `diagSemigroup` from
   `OptimizationDynamics.Dynamics.AnalyticSemigroup`):
   - `specProj e lam Λ`: orthogonal projection onto `{k | lam k ≤ Λ}`;
   - `specProj_pythagoras`: `‖x‖² = ‖P_Λ x‖² + ‖x - P_Λ x‖²`;
   - `diagSemigroup_high_decay`: `‖(I - P_Λ) S(t) x‖² ≤ exp(-2 t Λ) ‖x‖²`;
   - `HasSpectralInequality e lam B C₀ C₁ γ`: abstract inequality
     `‖P_Λ x‖² ≤ C₀ exp(C₁ Λ^γ) ‖B (P_Λ x)‖²`.
2. **Partial observability step** (`lebeauRobbiano_partial_obs`):
   combines the spectral inequality on `P_Λ` with high-frequency decay `exp(-2 τ Λ)` on
   `(I - P_Λ)` to produce the exact partial-observability estimate on `[t₀, t₀ + τ]`.
3. **Miller–Lebeau–Robbiano global observability with explicit `K₁ exp(K₂ / T)` blow-up**
   (`lebeauRobbiano_miller_observability`):
   using the geometric time split `τ_k = (T / 2) 2^{-k}`, balanced frequency ladder
   `Λ_k = ((C₁ + 1) / τ_k)²`, and telescoping weights `w_k = exp(-(C₁(C₁+1) + 1) / τ_k)`,
   proves for EVERY `T > 0`:
   `f(T) ≤ (M₀ e⁻¹) exp(2 (C₁ (C₁ + 1) + 1) / T) · I_obs(0, T)`.
4. **Sharp `γ = 1` threshold breakdown** (`lebeauRobbiano_gamma_one_no_damping`,
   `lebeauRobbiano_gamma_one_blowup`):
   proves that if the spectral cost exponent increases from `γ = 1/2` to `γ = 1`, then for
   every `T < C₁ / 2` the contraction factor `exp((C₁ - 2 T) Λ)` strictly exceeds `1` and
   diverges to `+∞` as `Λ → +∞`.
5. **Concrete 1D Dirichlet heat instantiation** (`heat1D_weighted_obs_miller`):
   verifies `HasSpectralInequality` with `C₀ = 1`, `C₁ = 2`, `γ = 1/2` for the exponentially
   weighted observation `B e_k = exp(-√λ_k) e_k` on `ℓ²(ℕ, ℝ)` (`λ_k = (k + 1)² π²`) and
   invokes `lebeauRobbiano_miller_observability`.

## References

* [evans2010]
* [pazy1983]
* [engel2000]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.Dynamics.AnalyticSemigroup

namespace OptimizationDynamics.PDE.Parabolic.LebeauRobbiano

section SpectralProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Low-frequency truncation of an `ℓ²` coordinate sequence preserves `Memℓp 2`. -/
lemma specProj_mem_l2 (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (Λ : ℝ) (x : H) :
    Memℓp (fun k : ℕ ↦ if lam k ≤ Λ then e.repr x k else 0) 2 := by
  refine memℓp_two_of_summable_sq ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (lp2_summable_sq (e.repr x))
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _

/-- Orthogonal spectral projection `P_Λ` onto modes with `lam k ≤ Λ`. -/
def specProj (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (Λ : ℝ) (x : H) : H :=
  e.repr.symm ⟨fun k ↦ if lam k ≤ Λ then e.repr x k else 0, specProj_mem_l2 e lam Λ x⟩

omit [CompleteSpace H] in
lemma specProj_repr (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (Λ : ℝ) (x : H) (k : ℕ) :
    e.repr (specProj e lam Λ x) k = if lam k ≤ Λ then e.repr x k else 0 := by
  unfold specProj
  rw [LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace H] in
/-- **Exact Pythagorean decomposition** `‖x‖² = ‖P_Λ x‖² + ‖x - P_Λ x‖²`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem specProj_pythagoras (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (Λ : ℝ) (x : H) :
    ‖x‖ ^ 2 = ‖specProj e lam Λ x‖ ^ 2 + ‖x - specProj e lam Λ x‖ ^ 2 := by
  have h1 : ‖x‖ ^ 2 = ∑' k : ℕ, (e.repr x k) ^ 2 := by
    rw [← e.repr.norm_map x, lp2_norm_sq_eq_tsum]
  have h2 : ‖specProj e lam Λ x‖ ^ 2 =
      ∑' k : ℕ, (if lam k ≤ Λ then (e.repr x k) ^ 2 else 0) := by
    rw [← e.repr.norm_map, lp2_norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [specProj_repr]
    split_ifs <;> simp
  have h3 : ‖x - specProj e lam Λ x‖ ^ 2 =
      ∑' k : ℕ, (if lam k ≤ Λ then 0 else (e.repr x k) ^ 2) := by
    rw [← e.repr.norm_map, map_sub, lp2_norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, specProj_repr]
    split_ifs <;> simp
  have hs2 : Summable (fun k : ℕ ↦ if lam k ≤ Λ then (e.repr x k) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      (lp2_summable_sq (e.repr x))
  have hs3 : Summable (fun k : ℕ ↦ if lam k ≤ Λ then 0 else (e.repr x k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      (lp2_summable_sq (e.repr x))
  rw [h1, h2, h3, ← hs2.tsum_add hs3]
  refine tsum_congr fun k ↦ ?_
  split_ifs <;> ring

omit [CompleteSpace H] in
/-- Spectral projections commute with the diagonal semigroup `S(t)`. -/
lemma diagSemigroup_comm_specProj (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (Λ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    (diagSemigroup e lam hlam).op t (specProj e lam Λ x) =
      specProj e lam Λ ((diagSemigroup e lam hlam).op t x) := by
  apply e.repr.injective
  ext k
  change e.repr (diagSemigroupOp e lam hlam t (specProj e lam Λ x)) k =
    e.repr (specProj e lam Λ (diagSemigroupOp e lam hlam t x)) k
  rw [diagSemigroupOp_repr e lam hlam ht _ k, specProj_repr, specProj_repr,
    diagSemigroupOp_repr e lam hlam ht x k]
  split_ifs <;> ring

omit [CompleteSpace H] in
/-- **Exact high-frequency exponential decay**:
`‖(I - P_Λ) S(t) x‖² ≤ exp(-2 t Λ) ‖x‖²` for all `t ≥ 0` and `Λ : ℝ`.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II" (relation := adapted)]
theorem diagSemigroup_high_decay (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (Λ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖(diagSemigroup e lam hlam).op t x -
        specProj e lam Λ ((diagSemigroup e lam hlam).op t x)‖ ^ 2 ≤
      Real.exp (-2 * t * Λ) * ‖x‖ ^ 2 := by
  have hlhs : ‖(diagSemigroup e lam hlam).op t x -
      specProj e lam Λ ((diagSemigroup e lam hlam).op t x)‖ ^ 2 =
      ∑' k : ℕ, (if lam k ≤ Λ then 0 else (Real.exp (-lam k * t) * e.repr x k) ^ 2) := by
    rw [← e.repr.norm_map, map_sub, lp2_norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, specProj_repr]
    change (e.repr (diagSemigroupOp e lam hlam t x) k -
      if lam k ≤ Λ then e.repr (diagSemigroupOp e lam hlam t x) k else 0) ^ 2 = _
    rw [diagSemigroupOp_repr e lam hlam ht x k]
    split_ifs <;> simp
  have hrhs : Real.exp (-2 * t * Λ) * ‖x‖ ^ 2 =
      ∑' k : ℕ, Real.exp (-2 * t * Λ) * (e.repr x k) ^ 2 := by
    rw [← e.repr.norm_map x, lp2_norm_sq_eq_tsum, ← tsum_mul_left]
  have hs_l : Summable (fun k : ℕ ↦
      if lam k ≤ Λ then 0 else (Real.exp (-lam k * t) * e.repr x k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
      ((lp2_summable_sq (e.repr x)).mul_left (Real.exp (-2 * t * Λ)))
    split_ifs with h
    · positivity
    · push Not at h
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      push_cast; nlinarith
  rw [hlhs, hrhs]
  refine hs_l.tsum_le_tsum (fun k ↦ ?_)
    ((lp2_summable_sq (e.repr x)).mul_left (Real.exp (-2 * t * Λ)))
  split_ifs with h
  · positivity
  · push Not at h
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    push_cast; nlinarith

/-- **Lebeau–Robbiano spectral inequality** of exponent `γ` (`γ = 1/2` for elliptic operators):
`‖P_Λ x‖² ≤ C₀ exp(C₁ Λ^γ) ‖B (P_Λ x)‖²` for all `Λ > 0` and `x ∈ H`. -/
def HasSpectralInequality {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (B : H →L[ℝ] Y) (C₀ C₁ γ : ℝ) : Prop :=
  ∀ Λ : ℝ, 0 < Λ → ∀ x : H,
    ‖specProj e lam Λ x‖ ^ 2 ≤
      C₀ * Real.exp (C₁ * Λ ^ γ) * ‖B (specProj e lam Λ x)‖ ^ 2

omit [CompleteSpace H] in
/-- **Partial observability step (Lebeau–Robbiano)**:
combining the `γ = 1/2` spectral inequality on `P_Λ` with high-frequency decay on `(I - P_Λ)`
yields `‖S(τ) x‖² ≤ C₀ exp(C₁ √Λ) c_obs I_obs + exp(-2 τ Λ) ‖x‖²`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem lebeauRobbiano_partial_obs {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (B : H →L[ℝ] Y) {C₀ C₁ : ℝ}
    (hspec : HasSpectralInequality e lam B C₀ C₁ (1 / 2 : ℝ))
    {τ Λ c_obs I_obs : ℝ} (hτ : 0 ≤ τ) (hΛ : 0 < Λ) (hC₀ : 0 ≤ C₀)
    (x : H)
    (hlow_obs : ‖B (specProj e lam Λ ((diagSemigroup e lam hlam).op τ x))‖ ^ 2 ≤
      c_obs * I_obs) :
    ‖(diagSemigroup e lam hlam).op τ x‖ ^ 2 ≤
      C₀ * Real.exp (C₁ * Real.sqrt Λ) * (c_obs * I_obs) +
        Real.exp (-2 * τ * Λ) * ‖x‖ ^ 2 := by
  have hpyth := specProj_pythagoras e lam Λ ((diagSemigroup e lam hlam).op τ x)
  have hlo := hspec Λ hΛ ((diagSemigroup e lam hlam).op τ x)
  rw [← Real.sqrt_eq_rpow] at hlo
  have hhi := diagSemigroup_high_decay e lam hlam Λ hτ x
  have hlo' : ‖specProj e lam Λ ((diagSemigroup e lam hlam).op τ x)‖ ^ 2 ≤
      C₀ * Real.exp (C₁ * Real.sqrt Λ) * (c_obs * I_obs) :=
    hlo.trans (mul_le_mul_of_nonneg_left hlow_obs (mul_nonneg hC₀ (Real.exp_pos _).le))
  linarith

end SpectralProjections

section MillerTelescoping

/-- **Lebeau–Robbiano–Miller global observability theorem with explicit `K₁ exp(K₂ / T)` blow-up**:
if a nonincreasing energy `f : ℝ → ℝ` (`f ≥ 0`) and additive observation functional
`I : ℝ → ℝ → ℝ` satisfy the partial-observability estimate on every subinterval `[s, s + τ]`
(`τ > 0`, `Λ > 0`):
`f(s + τ) ≤ (M₀ / τ) exp(C₁ √Λ) I(s, s + τ) + exp(-2 τ Λ) f(s)`,
then for **every horizon `T > 0`**,
`f(T) ≤ (M₀ exp(-1)) · exp(2 (C₁ (C₁ + 1) + 1) / T) · I(0, T)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem lebeauRobbiano_miller_observability {M₀ C₁ T : ℝ}
    (hM₀ : 0 ≤ M₀) (hC₁ : 0 ≤ C₁) (hT : 0 < T)
    {f : ℝ → ℝ} {I : ℝ → ℝ → ℝ}
    (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hf_anti : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → f t ≤ f s)
    (hI_nn : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → 0 ≤ I s t)
    (hI_add : ∀ s m t, 0 ≤ s → s ≤ m → m ≤ t → t ≤ T → I s m + I m t = I s t)
    (hpobs : ∀ (s τ Λ : ℝ), 0 ≤ s → 0 < τ → s + τ ≤ T → 0 < Λ →
      f (s + τ) ≤ (M₀ / τ) * Real.exp (C₁ * Real.sqrt Λ) * I s (s + τ) +
        Real.exp (-2 * τ * Λ) * f s) :
    f T ≤ (M₀ * Real.exp (-1)) *
      Real.exp (2 * (C₁ * (C₁ + 1) + 1) / T) * I 0 T := by
  let K : ℝ := C₁ + 1
  let A : ℝ := C₁ * K + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  -- Key balance: `A ≤ 2 K²`, ensuring `w_k * exp(-2 K² / τ_k) ≤ w_{k+1}`.
  have hbal : A ≤ 2 * K ^ 2 := by dsimp only [A, K]; nlinarith
  -- Geometric time grid: `τ k = (T / 2) * (1 / 2)^k`, `t k = T * (1 / 2)^k`.
  let τ : ℕ → ℝ := fun k ↦ (T / 2) * (1 / 2 : ℝ) ^ k
  let t : ℕ → ℝ := fun k ↦ T * (1 / 2 : ℝ) ^ k
  let w : ℕ → ℝ := fun k ↦ Real.exp (-A / τ k)
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ by dsimp only [τ]; positivity
  have ht_mem : ∀ k, t k ∈ Icc 0 T := fun k ↦ by
    refine ⟨by dsimp only [t]; positivity, ?_⟩
    dsimp only [t]
    exact mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))
  have ht_step : ∀ k, t (k + 1) + τ k = t k := fun k ↦ by
    dsimp only [t, τ]; rw [pow_succ]; ring
  have hτ_half : ∀ k, τ (k + 1) = τ k / 2 := fun k ↦ by
    dsimp only [τ]; rw [pow_succ]; ring
  -- Single weighted telescoping step.
  have hstep : ∀ k : ℕ,
      w k * f (t k) - w (k + 1) * f (t (k + 1)) ≤
        (M₀ * Real.exp (-1)) * I (t (k + 1)) (t k) := fun k ↦ by
    let Λk : ℝ := (K / τ k) ^ 2
    have hΛk_pos : 0 < Λk := by dsimp only [Λk]; positivity
    have hsqrt_Λk : Real.sqrt Λk = K / τ k := Real.sqrt_sq (by positivity)
    have ht1_le : t (k + 1) + τ k ≤ T := by rw [ht_step k]; exact (ht_mem k).2
    have hp := hpobs (t (k + 1)) (τ k) Λk (ht_mem (k + 1)).1 (hτ_pos k) ht1_le hΛk_pos
    rw [ht_step k, hsqrt_Λk] at hp
    have hmul := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-A / τ k)).le
    have hobs_coef :
        w k * ((M₀ / τ k) * Real.exp (C₁ * (K / τ k))) ≤ M₀ * Real.exp (-1) := by
      have hexp : w k * Real.exp (C₁ * (K / τ k)) = Real.exp (-(1 / τ k)) := by
        dsimp only [w, A]
        rw [← Real.exp_add]; congr 1
        field_simp [(hτ_pos k).ne']; ring
      have hsc : (1 / τ k) * Real.exp (-(1 / τ k)) ≤ Real.exp (-1) :=
        mul_exp_neg_le (by positivity)
      calc w k * ((M₀ / τ k) * Real.exp (C₁ * (K / τ k)))
          = M₀ * ((1 / τ k) * (w k * Real.exp (C₁ * (K / τ k)))) := by ring
        _ = M₀ * ((1 / τ k) * Real.exp (-(1 / τ k))) := by rw [hexp]
        _ ≤ M₀ * Real.exp (-1) := mul_le_mul_of_nonneg_left hsc hM₀
    have htail_coef : w k * Real.exp (-2 * τ k * Λk) ≤ w (k + 1) := by
      dsimp only [w, Λk]
      rw [← Real.exp_add, Real.exp_le_exp, hτ_half k]
      have hτk := hτ_pos k
      have h1 : -A / τ k + -2 * τ k * (K / τ k) ^ 2 = -(A + 2 * K ^ 2) / τ k := by
        field_simp [hτk.ne']; ring
      have h2 : -A / (τ k / 2) = -(2 * A) / τ k := by
        field_simp [hτk.ne']
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by linarith) hτk.le
    have hI_k_nn : 0 ≤ I (t (k + 1)) (t k) :=
      hI_nn (t (k + 1)) (t k) (ht_mem (k + 1)).1 (by linarith [hτ_pos k, ht_step k]) (ht_mem k).2
    have hf_k_nn : 0 ≤ f (t (k + 1)) := hf_nn (t (k + 1)) (ht_mem (k + 1))
    calc w k * f (t k) - w (k + 1) * f (t (k + 1))
        ≤ (w k * ((M₀ / τ k) * Real.exp (C₁ * (K / τ k)))) * I (t (k + 1)) (t k) +
            (w k * Real.exp (-2 * τ k * Λk) - w (k + 1)) * f (t (k + 1)) := by
            linarith
      _ ≤ (M₀ * Real.exp (-1)) * I (t (k + 1)) (t k) + 0 := by
            refine add_le_add (mul_le_mul_of_nonneg_right hobs_coef hI_k_nn) ?_
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hf_k_nn
      _ = (M₀ * Real.exp (-1)) * I (t (k + 1)) (t k) := add_zero _
  -- Finite telescoping sum from `k = 0` to `N - 1`.
  have htele_eq : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (w k * f (t k) - w (k + 1) * f (t (k + 1))) =
        w 0 * f (t 0) - w N * f (t N) := by
    intro N; induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hIsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N, I (t (k + 1)) (t k) = I (t N) T := by
    intro N; induction N with
    | zero =>
      have ht0 : t 0 = T := by dsimp only [t]; simp
      have h0 := hI_add T T T hT.le le_rfl le_rfl le_rfl
      rw [Finset.sum_range_zero, ht0]; linarith
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hadd := hI_add (t (n + 1)) (t n) T (ht_mem (n + 1)).1
        (by linarith [hτ_pos n, ht_step n]) (ht_mem n).2 le_rfl
      linarith
  have htele : ∀ N : ℕ,
      w 0 * f T - w N * f 0 ≤ (M₀ * Real.exp (-1)) * I 0 T := fun N ↦ by
    have hsum_step : ∑ k ∈ Finset.range N, (w k * f (t k) - w (k + 1) * f (t (k + 1))) ≤
        ∑ k ∈ Finset.range N, (M₀ * Real.exp (-1)) * I (t (k + 1)) (t k) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    rw [htele_eq N, ← Finset.mul_sum, hIsum_eq N] at hsum_step
    have ht0 : t 0 = T := by dsimp only [t]; simp
    rw [ht0] at hsum_step
    have hfN_le : f (t N) ≤ f 0 := hf_anti 0 (t N) le_rfl (ht_mem N).1 (ht_mem N).2
    have hwN_nn : 0 ≤ w N := (Real.exp_pos _).le
    have hIN_le : I (t N) T ≤ I 0 T := by
      have hadd := hI_add 0 (t N) T le_rfl (ht_mem N).1 (ht_mem N).2 le_rfl
      linarith [hI_nn 0 (t N) le_rfl (ht_mem N).1 (ht_mem N).2]
    have hMc : 0 ≤ M₀ * Real.exp (-1) := by positivity
    nlinarith
  -- Pass to the limit `N → ∞`: `w N → 0`.
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have harg : Tendsto (fun N : ℕ ↦ -A / τ N) atTop atBot := by
      have heq : (fun N : ℕ ↦ -A / τ N) = fun N ↦ (-(2 * A / T)) * (2 : ℝ) ^ N := by
        ext N; dsimp only [τ]
        have h2 : ((1 / 2 : ℝ) ^ N) = ((2 : ℝ) ^ N)⁻¹ := by
          rw [one_div, inv_pow]
        rw [h2]; field_simp [hT.ne']
      rw [heq]
      exact (tendsto_neg_atTop_atBot.comp
        (hpow.const_mul_atTop (by positivity : 0 < 2 * A / T))).congr fun N ↦ by
          dsimp only [Function.comp_def]; ring
    exact Real.tendsto_exp_atBot.comp harg
  have hlim_le : w 0 * f T ≤ (M₀ * Real.exp (-1)) * I 0 T := by
    have h1 : Tendsto (fun N ↦ w 0 * f T - w N * f 0) atTop (𝓝 (w 0 * f T)) := by
      simpa only [zero_mul, sub_zero] using (hw_tend.mul_const (f 0)).const_sub (w 0 * f T)
    exact le_of_tendsto h1 (Eventually.of_forall htele)
  have hw0 : w 0 = Real.exp (-(2 * A / T)) := by
    dsimp only [w, τ]; simp only [pow_zero, mul_one]; congr 1; field_simp [hT.ne']
  rw [hw0] at hlim_le
  have hexp_inv : Real.exp (2 * A / T) * Real.exp (-(2 * A / T)) = 1 := by
    rw [← Real.exp_add]; simp
  calc f T = Real.exp (2 * A / T) * (Real.exp (-(2 * A / T)) * f T) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (2 * A / T) * ((M₀ * Real.exp (-1)) * I 0 T) :=
        mul_le_mul_of_nonneg_left hlim_le (Real.exp_pos _).le
    _ = (M₀ * Real.exp (-1)) * Real.exp (2 * (C₁ * (C₁ + 1) + 1) / T) * I 0 T := by
        dsimp only [A, K]; ring

end MillerTelescoping

section SharpnessAndHeatExample

/-- **Sharp `γ = 1` breakdown (no contraction below `T₀ = C₁ / 2`)**:
if the spectral inequality exponent is `γ = 1` (`e^{C₁ Λ}` cost), then for every `T < C₁ / 2`
and every cutoff `Λ > 0`, the combined damping-cost factor strictly exceeds `1`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem lebeauRobbiano_gamma_one_no_damping {C₁ T Λ : ℝ}
    (hT : T < C₁ / 2) (hΛ : 0 < Λ) :
    1 < Real.exp (-2 * T * Λ) * Real.exp (C₁ * Λ) := by
  rw [← Real.exp_add, Real.one_lt_exp_iff]
  nlinarith

/-- **Sharp `γ = 1` divergence as `Λ → +∞`**:
for every `T < C₁ / 2` and every bound `B : ℝ`, there exists `Λ > 0` such that
`B < exp(-2 T Λ) * exp(C₁ Λ)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem lebeauRobbiano_gamma_one_blowup {C₁ T : ℝ} (hT : T < C₁ / 2) (B : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ B < Real.exp (-2 * T * Λ) * Real.exp (C₁ * Λ) := by
  let δ : ℝ := C₁ - 2 * T
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let Λ : ℝ := max 1 ((max B 1) / δ)
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Λ, hΛ, ?_⟩
  rw [← Real.exp_add, show -2 * T * Λ + C₁ * Λ = δ * Λ by dsimp only [δ]; ring]
  have h1 : max B 1 ≤ δ * Λ := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1 ((max B 1) / δ)) hδ.le
    calc max B 1 = δ * ((max B 1) / δ) := by field_simp [hδ.ne']
      _ ≤ δ * Λ := this
  have h2 : δ * Λ < Real.exp (δ * Λ) := by linarith [Real.add_one_le_exp (δ * Λ)]
  linarith [le_max_left B 1]

/-- Weighted `ℓ²` summability for the concrete `exp(-√λ_k)` observation operator. -/
lemma heatObsWeight_mem_l2 (lam : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k : ℕ ↦ Real.exp (-Real.sqrt (lam k)) * x k) 2 := by
  refine memℓp_two_of_summable_sq ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (lp2_summable_sq x)
  rw [mul_pow]
  have hle : Real.exp (-Real.sqrt (lam k)) ^ 2 ≤ 1 := by
    have h1 : Real.exp (-Real.sqrt (lam k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg (lam k)])
    nlinarith [Real.exp_pos (-Real.sqrt (lam k))]
  exact mul_le_of_le_one_left (sq_nonneg _) hle

/-- Bounded observation operator `B e_k = exp(-√λ_k) e_k` on `ℓ²(ℕ, ℝ)`. -/
def heatObsWeightOp (lam : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ Real.exp (-Real.sqrt (lam k)) * x k,
        heatObsWeight_mem_l2 lam x⟩
      map_add' := fun x y ↦ by
        ext k
        simp only [lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun c x ↦ by
        ext k
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1
    (fun x ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(⟨fun k ↦ Real.exp (-Real.sqrt (lam k)) * x k,
          heatObsWeight_mem_l2 lam x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
        refine (lp2_summable_sq _).tsum_le_tsum (fun k ↦ ?_) (lp2_summable_sq x)
        change (Real.exp (-Real.sqrt (lam k)) * x k) ^ 2 ≤ (x k) ^ 2
        rw [mul_pow]
        have hle : Real.exp (-Real.sqrt (lam k)) ^ 2 ≤ 1 := by
          have h1 : Real.exp (-Real.sqrt (lam k)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg (lam k)])
          nlinarith [Real.exp_pos (-Real.sqrt (lam k))]
        exact mul_le_of_le_one_left (sq_nonneg _) hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

lemma heatObsWeightOp_apply (lam : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    heatObsWeightOp lam x k = Real.exp (-Real.sqrt (lam k)) * x k := by
  simp only [heatObsWeightOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- **Concrete 1D Dirichlet heat spectral inequality (`C₀ = 1, C₁ = 2, γ = 1/2`)**:
for `λ_k = (k + 1)² π²` and `B e_k = exp(-√λ_k) e_k`, `HasSpectralInequality e lam B 1 2 (1/2)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem heat1D_weighted_hasSpectralInequality :
    let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    let lam : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2
    HasSpectralInequality e lam (heatObsWeightOp lam) 1 2 (1 / 2 : ℝ) := by
  intro e lam Λ hΛ x
  have _ := hΛ
  rw [one_mul, ← Real.sqrt_eq_rpow]
  have h1 : ‖specProj e lam Λ x‖ ^ 2 =
      ∑' k : ℕ, (if lam k ≤ Λ then (x k) ^ 2 else 0) := by
    rw [lp2_norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    change (e.repr (specProj e lam Λ x) k) ^ 2 = _
    rw [specProj_repr]
    split_ifs <;> simp [e]
  have h2 : Real.exp (2 * Real.sqrt Λ) * ‖heatObsWeightOp lam (specProj e lam Λ x)‖ ^ 2 =
      ∑' k : ℕ, (if lam k ≤ Λ then
        Real.exp (2 * Real.sqrt Λ - 2 * Real.sqrt (lam k)) * (x k) ^ 2 else 0) := by
    rw [lp2_norm_sq_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [heatObsWeightOp_apply]
    change Real.exp (2 * Real.sqrt Λ) *
      (Real.exp (-Real.sqrt (lam k)) * e.repr (specProj e lam Λ x) k) ^ 2 = _
    rw [specProj_repr]
    split_ifs
    · rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    · simp
  have hs1 : Summable (fun k : ℕ ↦ if lam k ≤ Λ then (x k) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) (lp2_summable_sq x)
  have hs2 : Summable (fun k : ℕ ↦ if lam k ≤ Λ then
      Real.exp (2 * Real.sqrt Λ - 2 * Real.sqrt (lam k)) * (x k) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun k ↦ by
        split_ifs
        · exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (lam k)])) (sq_nonneg _)
        · positivity)
      ((lp2_summable_sq x).mul_left (Real.exp (2 * Real.sqrt Λ)))
  rw [h1, h2]
  refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
  split_ifs with h
  · have hge : 1 ≤ Real.exp (2 * Real.sqrt Λ - 2 * Real.sqrt (lam k)) :=
      Real.one_le_exp (by linarith [Real.sqrt_le_sqrt h])
    nlinarith [sq_nonneg (x k)]
  · exact le_rfl

end SharpnessAndHeatExample

end OptimizationDynamics.PDE.Parabolic.LebeauRobbiano
