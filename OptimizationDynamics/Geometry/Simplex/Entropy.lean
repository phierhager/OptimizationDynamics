/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Entropy, softmax, and the log partition

The Gibbs variational principle relates the entropy-regularized linear objective
to the log partition and its derivative.

The relative entropy lemmas take a strictly positive reference distribution, so
the divergence is real-valued throughout their stated domains.
-/

@[expose] public section

open Finset Real InformationTheory

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι]

/-- The *log-sum-exp* (log-partition) function `logSumExp y = log ∑ᵢ exp yᵢ`. -/
noncomputable def logSumExp (y : ι → ℝ) : ℝ :=
  Real.log (∑ i, Real.exp (y i))

/-- The *softmax* (Gibbs, logit) distribution `softmax y i = exp yᵢ / ∑ⱼ exp yⱼ`. -/
noncomputable def softmax (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.exp (y i) / ∑ j, Real.exp (y j)

theorem softmax_apply (y : ι → ℝ) (i : ι) :
    softmax y i = Real.exp (y i) / ∑ j, Real.exp (y j) := rfl

theorem softmax_nonneg (y : ι → ℝ) (i : ι) : 0 ≤ softmax y i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

variable [Nonempty ι]

theorem sum_exp_pos (y : ι → ℝ) : 0 < ∑ i, Real.exp (y i) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem exp_logSumExp (y : ι → ℝ) : Real.exp (logSumExp y) = ∑ i, Real.exp (y i) :=
  Real.exp_log (sum_exp_pos y)

theorem softmax_pos (y : ι → ℝ) (i : ι) : 0 < softmax y i :=
  div_pos (Real.exp_pos _) (sum_exp_pos y)

@[simp]
theorem sum_softmax (y : ι → ℝ) : ∑ i, softmax y i = 1 := by
  simp only [softmax_apply, ← Finset.sum_div]
  exact div_self (sum_exp_pos y).ne'

theorem softmax_mem_positiveSimplex (y : ι → ℝ) : softmax y ∈ positiveSimplex ι :=
  ⟨softmax_pos y, sum_softmax y⟩

theorem softmax_mem_simplex (y : ι → ℝ) : softmax y ∈ simplex ι :=
  positiveSimplex_subset_simplex (softmax_mem_positiveSimplex y)

/-- `softmax y i = exp (yᵢ - logSumExp y)`. -/
theorem softmax_eq_exp_sub (y : ι → ℝ) (i : ι) :
    softmax y i = Real.exp (y i - logSumExp y) := by
  rw [Real.exp_sub, exp_logSumExp, softmax_apply]

theorem log_softmax (y : ι → ℝ) (i : ι) : Real.log (softmax y i) = y i - logSumExp y := by
  rw [softmax_eq_exp_sub, Real.log_exp]

theorem logSumExp_add_const (y : ι → ℝ) (c : ℝ) :
    logSumExp (fun i ↦ y i + c) = logSumExp y + c := by
  have h : ∑ i, Real.exp (y i + c) = (∑ i, Real.exp (y i)) * Real.exp c := by
    simp only [Real.exp_add, Finset.sum_mul]
  rw [logSumExp, h, Real.log_mul (sum_exp_pos y).ne' (Real.exp_ne_zero c), Real.log_exp,
    logSumExp]

/-- Softmax ignores constant shifts of the scores. -/
theorem softmax_add_const (y : ι → ℝ) (c : ℝ) : softmax (fun i ↦ y i + c) = softmax y := by
  funext i
  rw [softmax_eq_exp_sub, softmax_eq_exp_sub, logSumExp_add_const]
  ring_nf

/-- Softmax of a constant score vector is the barycenter of the simplex. -/
theorem softmax_const (c : ℝ) : softmax (fun _ : ι ↦ c) = simplexBarycenter ι := by
  funext i
  simp only [softmax_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, simplexBarycenter]
  field_simp

omit [Nonempty ι] in
/-- On the positive simplex, softmax inverts the coordinatewise logarithm. -/
theorem softmax_log {x : ι → ℝ} (hx : x ∈ positiveSimplex ι) :
    softmax (fun i ↦ Real.log (x i)) = x := by
  funext i
  have hsum : ∑ j, Real.exp (Real.log (x j)) = 1 := by
    rw [← hx.2]
    exact Finset.sum_congr rfl fun j _ ↦ Real.exp_log (hx.1 j)
  rw [softmax_apply, hsum, div_one, Real.exp_log (hx.1 i)]

theorem continuous_logSumExp : Continuous (logSumExp : (ι → ℝ) → ℝ) := by
  refine (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).rexp).log fun y ↦ ?_
  exact (sum_exp_pos y).ne'

theorem continuous_softmax : Continuous (softmax : (ι → ℝ) → ι → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  exact (continuous_apply i).rexp.div (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).rexp)
    fun y ↦ (sum_exp_pos y).ne'

/-- The derivative of the log-partition function is the softmax pairing. -/
theorem hasFDerivAt_logSumExp (y : ι → ℝ) :
    HasFDerivAt logSumExp
      (∑ i, softmax y i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) y := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasFDerivAt_apply (𝕜 := ℝ) i y).exp).log (sum_exp_pos y).ne'
  refine h.congr_fderiv ?_
  ext c
  simp [softmax_apply, div_eq_inv_mul, Finset.mul_sum, mul_assoc]

/-- **The softmax Jacobian along a line**: the derivative of `t ↦ softmax (b + t c) i` is
`pᵢ (cᵢ - ∑ⱼ pⱼ cⱼ)` with `p = softmax (b + t c)`. -/
theorem hasDerivAt_softmax_add_smul (b c : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s ↦ softmax (b + s • c) i)
      (softmax (b + t • c) i * (c i - ∑ j, softmax (b + t • c) j * c j)) t := by
  have hexp : ∀ j, HasDerivAt (fun s ↦ Real.exp ((b + s • c) j))
      (Real.exp ((b + t • c) j) * c j) t := by
    intro j
    have h : HasDerivAt (fun s : ℝ ↦ b j + s * c j) (c j) t := by
      simpa using ((hasDerivAt_id t).mul_const (c j)).const_add (b j)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.exp
  have hZ : HasDerivAt (fun s ↦ ∑ j, Real.exp ((b + s • c) j))
      (∑ j, Real.exp ((b + t • c) j) * c j) t :=
    HasDerivAt.fun_sum fun j _ ↦ hexp j
  have hZpos := sum_exp_pos (b + t • c)
  have hd := (hexp i).div hZ hZpos.ne'
  refine hd.congr_deriv ?_
  have hsum : ∑ j, softmax (b + t • c) j * c j =
      (∑ j, Real.exp ((b + t • c) j) * c j) / ∑ j, Real.exp ((b + t • c) j) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [softmax_apply]; ring
  rw [hsum, softmax_apply]
  field_simp

/-- Softmax is `2`-Lipschitz in the supremum norm. -/
theorem lipschitzWith_softmax : LipschitzWith 2 (softmax : (ι → ℝ) → ι → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro y x
  rw [dist_eq_norm, dist_eq_norm]
  change ‖softmax y - softmax x‖ ≤ 2 * ‖y - x‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  let c := y - x
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hasDerivAt_softmax_add_smul x c i t).hasDerivWithinAt)
    (C := 2 * ‖c‖) (fun t _ ↦ ?_)
  · simpa [c] using h
  have hpt := softmax_mem_simplex (x + t • c)
  have hc : ∀ j, ‖c j‖ ≤ ‖c‖ := fun j ↦ norm_le_pi_norm c j
  have hmean : ‖∑ j, softmax (x + t • c) j * c j‖ ≤ ‖c‖ := by
    calc
      _ ≤ ∑ j, ‖softmax (x + t • c) j * c j‖ := norm_sum_le _ _
      _ ≤ ∑ j, softmax (x + t • c) j * ‖c‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (hpt.1 j)]
        exact mul_le_mul_of_nonneg_left (hc j) (hpt.1 j)
      _ = ‖c‖ := by rw [← Finset.sum_mul, hpt.2, one_mul]
  rw [norm_mul, Real.norm_of_nonneg (hpt.1 i)]
  calc
    _ ≤ ‖c i - ∑ j, softmax (x + t • c) j * c j‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (le_one_of_mem_simplex hpt i)
    _ ≤ ‖c i‖ + ‖∑ j, softmax (x + t • c) j * c j‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [hc i]

section Entropy

omit [Nonempty ι]

/-- The *negative Shannon entropy* `negEntropy p = ∑ i, pᵢ log pᵢ`. -/
noncomputable def negEntropy (p : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i)

/-- Negative Shannon entropy is convex, including at the boundary of the simplex. -/
theorem convexOn_negEntropy : ConvexOn ℝ (simplex ι) (negEntropy : (ι → ℝ) → ℝ) := by
  refine ⟨convex_simplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [negEntropy, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply]
  exact Finset.sum_le_sum fun i _ ↦ Real.convexOn_mul_log.2 (hx.1 i) (hy.1 i) ha hb hab

/-- On the relative interior, the ambient derivative of negative entropy has
coefficients `1 + log pᵢ`. -/
theorem hasFDerivAt_negEntropy {p : ι → ℝ} (hp : p ∈ positiveSimplex ι) :
    HasFDerivAt negEntropy
      (∑ i, (Real.log (p i) + 1) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) p := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_mul_log (hp.1 i).ne').comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℝ) i p)

/-- The *relative entropy* (Kullback–Leibler divergence) `KL(p‖q) = ∑ i, pᵢ (log pᵢ - log qᵢ)`.
This formula represents the divergence when `q` is strictly positive and uses
the convention `0 log 0 = 0`. -/
noncomputable def relativeEntropy (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * (Real.log (p i) - Real.log (q i))

@[simp]
theorem relativeEntropy_self (p : ι → ℝ) : relativeEntropy p p = 0 := by
  simp [relativeEntropy]

/-- Two relative entropies with a common first argument differ by a log-likelihood pairing. -/
theorem relativeEntropy_sub_relativeEntropy (u a b : ι → ℝ) :
    relativeEntropy u a - relativeEntropy u b =
      ∑ i, u i * (Real.log (b i) - Real.log (a i)) := by
  simp only [relativeEntropy, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The scalar identity `b klFun (a / b) = a (log a - log b) + b - a` for `a ≥ 0`, `b > 0`. -/
theorem mul_klFun_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b * klFun (a / b) = a * (Real.log a - Real.log b) + b - a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [klFun_apply]
  · rw [klFun_apply, Real.log_div ha.ne' hb.ne']
    field_simp

/-- Relative entropy as the `q`-average of the scalar integrand `klFun`. -/
theorem relativeEntropy_eq_sum_klFun {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsum : ∑ i, p i = ∑ i, q i) :
    relativeEntropy p q = ∑ i, q i * klFun (p i / q i) := by
  simp only [fun i ↦ mul_klFun_div (hp i) (hq i), relativeEntropy, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hsum]
  ring

/-- **Gibbs' inequality**: `0 ≤ KL(p‖q)` for `p ≥ 0`, `q > 0` with equal total mass. -/
theorem relativeEntropy_nonneg {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsum : ∑ i, p i = ∑ i, q i) : 0 ≤ relativeEntropy p q := by
  rw [relativeEntropy_eq_sum_klFun hp hq hsum]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hq i).le (klFun_nonneg (div_nonneg (hp i) (hq i).le))

/-- Gibbs' inequality on the simplex. -/
theorem relativeEntropy_nonneg_of_mem {p q : ι → ℝ} (hp : p ∈ simplex ι)
    (hq : q ∈ positiveSimplex ι) : 0 ≤ relativeEntropy p q :=
  relativeEntropy_nonneg hp.1 hq.1 (by rw [hp.2, hq.2])

/-- Equality in Gibbs' inequality: `KL(p‖q) = 0 ↔ p = q`. -/
theorem relativeEntropy_eq_zero_iff {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsum : ∑ i, p i = ∑ i, q i) : relativeEntropy p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ relativeEntropy_self p⟩
  rw [relativeEntropy_eq_sum_klFun hp hq hsum] at h
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ q i * klFun (p i / q i) := fun i _ ↦
    mul_nonneg (hq i).le (klFun_nonneg (div_nonneg (hp i) (hq i).le))
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h i (Finset.mem_univ i)
  have hk : klFun (p i / q i) = 0 := (mul_eq_zero.mp hi).resolve_left (hq i).ne'
  have := (klFun_eq_zero_iff (div_nonneg (hp i) (hq i).le)).1 hk
  rwa [div_eq_one_iff_eq (hq i).ne'] at this

private theorem sq_sub_div_four_le_entropy_term {a b : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb : 0 < b) (hb₁ : b ≤ 1) :
    (a - b) ^ 2 / 4 ≤ a * (Real.log a - Real.log b) + b - a := by
  have hrₐ := Real.sq_sqrt ha
  have hrᵦ := Real.sq_sqrt hb.le
  have hroot : (a - b) ^ 2 / 4 ≤ (√a - √b) ^ 2 := by
    have hsum : √a + √b ≤ 2 := by
      have h₁ := Real.sqrt_le_sqrt ha₁
      have h₂ := Real.sqrt_le_sqrt hb₁
      rw [Real.sqrt_one] at h₁ h₂
      linarith
    have hs := (sq_le_sq₀ (by positivity) (show (0 : ℝ) ≤ 2 by norm_num)).mpr hsum
    have hd : a - b = (√a - √b) * (√a + √b) := by nlinarith only [hrₐ, hrᵦ]
    rw [hd, mul_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (√a - √b))]
  apply hroot.trans
  rcases ha.eq_or_lt with rfl | ha
  · simp only [Real.sqrt_zero, zero_sub, neg_sq, hrᵦ, zero_mul, zero_add, sub_zero, le_refl]
  · have hq := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha))
    rw [Real.log_div (Real.sqrt_pos.mpr hb).ne' (Real.sqrt_pos.mpr ha).ne',
      Real.log_sqrt hb.le, Real.log_sqrt ha.le] at hq
    have hm : a * (√b / √a) = √a * √b := by
      field_simp [(Real.sqrt_pos.mpr ha).ne']
      nlinarith only [hrₐ, congrArg (fun z : ℝ ↦ z * √b) hrₐ]
    have hmul := mul_le_mul_of_nonneg_left hq ha.le
    rw [mul_sub a _ 1, hm, mul_one] at hmul
    nlinarith only [hmul, hrₐ, hrᵦ]

/-- Relative entropy controls each squared coordinate error on the simplex. -/
theorem sq_sub_le_four_mul_relativeEntropy {p q : ι → ℝ} (hp : p ∈ simplex ι)
    (hq : q ∈ positiveSimplex ι) (i : ι) : (p i - q i) ^ 2 ≤ 4 * relativeEntropy p q := by
  let e (j : ι) := (p j - q j) ^ 2 / 4
  have he : e i ≤ ∑ j, e j := single_le_sum (fun j _ ↦ by dsimp [e]; positivity) (mem_univ i)
  have hs : ∑ j, e j ≤ relativeEntropy p q := by
    have h := sum_le_sum (s := (univ : Finset ι)) fun j _ ↦
      sq_sub_div_four_le_entropy_term (hp.1 j) (le_one_of_mem_simplex hp j)
        (hq.1 j) (le_one_of_mem_simplex (positiveSimplex_subset_simplex hq) j)
    simpa only [e, sum_sub_distrib, sum_add_distrib, hp.2, hq.2, add_sub_cancel_right,
      relativeEntropy] using h
  have h := he.trans hs
  dsimp [e] at h
  linarith

/-- With the first argument fixed on the simplex, relative entropy is
continuous at the diagonal, including when some of its coordinates vanish. -/
theorem continuousAt_relativeEntropy_self {p : ι → ℝ} (hp : p ∈ simplex ι) :
    ContinuousAt (relativeEntropy p) p := by
  unfold relativeEntropy
  apply tendsto_finsetSum
  intro i _
  change ContinuousAt (fun q : ι → ℝ ↦ p i * (Real.log (p i) - Real.log (q i))) p
  rcases (hp.1 i).eq_or_lt with hi | hi
  · simp only [← hi, zero_mul, continuousAt_const]
  · have hlog : ContinuousAt (fun q : ι → ℝ ↦ Real.log (q i)) p :=
      (Real.continuousAt_log hi.ne').tendsto.comp (continuousAt_apply i p).tendsto
    exact continuousAt_const.mul (continuousAt_const.sub hlog)

end Entropy

/-- **Relative entropy from a softmax** (the entropic Fenchel coupling): for `∑ i, νᵢ = 1`,
`KL(ν‖softmax y) = logSumExp y - ∑ i, νᵢ yᵢ + negEntropy ν`. -/
theorem relativeEntropy_softmax {ν : ι → ℝ} (hν : ∑ i, ν i = 1) (y : ι → ℝ) :
    relativeEntropy ν (softmax y) = logSumExp y - ∑ i, ν i * y i + negEntropy ν := by
  simp only [relativeEntropy, log_softmax, negEntropy]
  have : ∑ i, ν i * (Real.log (ν i) - (y i - logSumExp y)) =
      ∑ i, ν i * Real.log (ν i) - ∑ i, ν i * y i + (∑ i, ν i) * logSumExp y := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [this, hν]
  ring

/-- **Gibbs' variational identity**:
`logSumExp y = ∑ i, softmax y i * yᵢ - negEntropy (softmax y)`. -/
theorem logSumExp_eq_sum_softmax_mul_sub_negEntropy (y : ι → ℝ) :
    logSumExp y = ∑ i, softmax y i * y i - negEntropy (softmax y) := by
  have h := relativeEntropy_softmax (sum_softmax y) y
  rw [relativeEntropy_self] at h
  linarith

/-- **Gibbs' inequality, variational form**: `∑ i, νᵢ yᵢ - negEntropy ν ≤ logSumExp y` for every
`ν ∈ Δ(ι)`. -/
theorem sum_mul_sub_negEntropy_le_logSumExp {ν : ι → ℝ} (hν : ν ∈ simplex ι) (y : ι → ℝ) :
    ∑ i, ν i * y i - negEntropy ν ≤ logSumExp y := by
  have h := relativeEntropy_nonneg_of_mem hν (softmax_mem_positiveSimplex y)
  rw [relativeEntropy_softmax hν.2] at h
  linarith

end OptimizationDynamics
