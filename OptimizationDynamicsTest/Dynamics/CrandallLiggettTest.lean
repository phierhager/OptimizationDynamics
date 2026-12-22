/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.CrandallLiggett
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Regressions for Banach-space accretive operators and Crandall–Liggett generation

Exercises the general Banach-space Crandall–Liggett exponential formula on:
1. A non-Hilbert `ℓ^∞` space (`Fin 2 → ℝ` with the sup norm) where inner-product methods do
   not apply;
2. Arbitrary growth/contraction modulus `ω : ℝ` (`A x = {-ω • x}`), verifying the sharp
   `exp (ω * t)` semigroup bound for positive, zero, and negative `ω`.
-/

open Filter Set Topology OptimizationDynamics SetValuedOperator

section ShiftOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- On any real Banach space, `A(x) = {-ω • x}` is `ω`-m-accretive for every `ω : ℝ`. -/
private theorem isOmegaMAccretive_neg_smul (ω : ℝ) :
    IsOmegaMAccretive (fun x : E ↦ {-ω • x}) ω := by
  refine ⟨?_, fun lam _ hlamω z ↦ ?_⟩
  · intro x y u' v' hu' hv' lam _
    rcases hu' with ⟨u, hu, rfl⟩
    rcases hv' with ⟨v, hv, rfl⟩
    rw [mem_singleton_iff] at hu hv
    subst hu hv
    simp [neg_smul]
  · have hd : 0 < 1 - lam * ω := sub_pos.mpr hlamω
    refine ⟨(1 - lam * ω)⁻¹ • z, -ω • ((1 - lam * ω)⁻¹ • z), rfl, ?_⟩
    have : (1 - lam * ω)⁻¹ • z + lam • (-ω • ((1 - lam * ω)⁻¹ • z)) =
        ((1 - lam * ω) * (1 - lam * ω)⁻¹) • z := by module
    rw [this, mul_inv_cancel₀ hd.ne', one_smul]

/-- For `A(x) = {-ω • x}`, the Crandall–Liggett exponential formula recovers `exp (ω * t) • x`
on any real Banach space (for positive, zero, or negative `ω`). -/
example (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    (isOmegaMAccretive_neg_smul (E := E) ω).mildEvolution t x = Real.exp (ω * t) • x := by
  have hA := isOmegaMAccretive_neg_smul (E := E) ω
  have hdom : x ∈ closure (opDomain fun y : E ↦ {-ω • y}) :=
    subset_closure ⟨-ω • x, rfl⟩
  have hlim := hA.crandall_liggett_exponential_formula hdom ht
  have hres : ∀ (lam : ℝ), 0 < lam → lam * ω < 1 →
      hA.resolvent lam = fun y : E ↦ (1 - lam * ω)⁻¹ • y := fun lam hlam hlamω ↦ by
    ext y
    have hfix := hA.1.resolvent_eq_of_mem hlam hlamω
      (hA.isAccretiveResolvent_resolvent hlam hlamω)
      (x := (1 - lam * ω)⁻¹ • y) (u := -ω • ((1 - lam * ω)⁻¹ • y)) rfl
    have heq : (1 - lam * ω)⁻¹ • y + lam • (-ω • ((1 - lam * ω)⁻¹ • y)) = y := by
      have : (1 - lam * ω)⁻¹ • y + lam • (-ω • ((1 - lam * ω)⁻¹ • y)) =
          ((1 - lam * ω) * (1 - lam * ω)⁻¹) • y := by module
      rw [this, mul_inv_cancel₀ (sub_pos.mpr hlamω).ne', one_smul]
    simpa only [heq] using hfix
  have hiter : ∀ (lam : ℝ), 0 < lam → lam * ω < 1 → ∀ (n : ℕ) (y : E),
      (hA.resolvent lam)^[n] y = (1 - lam * ω)⁻¹ ^ n • y := fun lam hlam hlamω n y ↦ by
    rw [hres lam hlam hlamω]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, Real.exp_zero, one_smul]
    exact (isOmegaMAccretive_neg_smul (E := E) ω).mildEvolution_zero x
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hstep_lim : Tendsto (fun n : ℕ ↦ (t / (n + 1 : ℝ)) * ω) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ t / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using h0.mul_const ω
    have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 - (ω * t) * s)) (-(ω * t)) 0 := by
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 (0 : ℝ) := hasDerivAt_id 0
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (ω * t) * s) (-(ω * t)) 0 := by
        simpa only [mul_one, zero_sub] using (hid.const_mul (ω * t)).const_sub 1
      simpa only [mul_zero, sub_zero, div_one] using h1.log (by norm_num)
    have hlog_lim : Tendsto (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * (-Real.log (1 - (t / (n + 1 : ℝ)) * ω)))
        atTop (𝓝 (ω * t)) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
          (Eventually.of_forall fun n ↦
            show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ from
              inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
      have hs := (hd.tendsto_slope_zero_right.comp hinv).neg
      simp only [neg_neg] at hs
      refine hs.congr fun n ↦ ?_
      simp only [Function.comp_def, smul_eq_mul, inv_inv, mul_zero, sub_zero, Real.log_one]
      rw [zero_add, show ω * t * ((n + 1 : ℕ) : ℝ)⁻¹ = (t / (n + 1 : ℝ)) * ω by push_cast; ring]
      ring
    have hexp_lim : Tendsto (fun n : ℕ ↦ (1 - (t / (n + 1 : ℝ)) * ω)⁻¹ ^ (n + 1))
        atTop (𝓝 (Real.exp (ω * t))) := by
      refine ((Real.continuous_exp.tendsto (ω * t)).comp hlog_lim).congr' ?_
      filter_upwards [hstep_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
      simp only [Function.comp_def, mul_neg, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log (sub_pos.mpr hn), inv_pow]
    have hsmul_lim : Tendsto (fun n : ℕ ↦ (1 - (t / (n + 1 : ℝ)) * ω)⁻¹ ^ (n + 1) • x)
        atTop (𝓝 (Real.exp (ω * t) • x)) := hexp_lim.smul_const x
    have hev_eq : (fun n : ℕ ↦ (hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] x) =ᶠ[atTop]
        fun n : ℕ ↦ (1 - (t / (n + 1 : ℝ)) * ω)⁻¹ ^ (n + 1) • x := by
      filter_upwards [hstep_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
      exact hiter (t / (n + 1 : ℝ)) (div_pos htp (by positivity)) hn (n + 1) x
    exact tendsto_nhds_unique hlim (hsmul_lim.congr' hev_eq.symm)

end ShiftOperator

section NonHilbertLInf

/-- Diagonal operator `(x 0, x 1) ↦ (x 0, 2 * x 1)` is `0`-m-accretive on the non-Hilbert
Banach space `(Fin 2 → ℝ, ‖·‖_∞)`. -/
private theorem isOmegaMAccretive_diag_linf :
    IsOmegaMAccretive
      (fun x : Fin 2 → ℝ ↦ {fun i : Fin 2 ↦ if i = 0 then x 0 else 2 * x 1}) 0 := by
  refine ⟨?_, fun lam hlam _ z ↦ ?_⟩
  · intro x y u' v' hu' hv' lam hlam
    rcases hu' with ⟨u, hu, rfl⟩
    rcases hv' with ⟨v, hv, rfl⟩
    rw [mem_singleton_iff] at hu hv
    subst hu hv
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    fin_cases i
    · refine le_trans ?_ (norm_le_pi_norm _ 0)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, zero_smul, add_zero, smul_eq_mul,
        ↓reduceIte, Real.norm_eq_abs]
      calc |x 0 - y 0| ≤ (1 + lam) * |x 0 - y 0| :=
            le_mul_of_one_le_left (abs_nonneg _) (by linarith)
        _ = |(1 + lam) * (x 0 - y 0)| := by
            rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + lam)]
        _ = |x 0 - y 0 + lam * (x 0 - y 0)| := by ring_nf
    · refine le_trans ?_ (norm_le_pi_norm _ 1)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, zero_smul, add_zero, smul_eq_mul,
        one_ne_zero, ↓reduceIte, Real.norm_eq_abs]
      calc |x 1 - y 1| ≤ (1 + 2 * lam) * |x 1 - y 1| :=
            le_mul_of_one_le_left (abs_nonneg _) (by linarith)
        _ = |(1 + 2 * lam) * (x 1 - y 1)| := by
            rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + 2 * lam)]
        _ = |x 1 - y 1 + lam * (2 * x 1 - 2 * y 1)| := by ring_nf
  · let x : Fin 2 → ℝ := fun i ↦ if i = 0 then z 0 / (1 + lam) else z 1 / (1 + 2 * lam)
    refine ⟨x, fun i ↦ if i = 0 then x 0 else 2 * x 1, rfl, ?_⟩
    ext i
    fin_cases i <;> simp [x] <;> field_simp

/-- On `(Fin 2 → ℝ, ‖·‖_∞)`, the constructed Crandall–Liggett flow is a genuine native
`Flow NNReal` contraction semigroup. -/
example (t : NNReal) (p q : closure (opDomain
    (fun x : Fin 2 → ℝ ↦ {fun i : Fin 2 ↦ if i = 0 then x 0 else 2 * x 1}))) :
    dist ((isOmegaMAccretive_diag_linf).mildSemiflow t p)
         ((isOmegaMAccretive_diag_linf).mildSemiflow t q) ≤ dist p q := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    isOmegaMAccretive_diag_linf.mildSemiflow_exp_bound t p q

end NonHilbertLInf
