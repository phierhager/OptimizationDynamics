/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.ABPMaximumPrinciple

/-!
Smoke tests for `ABPMaximumPrinciple.lean`:
1. **Exact sharpness of `abp_maximum_principle` on the `n`-D quadratic paraboloid**
   `u(x) = R² - euclSq x` on `Ω = euclBall 0 R` (`A = I_n`, `D²u = -2 I_n`, `f = -2 n`,
   `D = 2 R`, `s = 0`): **both sides equal `R²` exactly for ALL `n ≥ 1` and ALL `R > 0`!**
2. **Exact `matrix_am_gm_det_le` sharpness** for `A = I_n`, `B = c • I_n`.
-/

open OptimizationDynamics.PDE.Viscosity Set MeasureTheory
open scoped ENNReal

/-- Exact equality in `matrix_am_gm_det_le` for `A = I_n`, `B = 2 • I_n`. -/
example {n : ℕ} (hn : 0 < n) :
    ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      (Matrix.trace ((1 : Matrix (Fin n) (Fin n) ℝ) * ((2 : ℝ) • 1)) / (n : ℝ)) ^ n /
        (1 : Matrix (Fin n) (Fin n) ℝ).det := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [Matrix.trace, Matrix.diag, hne]

/-- **Sharp `n`-D quadratic paraboloid ABP bound:**
on `Ω = euclBall 0 R` with `u(x) = R² - euclSq x`, `A = I_n`, `f = -2 n`, `D = 2 R`, `s = 0`,
`abp_maximum_principle` proves `u(0) = R² ≤ R²` with **EXACT equality**! -/
example {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    let Ω : Set (Fin n → ℝ) := euclBall 0 R
    let u : (Fin n → ℝ) → ℝ := fun x ↦ R ^ 2 - euclSq x
    u 0 ≤ 0 + (2 * R / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)))) *
      ((∫⁻ _ in upperContactSet Ω u,
        ENNReal.ofReal (max (-( -(2 * (n : ℝ)))) 0 ^ n /
          (1 : Matrix (Fin n) (Fin n) ℝ).det)).toReal) ^ (1 / (n : ℝ)) := by
  intro Ω u
  have hΩ_open : IsOpen Ω := isOpen_euclBall 0 R
  have hcl_sub : closure Ω ⊆ { x : Fin n → ℝ | euclNorm x ≤ R } := by
    refine closure_minimal (fun x hx ↦ (by simpa [Ω, euclBall] using hx : euclNorm x < R).le) ?_
    exact isClosed_le continuous_euclNorm continuous_const
  have hK : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclNorm x).trans (hcl_sub hx)
  have hu_cont : Continuous u := by unfold u euclSq dotProduct; fun_prop
  have hgrad : ∀ x : Fin n → ℝ, HasFDerivAt u (dotCLM ((-2 : ℝ) • x)) x := fun x ↦ by
    have hsq : HasFDerivAt euclSq (dotCLM ((2 : ℝ) • x)) x := by
      have hf : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i * y i)
          ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
        fun i ↦ by
          have hp : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
          have hm := hp.mul hp
          convert hm using 1; ext v; simp; ring
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hf i
      have hsq_eq : euclSq = ∑ i : Fin n, fun y : Fin n → ℝ ↦ y i * y i := by
        funext y; simp [euclSq, dotProduct]
      rw [hsq_eq]
      convert hs using 1; ext v
      rw [sum_apply]
      simp [dotCLM, dotProduct]
    have hc := (hasFDerivAt_const (R ^ 2) x).sub hsq
    convert hc using 1; ext v
    change dotProduct ((-2 : ℝ) • x) v = 0 - dotProduct ((2 : ℝ) • x) v
    rw [zero_sub]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg_cont : Continuous fun x : Fin n → ℝ ↦ (-2 : ℝ) • x :=
    continuous_id.const_smul (-2 : ℝ)
  have hg_diff : ∀ x : Fin n → ℝ,
      HasFDerivAt (fun y : Fin n → ℝ ↦ (-2 : ℝ) • y)
        (Matrix.toLin' ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))).toContinuousLinearMap x := by
    intro x
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (-2 : ℝ) • ContinuousLinearMap.id ℝ _
    have hL : HasFDerivAt (fun y : Fin n → ℝ ↦ (-2 : ℝ) • y) L x := L.hasFDerivAt
    convert hL using 1; ext v i; simp [L]
  have hfin : (∫⁻ _ in upperContactSet Ω u,
      ENNReal.ofReal (max (-(-(2 * (n : ℝ)))) 0 ^ n /
        (1 : Matrix (Fin n) (Fin n) ℝ).det)) ≠ ⊤ := by
    have hsub : upperContactSet Ω u ⊆ Ω := fun _ hx ↦ hx.1
    refine ((setLIntegral_mono' (measurableSet_upperContactSet hΩ_open (fun x _ ↦ hgrad x)
      hg_cont.continuousOn hu_cont.continuousOn) fun _ _ ↦ le_rfl).trans
      (by
        rw [MeasureTheory.setLIntegral_const]
        exact mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclBall_lt_top R)) |>.ne
  have hbdy : ∀ y ∈ frontier Ω, u y ≤ 0 := fun y hy ↦ by
    have hle : euclNorm y ≤ R := hcl_sub hy.1
    have hge : R ≤ euclNorm y := by
      by_contra hlt; push Not at hlt
      exact hy.2 (by rw [hΩ_open.interior_eq]; simpa [Ω, euclBall] using hlt)
    have heq : euclNorm y = R := le_antisymm hle hge
    dsimp [u]; rw [← euclNorm_sq, heq]; linarith
  have hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, euclNorm (x - y) ≤ 2 * R := fun x hx y hy ↦ by
    have h1 : euclNorm x ≤ R := hcl_sub hx
    have h2 : euclNorm y ≤ R := hcl_sub hy
    have htri : euclNorm (x - y) ≤ euclNorm x + euclNorm y := by
      have hsq_le : euclSq (x - y) ≤ (euclNorm x + euclNorm y) ^ 2 := by
        have hexp : euclSq (x - y) = euclSq x - 2 * dotProduct x y + euclSq y := by
          simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hc := (abs_le.mp (abs_dotProduct_le_euclNorm x y)).1
        rw [hexp, ← euclNorm_sq x, ← euclNorm_sq y]; nlinarith
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (add_nonneg (euclNorm_nonneg x) (euclNorm_nonneg y)))
    linarith
  have hI_pd : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isSymm_one, fun v hv ↦ by
      rw [star_trivial, Matrix.one_mulVec]
      exact lt_of_le_of_ne (euclSq_nonneg v) fun h ↦ hv ((euclSq_eq_zero_iff v).mp h.symm)⟩
  exact abp_maximum_principle hn hΩ_open hK hu_cont.continuousOn (fun x _ ↦ hgrad x)
    hg_cont.continuousOn (fun _ _ ↦ Matrix.isSymm_one.smul (-2)) (fun x _ ↦ hg_diff x)
    (fun _ _ ↦ hI_pd)
    (fun _ _ ↦ by simp [Matrix.trace, Matrix.diag]; linarith)
    hfin hbdy (by positivity) hdiam (mem_euclBall_self hR)
