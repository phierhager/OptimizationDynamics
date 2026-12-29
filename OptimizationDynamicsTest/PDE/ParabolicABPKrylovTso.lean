/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.ParabolicABPKrylovTso

/-!
Smoke tests for `ParabolicABPKrylovTso.lean`:
1. Exact equality of `parabolic_am_gm_det_le` at `τ = 1, A = I_n, B = I_n` (`n ≥ 1`).
2. Exact 2D Jacobian determinant `paraMapJac_det` check.
3. Direct `parabolic_abp_weak_max` instantiation on `-t * (R² - ‖x‖²)` and direct
   `parabolic_abp_maximum_principle` instantiation on `u(x, t) = t * (R² - ‖x‖²)` on
   `euclBall 0 R × (0, T)` (`A = I_n, s = 0, u_t - Δu = (R² - ‖x‖²) + 2 n t > 0`).
-/

open OptimizationDynamics.PDE.Viscosity Set MeasureTheory
open scoped ENNReal

/-- Exact equality of `parabolic_am_gm_det_le` at `τ = 1, A = I_n, B = I_n` (`n ≥ 1`). -/
example {n : ℕ} (hn : 0 < n) :
    let I := (1 : Matrix (Fin n) (Fin n) ℝ)
    (1 : ℝ) * I.det = (((1 : ℝ) + (I * I).trace) / ((n : ℝ) + 1)) ^ (n + 1) / I.det := by
  have hnp1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Matrix.det_one, Matrix.trace_one, Fintype.card_fin, one_mul, div_one]
  rw [show ((1 : ℝ) + (n : ℝ)) / ((n : ℝ) + 1) = 1 by field_simp [hnp1.ne']; ring, one_pow]

/-- Exact 2D block Jacobian determinant check `det (paraMapJac x H q v) = H.det * v`. -/
example (x q : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ) :
    (paraMapJac x H q v).det = (H 0 0 * H 1 1 - H 0 1 * H 1 0) * v := by
  rw [paraMapJac_det, Matrix.det_fin_two]

/-- Direct `parabolic_abp_weak_max` and `parabolic_abp_maximum_principle` instantiations on the
`n`-D parabolic paraboloid `u(x, t) = t * (R² - ‖x‖²)` (and `-u`) on `B_R(0) × (0, T)`. -/
example {n : ℕ} (hn : 0 < n) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    let Ω := euclBall (0 : Fin n → ℝ) R
    let u : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ timeOf y * (R ^ 2 - euclSq (spaceOf y))
    let f : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ (R ^ 2 - euclSq (spaceOf y)) + 2 * (n : ℝ) * timeOf y
    (∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, -(t * (R ^ 2 - euclSq x)) ≤ 0) ∧
    (∀ t ∈ Ioo 0 T,
      u (mkXT 0 t) ≤ (((n : ℝ) + 1) / unitBallVol n) ^ (1 / ((n : ℝ) + 1)) *
        ((2 * R) ^ ((n : ℝ) / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) *
        (∫⁻ y in parabolicContactSet Ω T u ∩ { y | 0 < u y },
          ENNReal.ofReal
            (max (f y) 0 ^ (n + 1) / (1 : Matrix (Fin n) (Fin n) ℝ).det)).toReal ^
          (1 / ((n : ℝ) + 1))) := by
  intro Ω u f
  have hΩ_open : IsOpen Ω := isOpen_euclBall 0 R
  have hcl_sub : closure Ω ⊆ { x : Fin n → ℝ | euclNorm x ≤ R } :=
    closure_minimal (fun x hx ↦ (by simpa [Ω, euclBall] using hx : euclNorm x < R).le)
      (isClosed_le continuous_euclNorm continuous_const)
  have hK : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclNorm x).trans (hcl_sub hx)
  have hdiam : ∀ x ∈ closure Ω, ∀ z ∈ closure Ω, euclNorm (x - z) ≤ 2 * R := fun x hx z hz ↦ by
    have hsq : euclSq (x - z) ≤ (euclNorm x + euclNorm z) ^ 2 := by
      have hexp : euclSq (x - z) = euclSq x + euclSq z - 2 * dotProduct x z := by
        unfold euclSq dotProduct
        calc ∑ i : Fin n, (x i - z i) * (x i - z i)
            = ∑ i : Fin n, (x i * x i + z i * z i - 2 * (x i * z i)) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcs : -dotProduct x z ≤ euclNorm x * euclNorm z :=
        (neg_le_abs _).trans (abs_dotProduct_le_euclNorm x z)
      rw [hexp, ← euclNorm_sq x, ← euclNorm_sq z]; nlinarith
    have htri : euclNorm (x - z) ≤ euclNorm x + euclNorm z :=
      (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (add_nonneg (euclNorm_nonneg x) (euclNorm_nonneg z)))
    have hx_le : euclNorm x ≤ R := hcl_sub hx
    have hz_le : euclNorm z ≤ R := hcl_sub hz
    linarith
  have hI_pd : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x hx ↦ by
      simp only [Matrix.one_mulVec, star_trivial]
      by_contra hle; push Not at hle
      exact hx ((euclSq_eq_zero_iff x).mp (le_antisymm hle (euclSq_nonneg x)))⟩
  let g : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun y ↦ (-2 * timeOf y) • spaceOf y
  let H : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ (-2 * timeOf y) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let q : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun y ↦ (-2 : ℝ) • spaceOf y
  let v : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ R ^ 2 - euclSq (spaceOf y)
  have hu_cont : Continuous u := by
    change Continuous fun y : Fin (n + 1) → ℝ ↦
      y (Fin.last n) * (R ^ 2 - ∑ r : Fin n, y r.castSucc * y r.castSucc)
    fun_prop
  have hg_cont : Continuous g := continuous_pi fun r ↦ by
    change Continuous fun y : Fin (n + 1) → ℝ ↦ (-2 * y (Fin.last n)) * y r.castSucc
    fun_prop
  have hu_fd : ∀ y : Fin (n + 1) → ℝ, HasFDerivAt u (dotCLM (mkXT (g y) (v y))) y := fun y ↦ by
    have hsq : HasFDerivAt (fun z : Fin (n + 1) → ℝ ↦ euclSq (spaceOf z))
        (∑ r : Fin n, (2 * spaceOf y r) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc) y := by
      change HasFDerivAt (fun z ↦ ∑ r : Fin n, z r.castSucc * z r.castSucc) _ y
      refine (HasFDerivAt.fun_sum fun r _ ↦
        (hasFDerivAt_apply r.castSucc y).mul (hasFDerivAt_apply r.castSucc y)).congr_fderiv ?_
      ext w
      simp only [_root_.sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [spaceOf]; ring
    have ht : HasFDerivAt (fun z : Fin (n + 1) → ℝ ↦ timeOf z)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)) y :=
      hasFDerivAt_apply (Fin.last n) y
    have hf := ht.mul ((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) y).sub hsq)
    refine hf.congr_fderiv ?_
    ext w
    simp only [add_apply, sub_apply, smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
      zero_apply, smul_eq_mul]
    change timeOf y * (0 - ∑ r : Fin n, 2 * spaceOf y r * w r.castSucc) +
        (R ^ 2 - euclSq (spaceOf y)) * w (Fin.last n) = dotProduct (mkXT (g y) (v y)) w
    unfold dotProduct; rw [Fin.sum_univ_castSucc]
    simp only [mkXT, Fin.snoc_castSucc, Fin.snoc_last, g, v, Pi.smul_apply, smul_eq_mul,
      zero_sub, mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  have hg_fd : ∀ y : Fin (n + 1) → ℝ,
      HasFDerivAt g (Matrix.toLin' (Matrix.of fun r j ↦
        Fin.lastCases (q y r) (fun k ↦ H y r k) j)).toContinuousLinearMap y := fun y ↦ by
    let M_g : Matrix (Fin n) (Fin (n + 1)) ℝ :=
      Matrix.of fun r j ↦ Fin.lastCases (q y r) (fun k ↦ H y r k) j
    have hpi : ∀ r : Fin n, HasFDerivAt (fun z : Fin (n + 1) → ℝ ↦ g z r)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).comp
          (Matrix.toLin' M_g).toContinuousLinearMap) y := fun r ↦ by
      have hf : HasFDerivAt (fun z : Fin (n + 1) → ℝ ↦ (-2 * z (Fin.last n)) * z r.castSucc)
          (((-2 * timeOf y) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc) +
            (spaceOf y r • ((-2 : ℝ) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)))) y :=
        (((hasFDerivAt_apply (Fin.last n) y).const_mul (-2)).mul
          (hasFDerivAt_apply r.castSucc y)).congr_fderiv (by
          ext w; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          dsimp [timeOf, spaceOf])
      refine hf.congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      change (-2 * timeOf y) * w r.castSucc + spaceOf y r * (-2 * w (Fin.last n)) =
        ∑ j : Fin (n + 1), Fin.lastCases (q y r) (fun k ↦ H y r k) j * w j
      rw [Fin.sum_univ_castSucc]
      simp [q, H, Matrix.one_apply, Finset.sum_ite_eq]; ring
    exact (hasFDerivAt_pi.mpr hpi).congr_fderiv (by ext w r; rfl)
  have hfr_zero : ∀ x ∈ frontier Ω, R ^ 2 - euclSq x = 0 := fun x hx ↦ by
    have heq : euclNorm x = R := le_antisymm (hcl_sub hx.1) (by
      by_contra hlt; push Not at hlt
      exact hx.2 (by rw [hΩ_open.interior_eq]; simpa [Ω, euclBall] using hlt))
    rw [← euclNorm_sq, heq, sub_self]
  constructor
  · have hwm := parabolic_abp_weak_max hn hΩ_open hK hT (by positivity : 0 < 2 * R) hdiam
      (u := fun y ↦ -u y) (g := fun y ↦ -g y) (H := fun y ↦ -H y) (A := fun _ ↦ 1)
      (q := fun y ↦ -q y) (v := fun y ↦ -v y) (s := 0)
      hu_cont.neg.continuousOn hg_cont.neg.continuousOn
      (fun y _ _ ↦ (hu_fd y).neg.congr_fderiv (by
        ext w; change -dotProduct (mkXT (g y) (v y)) w = dotProduct (mkXT (-g y) (-v y)) w
        unfold dotProduct; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp [mkXT]; ring))
      (fun _ _ _ ↦ (Matrix.isSymm_one.smul _).neg)
      (fun y _ _ ↦ (hg_fd y).neg.congr_fderiv (by
        ext w r; change -(∑ j : Fin (n + 1), Fin.lastCases (q y r) (fun k ↦ H y r k) j * w j) =
          ∑ j : Fin (n + 1), Fin.lastCases (-q y r) (fun k ↦ -H y r k) j * w j
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j))
      (fun _ _ _ ↦ hI_pd)
      (fun y hx ht ↦ by
        have hsq : euclSq (spaceOf y) ≤ R ^ 2 := by
          rw [← euclNorm_sq]
          nlinarith [show euclNorm (spaceOf y) < R by simpa [Ω, euclBall] using hx,
            euclNorm_nonneg (spaceOf y)]
        have htr : Matrix.trace ((1 : Matrix (Fin n) (Fin n) ℝ) * (-H y)) =
            2 * (n : ℝ) * timeOf y := by
          simp [H, Matrix.trace_one]; ring
        dsimp [v]; rw [htr]; nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
      (fun x _ ↦ by simp [u])
      (fun x hx t _ ↦ by simp [u, hfr_zero x hx])
    intro x hx t ht
    simpa [u] using hwm x hx t ht
  · intro t ht
    have hf_fin : (∫⁻ y in parabolicContactSet Ω T u ∩ { y | 0 < u y },
        ENNReal.ofReal (max (f y) 0 ^ (n + 1) / (1 : Matrix (Fin n) (Fin n) ℝ).det)) ≠ ⊤ := by
      set B := R ^ 2 + 2 * (n : ℝ) * T
      have hB_nn : 0 ≤ B := by positivity
      have hQ_sub : parabolicContactSet Ω T u ∩ { y | 0 < u y } ⊆
          (fun p : (Fin n → ℝ) × ℝ ↦ mkXT p.1 p.2) '' (closure Ω ×ˢ Icc 0 T) := fun y hy ↦
        ⟨(spaceOf y, timeOf y), ⟨subset_closure hy.1.1, hy.1.2.1.1.le, hy.1.2.1.2.le⟩,
          mkXT_spaceOf_timeOf y⟩
      have hK_cyl : IsCompact ((fun p : (Fin n → ℝ) × ℝ ↦ mkXT p.1 p.2) ''
          (closure Ω ×ˢ Icc 0 T)) :=
        (hK.prod isCompact_Icc).image continuous_mkXT
      have hle_pt : ∀ y ∈ parabolicContactSet Ω T u ∩ { y | 0 < u y },
          ENNReal.ofReal (max (f y) 0 ^ (n + 1) / (1 : Matrix (Fin n) (Fin n) ℝ).det) ≤
            ENNReal.ofReal (B ^ (n + 1)) := fun y hy ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Matrix.det_one, div_one]
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (by dsimp [f]; nlinarith [euclSq_nonneg (spaceOf y), hy.1.2.1.2,
            Nat.cast_nonneg (α := ℝ) n]) hB_nn) (n + 1)
      have hΓ_meas : MeasurableSet (parabolicContactSet Ω T u ∩ { y | 0 < u y }) := by
        have h1 := measurableSet_parabolicContactSet (T := T) hΩ_open hu_cont.continuousOn
          hg_cont.continuousOn (fun y _ _ ↦ by
            have hsq : HasFDerivAt (fun x : Fin n → ℝ ↦ euclSq x)
                (∑ r : Fin n, (2 * spaceOf y r) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r) (spaceOf y) := by
              change HasFDerivAt (fun x ↦ ∑ r : Fin n, x r * x r) _ (spaceOf y)
              refine (HasFDerivAt.fun_sum fun r _ ↦
                (hasFDerivAt_apply r (spaceOf y)).mul
                  (hasFDerivAt_apply r (spaceOf y))).congr_fderiv ?_
              ext w
              simp only [_root_.sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
                smul_eq_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            have heq_u : (fun x : Fin n → ℝ ↦ u (mkXT x (timeOf y))) =
                fun x ↦ timeOf y * (R ^ 2 - euclSq x) :=
              funext fun x ↦ by simp [u]
            rw [heq_u]
            refine (((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) (spaceOf y)).sub hsq).const_mul
              (timeOf y)).congr_fderiv ?_
            ext w
            simp only [zero_sub, smul_apply, neg_apply, _root_.sum_apply,
              ContinuousLinearMap.proj_apply, smul_eq_mul, mul_neg]
            change -(timeOf y * ∑ r : Fin n, 2 * spaceOf y r * w r) = dotProduct (g y) w
            simp only [dotProduct, g, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        exact h1.inter (isOpen_Ioi.preimage hu_cont).measurableSet
      refine (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := B ^ (n + 1)))
        (hK_cyl.measure_lt_top (μ := volume)))).ne
      calc ∫⁻ y in parabolicContactSet Ω T u ∩ { y | 0 < u y },
              ENNReal.ofReal (max (f y) 0 ^ (n + 1) / (1 : Matrix (Fin n) (Fin n) ℝ).det)
          ≤ ∫⁻ _ in parabolicContactSet Ω T u ∩ { y | 0 < u y },
              ENNReal.ofReal (B ^ (n + 1)) := setLIntegral_mono' hΓ_meas hle_pt
        _ = ENNReal.ofReal (B ^ (n + 1)) * volume (parabolicContactSet Ω T u ∩ { y | 0 < u y }) :=
            MeasureTheory.setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (B ^ (n + 1)) *
              volume ((fun p : (Fin n → ℝ) × ℝ ↦ mkXT p.1 p.2) '' (closure Ω ×ˢ Icc 0 T)) :=
            mul_le_mul_right (measure_mono hQ_sub) _
    have h := parabolic_abp_maximum_principle hn hΩ_open hK (by positivity : 0 < 2 * R) hdiam
      (u := u) (g := g) (H := H) (A := fun _ ↦ 1) (q := q) (v := v) (f := f)
      (s := 0) (y₀ := mkXT 0 t)
      hu_cont.continuousOn hg_cont.continuousOn
      (fun y _ _ ↦ hu_fd y)
      (fun _ _ _ ↦ Matrix.isSymm_one.smul _)
      (fun y _ _ ↦ hg_fd y)
      (fun _ _ _ ↦ hI_pd)
      (fun y _ _ ↦ by
        have htr : Matrix.trace ((1 : Matrix (Fin n) (Fin n) ℝ) * H y) =
            -2 * (n : ℝ) * timeOf y := by
          simp [H, Matrix.trace_one]; ring
        dsimp [v, f]; rw [htr]; linarith)
      (fun x _ ↦ by simp [u])
      (fun x hx t' _ ↦ by simp [u, hfr_zero x hx])
      (by simpa [Ω] using mem_euclBall_self hR) (by simpa using ht) hf_fin
    simpa only [zero_add] using h
