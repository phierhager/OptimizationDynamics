/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Regression tests for Faedo–Galerkin & Lions–Magenes Parabolic Evolution

Verifies:
1. **Non-autonomous, non-symmetric `2 × 2` parabolic system** on `ℝ²` with
   `A(t) = [[2 + sin t, 1], [-1, 2 + cos t]]`: existence, backward adjoint existence,
   and `dualEmbed_denseRange`.
2. **Infinite-dimensional unbounded non-autonomous parabolic PDE on `ℓ²(ℕ; ℝ)`**:
   strict Gelfand triple `H¹_seq ⊊ ℓ² ⊊ (H¹_seq)*` (witnessed by `x_n = (n + 1)⁻¹ ∈ ℓ² \ H¹_seq`),
   with non-autonomous coercive form `a(t; u, v) = (2 + sin t) ⟪u, v⟫_V`.
3. **Sharpness counterexample (backward heat equation blow-up)**: dropping Gårding coercivity
   allows `u_n(t) = e^{(n + 1)² t} e_n` solving `u_n' - (n + 1)² u_n = 0` with `‖u_n(0)‖ = 1`
   and `‖u_n(T)‖ = e^{(n + 1)² T} → +∞` for every `T > 0`.
-/

open Metric Set Filter Topology MeasureTheory Module
open scoped BigOperators ENNReal InnerProductSpace
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution

section NonSym2x2

/-- Identity Gelfand triple on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def tripleR2 :
    EvolutionTriple (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  ι := ContinuousLinearMap.id ℝ _
  ι_injective := Function.injective_id
  ι_dense := denseRange_id

/-- Coordinate projections on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0

/-- Second coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

/-- Non-autonomous, non-symmetric bilinear form `a(t; u, v)` for
`A(t) = [[2 + sin t, 1], [-1, 2 + cos t]]`. -/
noncomputable def formA (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (2 + Real.sin t) • proj0.smulRight proj0 +
    proj1.smulRight proj0 -
    proj0.smulRight proj1 +
    (2 + Real.cos t) • proj1.smulRight proj1

lemma formA_apply (t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    formA t u v =
      (2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0 -
        u.ofLp 0 * v.ofLp 1 + (2 + Real.cos t) * u.ofLp 1 * v.ofLp 1 := by
  simp only [formA, proj0, proj1, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  change (2 + Real.sin t) * (u.ofLp 0 * v.ofLp 0) + u.ofLp 1 * v.ofLp 0 -
      u.ofLp 0 * v.ofLp 1 + (2 + Real.cos t) * (u.ofLp 1 * v.ofLp 1) = _
  ring

lemma formA_coercive (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖v‖ ^ 2 ≤ formA t v v + 0 * ‖tripleR2.ι v‖ ^ 2 := by
  have hv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  rw [formA_apply, hv]
  nlinarith [Real.neg_one_le_sin t, Real.neg_one_le_cos t,
    sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]

lemma formA_bound (t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    |formA t u v| ≤ 4 * ‖u‖ * ‖v‖ := by
  have hu : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hsin : |2 + Real.sin t| ≤ 3 :=
    (abs_add_le _ _).trans (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.abs_sin_le_one t])
  have hcos : |2 + Real.cos t| ≤ 3 :=
    (abs_add_le _ _).trans (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.abs_cos_le_one t])
  rw [formA_apply]
  have htri : |(2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0 -
      u.ofLp 0 * v.ofLp 1 + (2 + Real.cos t) * u.ofLp 1 * v.ofLp 1| ≤
      3 * (|u.ofLp 0| * |v.ofLp 0| + |u.ofLp 1| * |v.ofLp 1|) +
        (|u.ofLp 1| * |v.ofLp 0| + |u.ofLp 0| * |v.ofLp 1|) := by
    have h1 := abs_add_le
      ((2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0 - u.ofLp 0 * v.ofLp 1)
      ((2 + Real.cos t) * u.ofLp 1 * v.ofLp 1)
    have h2 := abs_sub
      ((2 + Real.sin t) * u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 0) (u.ofLp 0 * v.ofLp 1)
    have h3 := abs_add_le ((2 + Real.sin t) * u.ofLp 0 * v.ofLp 0) (u.ofLp 1 * v.ofLp 0)
    simp only [abs_mul] at h1 h2 h3
    have a1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsin (abs_nonneg (u.ofLp 0))) (abs_nonneg (v.ofLp 0))
    have a2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcos (abs_nonneg (u.ofLp 1))) (abs_nonneg (v.ofLp 1))
    linarith
  have hcs1 : |u.ofLp 0| * |v.ofLp 0| + |u.ofLp 1| * |v.ofLp 1| ≤ ‖u‖ * ‖v‖ :=
    le_of_sq_le_sq (by
      rw [mul_pow, hu, hv]
      nlinarith [sq_abs (u.ofLp 0), sq_abs (u.ofLp 1), sq_abs (v.ofLp 0), sq_abs (v.ofLp 1),
        sq_nonneg (|u.ofLp 0| * |v.ofLp 1| - |u.ofLp 1| * |v.ofLp 0|)]) (by positivity)
  have hcs2 : |u.ofLp 1| * |v.ofLp 0| + |u.ofLp 0| * |v.ofLp 1| ≤ ‖u‖ * ‖v‖ :=
    le_of_sq_le_sq (by
      rw [mul_pow, hu, hv]
      nlinarith [sq_abs (u.ofLp 0), sq_abs (u.ofLp 1), sq_abs (v.ofLp 0), sq_abs (v.ofLp 1),
        sq_nonneg (|u.ofLp 1| * |v.ofLp 1| - |u.ofLp 0| * |v.ofLp 0|)]) (by positivity)
  linarith

lemma formA_continuous : Continuous formA :=
  ((((continuous_const.add Real.continuous_sin).smul continuous_const).add
    continuous_const).sub continuous_const).add
    ((continuous_const.add Real.continuous_cos).smul continuous_const)

/-- Verifies existence, energy estimate, backward adjoint existence, and `dualEmbed_denseRange`
on the non-autonomous non-symmetric `2 × 2` system `A(t) = [[2 + sin t, 1], [-1, 2 + cos t]]`. -/
theorem nonSym2x2_faedo_galerkin_and_adjoint (T : ℝ) (hT : 0 ≤ T)
    (u₀ ψ_T : EuclideanSpace ℝ (Fin 2))
    (f q : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    DenseRange tripleR2.dualEmbed ∧
      (∃ u : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Icc (0 : ℝ) T)),
        IsWeakParabolicSol tripleR2 formA u₀ f u ∧
        ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) ∧
      (∃ ψ : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Icc (0 : ℝ) T)),
        ∀ (v : EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ),
          ContinuousOn φ (Icc 0 T) →
          (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
          ContinuousOn (deriv φ) (Icc 0 T) →
          φ 0 = 0 →
          (∫ s in (0 : ℝ)..T, ⟪ψ s, v⟫_ℝ * deriv φ s) +
            (∫ s in (0 : ℝ)..T, formA s v (ψ s) * φ s) =
            φ T * ⟪ψ_T, v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s) := by
  have hex := faedo_galerkin_exists tripleR2 hT zero_lt_one (by norm_num) formA
    formA_continuous.aestronglyMeasurable (fun s _ u v ↦ formA_bound s u v)
    (fun s _ v ↦ formA_coercive s v) u₀ f
  have hadj := faedo_galerkin_adjoint_exists tripleR2 hT zero_lt_one (by norm_num) formA
    formA_continuous.aestronglyMeasurable (fun s _ u v ↦ formA_bound s u v)
    (fun s _ v ↦ formA_coercive s v) ψ_T q
  exact ⟨dualEmbed_denseRange tripleR2, by simpa using hex, hadj⟩

end NonSym2x2

section InfiniteDimTriple

/-- Ambient Hilbert space `H := ℓ²(ℕ; ℝ)`. -/
abbrev Ell2R : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Weighted sequence space `V := {x : ℓ² | (n + 1) x_n ∈ ℓ²}` modeling `H¹₀` (with norm
`‖x‖_V² = ∑ (n + 1)² x_n²`). -/
abbrev H1Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- `ℓ²(ℕ; ℝ)` is separable (countable rational-coordinate finitely supported sequences). -/
lemma separableSpace_ell2R : TopologicalSpace.SeparableSpace Ell2R := by
  let S : Set Ell2R :=
    ⋃ N : ℕ, (fun f : Fin N → ℚ ↦
      (∑ j : Fin N, (f j : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2R)) '' univ
  have hcount : S.Countable := Set.countable_iUnion fun N ↦ (Set.to_countable _).image _
  have hdense : Dense S := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro y
    rw [Metric.mem_closure_iff]; intro ε hε
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsum : Summable (fun n : ℕ ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
      simpa [h2eq] using (memℓp_gen_iff h2).mp y.2
    have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
      have heq : ∀ N : ℕ, ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ) =
          (∑' n : ℕ, ‖y.1 n‖ ^ (2 : ℝ)) - ∑ i ∈ Finset.range N, ‖y.1 i‖ ^ (2 : ℝ) := fun N ↦ by
        linarith [hsum.sum_add_tsum_nat_add N]
      simp_rw [heq]
      have h := (tendsto_const_nhds (x := ∑' n : ℕ, ‖y.1 n‖ ^ (2 : ℝ))).sub
        hsum.hasSum.tendsto_sum_nat
      simpa [hsum.hasSum.tsum_eq] using h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail ((ε / 2) ^ 2) (by positivity)
    have hN' : ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ) < (ε / 2) ^ 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at this
      exact this
    have hq_ex : ∀ j : Fin N, ∃ q : ℚ, |y.1 j.1 - q| < ε / (2 * (Real.sqrt N + 1)) := fun j ↦ by
      have hpos : 0 < ε / (2 * (Real.sqrt N + 1)) := by positivity
      obtain ⟨q, hq⟩ := exists_rat_near (y.1 j.1) hpos
      exact ⟨q, by simpa [abs_sub_comm] using hq⟩
    choose q hq using hq_ex
    let z : Ell2R := ∑ j : Fin N, (q j : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ)
    refine ⟨z, Set.mem_iUnion.mpr ⟨N, ⟨q, trivial, rfl⟩⟩, ?_⟩
    have hz_app : ∀ n : ℕ, z.1 n = if h : n < N then (q ⟨n, h⟩ : ℝ) else 0 := fun n ↦ by
      have hval : z.1 n = ∑ j : Fin N, (q j : ℝ) *
          (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2R).1 n := by
        change (∑ j : Fin N,
          (q j : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2R).1 n = _
        have : ∀ s : Finset (Fin N), (∑ j ∈ s, (q j : ℝ) •
            (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2R)).1 n =
            ∑ j ∈ s, (q j : ℝ) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) : Ell2R).1 n := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
        exact this Finset.univ
      rw [hval]
      by_cases hn : n < N
      · rw [dite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
        · simp [lp.single_apply]
        · intro j _ hj
          have hne : j.1 ≠ n := fun he ↦ hj (Fin.ext he)
          simp [lp.single_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hn]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hne : j.1 ≠ n := fun he ↦ hn (he ▸ j.2)
          simp [lp.single_apply, hne]
    rw [dist_eq_norm]
    have hsq : ‖y - z‖ ^ (2 : ℝ) =
        (∑ i ∈ Finset.range N, ‖(y - z).1 i‖ ^ (2 : ℝ)) +
          ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ) := by
      rw [← h2eq, lp.norm_rpow_eq_tsum h2, h2eq]
      have hsd : Summable (fun n : ℕ ↦ ‖(y - z).1 n‖ ^ (2 : ℝ)) := by
        simpa [h2eq] using (memℓp_gen_iff h2).mp (y - z).2
      rw [← hsd.sum_add_tsum_nat_add N]
      congr 1; refine tsum_congr fun n ↦ ?_
      change ‖y.1 (n + N) - z.1 (n + N)‖ ^ (2 : ℝ) = _
      rw [hz_app (n + N), dite_eq_right (by omega), sub_zero]
    have hhead : ∑ i ∈ Finset.range N, ‖(y - z).1 i‖ ^ (2 : ℝ) ≤ (ε / 2) ^ 2 := by
      calc ∑ i ∈ Finset.range N, ‖(y - z).1 i‖ ^ (2 : ℝ)
          = ∑ j : Fin N, ‖y.1 j.1 - (q j : ℝ)‖ ^ 2 := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change ‖y.1 j.1 - z.1 j.1‖ ^ (2 : ℝ) = _
              rw [hz_app j.1, dite_eq_left j.2, Real.rpow_two]
        _ ≤ ∑ _j : Fin N, (ε / (2 * (Real.sqrt N + 1))) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hq j).le 2
        _ = (N : ℝ) * (ε / (2 * (Real.sqrt N + 1))) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.sqrt N + 1) ^ 2 * (ε / (2 * (Real.sqrt N + 1))) ^ 2 :=
              mul_le_mul_of_nonneg_right (by
                have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
                nlinarith [Real.sqrt_nonneg (N : ℝ)]) (sq_nonneg _)
        _ = (ε / 2) ^ 2 := by
              have hne : Real.sqrt N + 1 ≠ 0 := by positivity
              field_simp [hne]
    have hlt : ‖y - z‖ ^ 2 < ε ^ 2 := by
      rw [← Real.rpow_two, hsq]; nlinarith [sq_pos_of_pos hε]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  exact ⟨⟨S, hcount, hdense⟩⟩

/-- Continuous dense injective embedding `ι : H1Seq →L[ℝ] Ell2R`, `(ι x)_n = x_n / (n + 1)`. -/
noncomputable def h1Embed : H1Seq →L[ℝ] Ell2R :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * x.1 n, by
          change Memℓp _ 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2)
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
            Real.mul_rpow (by positivity) (norm_nonneg _)]
          exact mul_le_of_le_one_left (by positivity)
            (Real.rpow_le_one (by positivity)
              (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num))⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change ((n : ℝ) + 1)⁻¹ * (c * x.1 n) = c * (((n : ℝ) + 1)⁻¹ * x.1 n); ring) }
    1 fun x ↦ by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      let y : Ell2R := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * x.1 n, by
        change Memℓp _ 2; rw [memℓp_gen_iff h2]
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          ((memℓp_gen_iff h2).mp x.2)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one (by positivity)
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num))⟩
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        rw [← h2eq, lp.norm_rpow_eq_tsum h2 y, lp.norm_rpow_eq_tsum h2 x, h2eq]
        refine Summable.tsum_le_tsum (fun n ↦ ?_)
          (by simpa [h2eq] using (memℓp_gen_iff h2).mp y.2)
          (by simpa [h2eq] using (memℓp_gen_iff h2).mp x.2)
        change ‖((n : ℝ) + 1)⁻¹ * x.1 n‖ ^ (2 : ℝ) ≤ ‖x.1 n‖ ^ (2 : ℝ)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one (by positivity)
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num))
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h
      norm_num at h; exact h

/-- Genuine infinite-dimensional Gelfand triple `H¹_seq ⊊ ℓ² ⊊ (H¹_seq)*`. -/
noncomputable def infDimTriple : EvolutionTriple H1Seq Ell2R where
  ι := h1Embed
  ι_injective := fun x y hxy ↦ lp.ext (funext fun n ↦ by
    have hn : ((n : ℝ) + 1)⁻¹ * x.1 n = ((n : ℝ) + 1)⁻¹ * y.1 n :=
      congrArg (fun z : Ell2R ↦ z.1 n) hxy
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hn)
  ι_dense := by
    rw [DenseRange]; intro y
    rw [Metric.mem_closure_iff]; intro ε hε
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsum : Summable (fun n : ℕ ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
      simpa [h2eq] using (memℓp_gen_iff h2).mp y.2
    have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
      have heq : ∀ N : ℕ, ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ) =
          (∑' n : ℕ, ‖y.1 n‖ ^ (2 : ℝ)) - ∑ i ∈ Finset.range N, ‖y.1 i‖ ^ (2 : ℝ) := fun N ↦ by
        linarith [hsum.sum_add_tsum_nat_add N]
      simp_rw [heq]
      have h := (tendsto_const_nhds (x := ∑' n : ℕ, ‖y.1 n‖ ^ (2 : ℝ))).sub
        hsum.hasSum.tendsto_sum_nat
      simpa [hsum.hasSum.tsum_eq] using h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε ^ 2) (by positivity)
    have hN' : ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ) < ε ^ 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at this
      exact this
    let x : H1Seq := ⟨fun n ↦ if n < N then ((n : ℝ) + 1) * y.1 n else 0, by
      change Memℓp _ 2
      rw [memℓp_gen_iff h2]
      refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
      rw [ite_eq_right (by simpa [Finset.mem_range] using hn), norm_zero,
        Real.zero_rpow h2.ne']⟩
    refine ⟨h1Embed x, ⟨x, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖y - h1Embed x‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖y.1 (n + N)‖ ^ (2 : ℝ) := by
      rw [← h2eq, lp.norm_rpow_eq_tsum h2, h2eq]
      have heq_f : ∀ n : ℕ, ‖(y - h1Embed x).1 n‖ ^ (2 : ℝ) =
          if n < N then 0 else ‖y.1 n‖ ^ (2 : ℝ) := fun n ↦ by
        change ‖y.1 n -
          ((n : ℝ) + 1)⁻¹ * (if n < N then ((n : ℝ) + 1) * y.1 n else 0)‖ ^ (2 : ℝ) = _
        by_cases hn : n < N
        · rw [ite_eq_left hn, ite_eq_left hn, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul, sub_self, norm_zero,
            Real.zero_rpow (by norm_num)]
        · rw [ite_eq_right hn, ite_eq_right hn, mul_zero, sub_zero]
      simp_rw [heq_f]
      have hsd : Summable (fun n : ℕ ↦ if n < N then (0 : ℝ) else ‖y.1 n‖ ^ (2 : ℝ)) :=
        Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> [positivity; exact le_rfl]) hsum
      rw [← hsd.sum_add_tsum_nat_add N,
        Finset.sum_eq_zero (fun n hn ↦ ite_eq_left (Finset.mem_range.mp hn)), zero_add]
      exact tsum_congr fun n ↦ ite_eq_right (by omega)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [← Real.rpow_two, hsq]; exact hN')

/-- **Strictness of the Gelfand triple**: `x_n = (n + 1)⁻¹` lies in `Ell2R` (`ℓ²`) yet is NOT
in the range of `h1Embed`. -/
theorem infDimTriple_strict : ¬ Function.Surjective infDimTriple.ι := by
  intro hsurj
  let y : Ell2R := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h2 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    exact h2.summable.congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      norm_num⟩
  obtain ⟨x, hx⟩ := hsurj y
  have h1 : ∀ n : ℕ, x.1 n = 1 := fun n ↦ by
    have hn : ((n : ℝ) + 1)⁻¹ * x.1 n = ((n : ℝ) + 1)⁻¹ := by
      simpa [infDimTriple, h1Embed, y] using congrArg (fun z : Ell2R ↦ z.1 n) hx
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact hn)
  have hsum : Summable (fun n : ℕ ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
  have htend := hsum.tendsto_atTop_zero
  simp_rw [h1, norm_one, Real.one_rpow] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Non-autonomous unbounded parabolic PDE `∂_t u + (2 + sin t) L u = f` on `infDimTriple`,
where `a(t; u, v) = (2 + sin t) ⟪u, v⟫_V`. -/
theorem infDim_parabolic_exists (T : ℝ) (hT : 0 ≤ T) (u₀ : Ell2R)
    (f : Lp H1Seq 2 (volume.restrict (Icc (0 : ℝ) T))) :
    let a : ℝ → H1Seq →L[ℝ] H1Seq →L[ℝ] ℝ :=
      fun t ↦ (2 + Real.sin t) • innerSL ℝ
    ∃ u : Lp H1Seq 2 (volume.restrict (Icc (0 : ℝ) T)),
      IsWeakParabolicSol infDimTriple a u₀ f u ∧
      ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := by
  have : TopologicalSpace.SeparableSpace H1Seq := separableSpace_ell2R
  intro a
  have hcont : Continuous a := (continuous_const.add Real.continuous_sin).smul continuous_const
  have hbd : ∀ s ∈ Icc 0 T, ∀ u v : H1Seq, |a s u v| ≤ 3 * ‖u‖ * ‖v‖ := fun s _ u v ↦ by
    change |(2 + Real.sin s) * ⟪u, v⟫_ℝ| ≤ _
    rw [abs_mul]
    have hs : |2 + Real.sin s| ≤ 3 :=
      (abs_add_le _ _).trans (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.abs_sin_le_one s])
    calc |2 + Real.sin s| * |⟪u, v⟫_ℝ|
        ≤ 3 * (‖u‖ * ‖v‖) := mul_le_mul hs (abs_real_inner_le_norm _ _) (abs_nonneg _) (by norm_num)
      _ = 3 * ‖u‖ * ‖v‖ := by ring
  have hcoerc : ∀ s ∈ Icc 0 T, ∀ v : H1Seq,
      1 * ‖v‖ ^ 2 ≤ a s v v + 0 * ‖infDimTriple.ι v‖ ^ 2 := fun s _ v ↦ by
    change 1 * ‖v‖ ^ 2 ≤ (2 + Real.sin s) * ⟪v, v⟫_ℝ + 0 * _
    rw [real_inner_self_eq_norm_sq]
    nlinarith [Real.neg_one_le_sin s, sq_nonneg ‖v‖]
  have := faedo_galerkin_exists infDimTriple hT zero_lt_one (by norm_num) a
    hcont.aestronglyMeasurable hbd hcoerc u₀ f
  simpa using this

end InfiniteDimTriple

section BackwardHeatBlowup

/-- **Sharpness Counterexample (Backward Heat Equation Blow-up)**:
for the unbounded negative operator `L e_n = -(n + 1)² e_n` (violating Gårding coercivity),
the exact mode solutions `u_n(t) = e^{(n + 1)² t} e_n` satisfy `u_n'(t) = (n + 1)² u_n(t)`,
`‖u_n(0)‖ = 1`, yet `‖u_n(T)‖ → +∞` as `n → ∞` for every `T > 0`. -/
theorem backward_heat_blowup {T : ℝ} (hT : 0 < T) :
    let u : ℕ → ℝ → Ell2R := fun n t ↦ Real.exp (((n : ℝ) + 1) ^ 2 * t) • lp.single 2 n (1 : ℝ)
    (∀ n : ℕ, ∀ t : ℝ, HasDerivAt (u n) (((n : ℝ) + 1) ^ 2 • u n t) t) ∧
      (∀ n : ℕ, ‖u n 0‖ = 1) ∧
      Tendsto (fun n : ℕ ↦ ‖u n T‖) atTop atTop := by
  intro u
  have he_norm : ∀ n : ℕ, ‖(lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) : Ell2R)‖ = 1 := fun n ↦ by
    have hsq : ‖(lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) : Ell2R)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_eq_single n]
      · simp [lp.single_apply]
      · intro m hm; simp [lp.single_apply, hm]
    nlinarith [norm_nonneg (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) : Ell2R)]
  refine ⟨fun n t ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (((n : ℝ) + 1) ^ 2 * s))
        (((n : ℝ) + 1) ^ 2 * Real.exp (((n : ℝ) + 1) ^ 2 * t)) t :=
      ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id' t).const_mul _)).congr_deriv (by ring)
    exact (hd.smul_const (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))).congr_deriv
      (by dsimp [u]; rw [smul_smul])
  · simp [u, mul_zero, Real.exp_zero, one_smul, he_norm n]
  · have hval : ∀ n : ℕ, ‖u n T‖ = Real.exp (((n : ℝ) + 1) ^ 2 * T) := fun n ↦ by
      simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), he_norm n]
    simp_rw [hval]
    refine Real.tendsto_exp_atTop.comp ?_
    refine Tendsto.atTop_mul_const hT ?_
    have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn

end BackwardHeatBlowup
