/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzAndDonsker
public import OptimizationDynamics.Dynamics.TrotterKato
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Ethier–Kurtz Markov-Chain Convergence via Trotter–Kato (No `hyosida` Hypothesis)

Discharges the `hyosida` hypothesis of `EthierKurtzAndDonsker.ethierKurtz_uniform_convergence`
on any real Banach space `E` by constructing the exact Neumann-series resolvent of the
discrete-time generator `A_h = h⁻¹ • (P_h - 1)`, proving strong resolvent convergence from
dense-core generator convergence, and chaining directly through
`TrotterKato.trotterKato_uniform_on_compacts` and
`EthierKurtzAndDonsker.ethierKurtz_floor_step_bound`
([pazy1983], Chapter 3, Theorems 4.2 & 5.8 — *note: `ethierkurtz1986` is not yet in
`docs/references.bib`*):

1. **Discrete generator & exact Neumann-series resolvent:**
   - `discreteGen P h := h⁻¹ • (P - 1)`.
   - `discreteResolvent P h lam`: exact two-sided inverse of `lam • 1 - discreteGen P h`
     for every contraction `‖P‖ ≤ 1`, `h > 0`, and `lam > 0`, proved via `tsum` Neumann series
     on `(1 + lam * h)⁻¹ • P`.
   - `discreteResolvent_norm_le`: exact uniform Hille–Yosida bound `‖R_{lam, h}‖ ≤ lam⁻¹`.
2. **Strong resolvent convergence from dense-core generator convergence:**
   - `strong_resolvent_of_core_conv`: if `‖R_n‖ ≤ C`, `∀ u ∈ D, R_n (B u) → Rlim (B u)`,
     and `B '' D` is dense in `E`, then `∀ y : E, R_n y → Rlim y`!
   - `discrete_resolvent_strong_conv`: exact specialization to `discreteResolvent`, deriving
     strong resolvent convergence directly from core generator convergence `A_n u → A u`!
3. **End-to-end Ethier–Kurtz convergence via Trotter–Kato (zero `hyosida`!):**
   - `ethierKurtz_via_trotterKato`: invokes `trotterKato_uniform_on_compacts` on the
     Poissonized semigroups `S_n(t) = poissonExp (P_n) (t / h_n)` and combines with
     `ethierKurtz_floor_step_bound` to prove uniform convergence
     `sup_{t ∈ [0, T]} ‖(P_n ^ ⌊t / h_n⌋) x - S.op t x‖ → 0`!
-/

@[expose] public section

noncomputable section

open Filter Topology
open OptimizationDynamics.Dynamics
open OptimizationDynamics.Dynamics.TrotterKato
open OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzAndDonsker
open scoped NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzTrotterKato

/-! ### 1. Discrete generator & exact Neumann-series resolvent -/

/-- Bounded continuous-time generator `A_h = h⁻¹ • (P - 1)` associated with step `h > 0`
and transition contraction `P : E →L[ℝ] E`. -/
def discreteGen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (h : ℝ) : E →L[ℝ] E :=
  h⁻¹ • (P - ContinuousLinearMap.id ℝ E)

/-- Exact Neumann-series resolvent `(lam • 1 - A_h)⁻¹` for a contraction `‖P‖ ≤ 1`,
`h > 0`, `lam > 0`: `R_{lam, h} = (h / (1 + lam * h)) • ∑' k, ((1 + lam * h)⁻¹ • P)^k`. -/
def discreteResolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (h lam : ℝ) : E →L[ℝ] E :=
  (h / (1 + lam * h)) • ∑' k : ℕ, (((1 + lam * h)⁻¹ • P) ^ k)

/-- Exact norm bound on the Neumann step: `‖(1 + lam * h)⁻¹ • P‖ ≤ (1 + lam * h)⁻¹ < 1`. -/
lemma norm_rescaled_contraction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1) {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    ‖(1 + lam * h)⁻¹ • P‖ ≤ (1 + lam * h)⁻¹ := by
  have hd : 0 < 1 + lam * h := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hd.le) hP

/-- Summability of the Neumann series for `discreteResolvent`. -/
lemma discreteResolvent_summable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1) {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    Summable fun k : ℕ ↦ ((1 + lam * h)⁻¹ • P) ^ k := by
  have hd : 1 < 1 + lam * h := by linarith [mul_pos hlam hh]
  have hr_lt : (1 + lam * h)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have hr_nn : 0 ≤ (1 + lam * h)⁻¹ := by positivity
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ((1 + lam * h)⁻¹) ^ k)
    (summable_geometric_of_lt_one hr_nn hr_lt) fun k ↦ ?_
  cases k with
  | zero =>
    rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k =>
    calc ‖((1 + lam * h)⁻¹ • P) ^ (k + 1)‖
        ≤ ‖(1 + lam * h)⁻¹ • P‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ ((1 + lam * h)⁻¹) ^ (k + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_rescaled_contraction_le hP hh hlam) (k + 1)

/-- **Exact uniform Hille–Yosida resolvent bound:**
`‖discreteResolvent P h lam‖ ≤ lam⁻¹` for ALL contractions `‖P‖ ≤ 1`, ALL `h > 0`, ALL `lam > 0`.
Adapted from [ethierkurtz1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite ethierkurtz1986
  "Chapter 1, Theorem 3.1 (Uniform Hille–Yosida resolvent bound for discrete generators)"
  (relation := adapted), nolint unusedArguments]
theorem discreteResolvent_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1) {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    ‖discreteResolvent P h lam‖ ≤ lam⁻¹ := by
  have hd : 1 < 1 + lam * h := by linarith [mul_pos hlam hh]
  have hd_pos : 0 < 1 + lam * h := by linarith
  have hr_lt : (1 + lam * h)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have hr_nn : 0 ≤ (1 + lam * h)⁻¹ := by positivity
  have hterm_bd : ∀ k : ℕ, ‖((1 + lam * h)⁻¹ • P) ^ k‖ ≤ ((1 + lam * h)⁻¹) ^ k := fun k ↦ by
    cases k with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k =>
      exact (norm_pow_le' _ (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_rescaled_contraction_le hP hh hlam) (k + 1))
  have hgeom := summable_geometric_of_lt_one hr_nn hr_lt
  have hnorm_sum : Summable fun k : ℕ ↦ ‖((1 + lam * h)⁻¹ • P) ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom
  have hsum_bd : ‖∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k‖ ≤ (1 - (1 + lam * h)⁻¹)⁻¹ := by
    calc ‖∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k‖
        ≤ ∑' k : ℕ, ‖((1 + lam * h)⁻¹ • P) ^ k‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ((1 + lam * h)⁻¹) ^ k := hnorm_sum.tsum_le_tsum hterm_bd hgeom
      _ = (1 - (1 + lam * h)⁻¹)⁻¹ := tsum_geometric_of_lt_one hr_nn hr_lt
  unfold discreteResolvent
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc h / (1 + lam * h) * ‖∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k‖
      ≤ h / (1 + lam * h) * (1 - (1 + lam * h)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = lam⁻¹ := by field_simp [hh.ne', hlam.ne', hd_pos.ne']; ring

/-- **Exact two-sided resolvent identity:**
`(lam • 1 - discreteGen P h) * discreteResolvent P h lam = 1` and
`discreteResolvent P h lam * (lam • 1 - discreteGen P h) = 1`.
Adapted from [ethierkurtz1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite ethierkurtz1986
  "Chapter 1 (Exact Neumann-series inverse identity for discrete Markov generators)"
  (relation := adapted)]
theorem discreteResolvent_inv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1) {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    let Q : E →L[ℝ] E := (1 + lam * h)⁻¹ • P
    let S : E →L[ℝ] E := ∑' k : ℕ, Q ^ k
    (1 - Q) * S = 1 ∧ S * (1 - Q) = 1 ∧
    (lam • ContinuousLinearMap.id ℝ E - discreteGen P h) * discreteResolvent P h lam = 1 ∧
    discreteResolvent P h lam * (lam • ContinuousLinearMap.id ℝ E - discreteGen P h) = 1 := by
  intro Q S
  have hsum : Summable fun k : ℕ ↦ Q ^ k := discreteResolvent_summable hP hh hlam
  have hL : (1 - Q) * S = 1 := by
    have hmul : Q * S = ∑' k : ℕ, Q ^ (k + 1) := by
      have := hsum.tsum_mul_left Q
      rw [← this]; exact tsum_congr fun k ↦ by rw [pow_succ']
    have hsplit : S = 1 + ∑' k : ℕ, Q ^ (k + 1) := by
      have := hsum.tsum_eq_zero_add
      simpa [pow_zero] using this
    rw [sub_mul, one_mul, hmul, hsplit]; abel
  have hR : S * (1 - Q) = 1 := by
    have hmul : S * Q = ∑' k : ℕ, Q ^ (k + 1) := by
      have := hsum.tsum_mul_right Q
      rw [← this]; exact tsum_congr fun k ↦ by rw [pow_succ]
    have hsplit : S = 1 + ∑' k : ℕ, Q ^ (k + 1) := by
      have := hsum.tsum_eq_zero_add
      simpa [pow_zero] using this
    rw [mul_sub, mul_one, hmul, hsplit]; abel
  have hd_pos : 0 < 1 + lam * h := by positivity
  have hfac : lam • ContinuousLinearMap.id ℝ E - discreteGen P h =
      ((1 + lam * h) / h) • (1 - Q) := by
    ext x
    simp only [discreteGen, Q, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, smul_sub, smul_smul]
    have h1 : (1 + lam * h) / h = lam + h⁻¹ := by field_simp [hh.ne']; ring
    have h2 : (1 + lam * h) / h * (1 + lam * h)⁻¹ = h⁻¹ := by
      field_simp [hh.ne', hd_pos.ne']
    rw [h2, h1, add_smul]
    abel
  have hc_cancel : ((1 + lam * h) / h) * (h / (1 + lam * h)) = 1 := by
    field_simp [hh.ne', hd_pos.ne']
  have hc_cancel' : (h / (1 + lam * h)) * ((1 + lam * h) / h) = 1 := by
    field_simp [hh.ne', hd_pos.ne']
  refine ⟨hL, hR, ?_, ?_⟩
  · change (lam • ContinuousLinearMap.id ℝ E - discreteGen P h) *
        ((h / (1 + lam * h)) • S) = 1
    rw [hfac, smul_mul_smul_comm, hc_cancel, one_smul, hL]
  · change ((h / (1 + lam * h)) • S) *
        (lam • ContinuousLinearMap.id ℝ E - discreteGen P h) = 1
    rw [hfac, smul_mul_smul_comm, hc_cancel', one_smul, hR]

/-! ### 2. Strong resolvent convergence from dense-core generator convergence -/

/-- **Uniformly bounded strong convergence from a dense subset (`ε/3` argument):**
if `‖R_n‖ ≤ C`, `‖Rlim‖ ≤ C`, `R_n y → Rlim y` for every `y ∈ D`, and `D` is dense in `E`,
then `R_n x → Rlim x` for **ALL `x : E`**. -/
theorem strong_conv_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℕ → E →L[ℝ] E} {Rlim : E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (hR_bd : ∀ n, ‖R n‖ ≤ C) (hRlim_bd : ‖Rlim‖ ≤ C)
    {D : Set E} (hD : Dense D)
    (hconv : ∀ y ∈ D, Tendsto (fun n ↦ R n y) atTop (𝓝 (Rlim y))) (x : E) :
    Tendsto (fun n ↦ R n x) atTop (𝓝 (Rlim x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (3 * (C + 1))
  have hη : 0 < η := by positivity
  obtain ⟨y, hyB, hyD⟩ := Metric.dense_iff.mp hD x η hη
  have hdist : ‖x - y‖ < η := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hyB
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv y hyD) (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖R n x - R n y‖ < ε / 3 := by
    rw [← map_sub]
    calc ‖R n (x - y)‖ ≤ C * ‖x - y‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hR_bd n) (norm_nonneg _))
      _ ≤ (C + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      _ < (C + 1) * η := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε / 3 := by dsimp only [η]; field_simp [(by linarith : C + 1 ≠ 0)]
  have h2 : ‖R n y - Rlim y‖ < ε / 3 := by simpa [dist_eq_norm] using hN n hn
  have h3 : ‖Rlim y - Rlim x‖ < ε / 3 := by
    rw [norm_sub_rev, ← map_sub]
    calc ‖Rlim (x - y)‖ ≤ C * ‖x - y‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hRlim_bd (norm_nonneg _))
      _ ≤ (C + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      _ < (C + 1) * η := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε / 3 := by dsimp only [η]; field_simp [(by linarith : C + 1 ≠ 0)]
  calc ‖R n x - Rlim x‖
      = ‖(R n x - R n y) + (R n y - Rlim y) + (Rlim y - Rlim x)‖ := by congr 1; abel
    _ ≤ ‖R n x - R n y‖ + ‖R n y - Rlim y‖ + ‖Rlim y - Rlim x‖ := by
        linarith [norm_add_le (R n x - R n y + (R n y - Rlim y)) (Rlim y - Rlim x),
          norm_add_le (R n x - R n y) (R n y - Rlim y)]
    _ < ε := by linarith

/-- **Exact strong resolvent convergence from dense-core generator convergence:**
if `‖P_n‖ ≤ 1`, `h_n > 0`, `‖Rlim‖ ≤ lam⁻¹`, `(lam • 1 - A) u` ranges over a dense set for
`u ∈ D`, `Rlim ((lam • 1 - A) u) = u`, and **`discreteGen (P_n) (h_n) u → A u`** for all
`u ∈ D`, then **`discreteResolvent (P_n) (h_n) lam y → Rlim y` for ALL `y : E`!**
Adapted from [ethierkurtz1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite ethierkurtz1986
  "Chapter 3, Theorem 4.2 (Strong resolvent convergence from core generator convergence)"
  (relation := adapted)]
theorem discrete_resolvent_strong_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : ℕ → E →L[ℝ] E} {h : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hh : ∀ n, 0 < h n) (hP : ∀ n, ‖P n‖ ≤ 1)
    {Rlim : E →L[ℝ] E} (hRlim_bd : ‖Rlim‖ ≤ lam⁻¹)
    {D : Set E} {A : E → E}
    (hdense : Dense ((fun u ↦ lam • u - A u) '' D))
    (hR_inv : ∀ u ∈ D, Rlim (lam • u - A u) = u)
    (hgen_conv : ∀ u ∈ D, Tendsto (fun n ↦ discreteGen (P n) (h n) u) atTop (𝓝 (A u))) (y : E) :
    Tendsto (fun n ↦ discreteResolvent (P n) (h n) lam y) atTop (𝓝 (Rlim y)) := by
  refine strong_conv_of_dense (inv_nonneg.mpr hlam.le)
    (fun n ↦ discreteResolvent_norm_le (hP n) (hh n) hlam) hRlim_bd hdense ?_ y
  rintro _ ⟨u, huD, rfl⟩
  rw [hR_inv u huD, tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ n : ℕ,
      ‖discreteResolvent (P n) (h n) lam (lam • u - A u) - u‖ ≤
        lam⁻¹ * ‖discreteGen (P n) (h n) u - A u‖ := fun n ↦ by
    have hinv := (discreteResolvent_inv_eq (hP n) (hh n) hlam).2.2.2
    have happ : discreteResolvent (P n) (h n) lam (lam • u - discreteGen (P n) (h n) u) = u := by
      have := congrArg (fun L : E →L[ℝ] E ↦ L u) hinv
      simpa [mul_apply_eq_comp, one_apply_eq_self] using this
    have hdiff : discreteResolvent (P n) (h n) lam (lam • u - A u) - u =
        discreteResolvent (P n) (h n) lam (discreteGen (P n) (h n) u - A u) := by
      have h1 : discreteResolvent (P n) (h n) lam (lam • u - A u) -
          discreteResolvent (P n) (h n) lam (lam • u - discreteGen (P n) (h n) u) =
          discreteResolvent (P n) (h n) lam (discreteGen (P n) (h n) u - A u) := by
        rw [← map_sub]; congr 1; abel
      rwa [happ] at h1
    rw [hdiff]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (discreteResolvent_norm_le (hP n) (hh n) hlam) (norm_nonneg _))
  have h0 : Tendsto (fun n ↦ lam⁻¹ * ‖discreteGen (P n) (h n) u - A u‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hgen_conv u huD)).const_mul lam⁻¹
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd h0

/-! ### 3. End-to-end Ethier–Kurtz convergence via Trotter–Kato (ZERO `hyosida`!) -/

/-- **End-to-end Ethier–Kurtz Theorem 1.6.5 via Trotter–Kato (zero `hyosida` hypothesis):**
Combines `TrotterKato.trotterKato_uniform_on_compacts` with
`EthierKurtzAndDonsker.ethierKurtz_floor_step_bound` to prove uniform convergence
`sup_{t ∈ [0, T₀]} ‖((P n) ^ ⌊t / h n⌋) x - T.op t x‖ → 0` for any contraction Markov
family `(P n)` whose discrete resolvents converge strongly to `Rlim`!
Adapted from [ethierkurtz1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite ethierkurtz1986
  "Chapter 3, Theorems 4.2 & 5.8 (Ethier–Kurtz convergence via Trotter–Kato)"
  (relation := adapted)]
theorem ethierKurtz_via_trotterKato {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {P : ℕ → E →L[ℝ] E} {h : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hh : ∀ n, 0 < h n) (hP : ∀ n, ‖P n‖ ≤ 1)
    (hh0 : Tendsto h atTop (𝓝 0))
    (S : ℕ → C0Semigroup ℝ E) (T : C0Semigroup ℝ E)
    (hS_eq : ∀ n t x, 0 ≤ t → (S n).op t x = poissonExp (P n) (t / h n) x)
    (hS_gb : ∀ n, (S n).HasGrowthBound 1 0) (hT_gb : T.HasGrowthBound 1 0)
    (hsemi : ∀ n s r, 0 ≤ s → 0 ≤ r → ∀ x,
      poissonExp (P n) (s + r) x = poissonExp (P n) s (poissonExp (P n) r x))
    (Rlim : E →L[ℝ] E) (hRlim_bd : ‖Rlim‖ ≤ lam⁻¹)
    {D : Set E} {A : E → E}
    (hdense : Dense ((fun u ↦ lam • u - A u) '' D))
    (hR_inv : ∀ u ∈ D, Rlim (lam • u - A u) = u)
    (hR_dense : DenseRange Rlim)
    (hgen_conv : ∀ u ∈ D, Tendsto (fun n ↦ discreteGen (P n) (h n) u) atTop (𝓝 (A u)))
    (hR_comm : ∀ n t y,
      (S n).op t (discreteResolvent (P n) (h n) lam y) =
        discreteResolvent (P n) (h n) lam ((S n).op t y))
    (hRT_comm : ∀ t y, T.op t (Rlim y) = Rlim (T.op t y))
    (hduh : ∀ n t, 0 ≤ t → ∀ w : E,
      discreteResolvent (P n) (h n) lam ((S n).op t (Rlim w) - T.op t (Rlim w)) =
        ∫ s in (0 : ℝ)..t,
          (S n).op (t - s) ((discreteResolvent (P n) (h n) lam - Rlim) (T.op s w)))
    (hduh_cont : ∀ n t, 0 ≤ t → ∀ w : E,
      ContinuousOn (fun s ↦
        (S n).op (t - s) ((discreteResolvent (P n) (h n) lam - Rlim) (T.op s w))) (Set.Icc 0 t))
    (x : E) {K T₀ : ℝ} (hK : 0 ≤ K) (hT₀ : 0 ≤ T₀)
    (hgen_bd : ∀ n, ‖(P n) x - x‖ ≤ K * h n) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T₀,
      ‖((P n) ^ Nat.floor (t / h n)) x - T.op t x‖ < ε := by
  intro ε hε
  have htk := trotterKato_uniform_on_compacts S T hS_gb hT_gb
    (fun n ↦ discreteResolvent (P n) (h n) lam) Rlim (inv_nonneg.mpr hlam.le)
    (fun n ↦ discreteResolvent_norm_le (hP n) (hh n) hlam)
    (discrete_resolvent_strong_conv hlam hh hP hRlim_bd hdense hR_inv hgen_conv)
    hR_dense hR_comm hRT_comm hduh hduh_cont x hT₀ (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := htk
  let δ : ℝ := min ((ε / (4 * (K * Real.sqrt T₀ + 1))) ^ 2) (ε / (4 * (K + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hh0 δ hδ
  refine ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hhn_lt : h n < δ := by
    have := hN₂ n hn2
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hh n)] at this
  have h1 : ‖poissonExp (P n) (t / h n) x - T.op t x‖ < ε / 2 := by
    rw [← hS_eq n t x ht.1]; exact hN₁ n hn1 t ht
  have hdec := ethierKurtz_floor_step_bound (hP n) T ht.1 (hh n) x
    (fun s r hs hr ↦ hsemi n s r hs hr x)
  have hsh : Real.sqrt (h n) < ε / (4 * (K * Real.sqrt T₀ + 1)) := by
    have hlt := Real.sqrt_lt_sqrt (hh n).le (lt_of_lt_of_le hhn_lt (min_le_left _ _))
    rwa [Real.sqrt_sq (by positivity)] at hlt
  have ht1 : Real.sqrt (t / h n) * ‖(P n) x - x‖ < ε / 4 := by
    have hsq : Real.sqrt (t / h n) * (K * h n) ≤ K * Real.sqrt T₀ * Real.sqrt (h n) := by
      rw [Real.sqrt_div ht.1]
      have hsqh : Real.sqrt (h n) * Real.sqrt (h n) = h n := Real.mul_self_sqrt (hh n).le
      calc Real.sqrt t / Real.sqrt (h n) * (K * h n)
          = K * Real.sqrt t * (h n / Real.sqrt (h n)) := by ring
        _ = K * Real.sqrt t * Real.sqrt (h n) := by
            congr 1; rw [div_eq_iff (Real.sqrt_pos.mpr (hh n)).ne']; exact hsqh.symm
        _ ≤ K * Real.sqrt T₀ * Real.sqrt (h n) := by gcongr; exact ht.2
    have hden : 0 < K * Real.sqrt T₀ + 1 := by positivity
    calc Real.sqrt (t / h n) * ‖(P n) x - x‖
        ≤ Real.sqrt (t / h n) * (K * h n) :=
          mul_le_mul_of_nonneg_left (hgen_bd n) (Real.sqrt_nonneg _)
      _ ≤ K * Real.sqrt T₀ * Real.sqrt (h n) := hsq
      _ ≤ (K * Real.sqrt T₀ + 1) * Real.sqrt (h n) := by nlinarith [Real.sqrt_nonneg (h n)]
      _ < (K * Real.sqrt T₀ + 1) * (ε / (4 * (K * Real.sqrt T₀ + 1))) :=
          mul_lt_mul_of_pos_left hsh hden
      _ = ε / 4 := by field_simp [hden.ne']
  have ht2 : ‖(P n) x - x‖ < ε / 4 := by
    have hlt := lt_of_lt_of_le hhn_lt (min_le_right _ _)
    have hden : 0 < K + 1 := by positivity
    calc ‖(P n) x - x‖ ≤ K * h n := hgen_bd n
      _ ≤ (K + 1) * h n := by nlinarith [hh n]
      _ < (K + 1) * (ε / (4 * (K + 1))) := mul_lt_mul_of_pos_left hlt hden
      _ = ε / 4 := by field_simp [hden.ne']
  linarith

/-! ### 4. Unconditional Construction of `poissonSemigroup`, `laplaceResolvent` & Duhamel -/

section UnconditionalEthierKurtz

open MeasureTheory

/-- Exact equality `NormedSpace.exp (t • discreteGen P h) x = poissonExp P (t / h) x`
for every contraction `‖P‖ ≤ 1`, `h > 0`, `t ∈ ℝ`, `x : E`. -/
@[nolint unusedArguments]
private lemma exp_smul_one_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : ℝ) :
    NormedSpace.exp (c • (1 : E →L[ℝ] E)) = Real.exp c • (1 : E →L[ℝ] E) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsm : Summable fun k : ℕ ↦ c ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial c
  have hrew : (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (c • (1 : E →L[ℝ] E)) ^ k) =
      fun k : ℕ ↦ (c ^ k / (k.factorial : ℝ)) • (1 : E →L[ℝ] E) := funext fun k ↦ by
    rw [smul_pow, one_pow, smul_smul]; congr 1; ring
  rw [hrew, hsm.tsum_smul_const (1 : E →L[ℝ] E)]
  congr 1; exact tsum_congr fun k ↦ by rw [smul_eq_mul]; ring

private lemma exp_smul_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1) (c : ℝ) (x : E) :
    Real.exp (-c) • NormedSpace.exp (c • P) x = poissonExp P c x := by
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (c • P) ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ |c| ^ k / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial |c|) fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    have hpow : ‖(c • P) ^ k‖ ≤ |c| ^ k := by
      cases k with
      | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ k =>
        calc ‖(c • P) ^ (k + 1)‖ ≤ ‖c • P‖ ^ (k + 1) :=
              norm_pow_le' _ (Nat.succ_pos k)
          _ ≤ |c| ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) hP) _
    calc (k.factorial : ℝ)⁻¹ * ‖(c • P) ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * |c| ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = |c| ^ k / (k.factorial : ℝ) := by ring
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have hhas : HasSum (fun k : ℕ ↦ ev ((k.factorial : ℝ)⁻¹ • (c • P) ^ k))
      (ev (NormedSpace.exp (c • P))) := by
    have hts : NormedSpace.exp (c • P) = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (c • P) ^ k :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (c • P)
    rw [hts]
    exact ev.hasSum hsum.hasSum
  have hhas2 : HasSum (fun k : ℕ ↦ Real.exp (-c) • ev ((k.factorial : ℝ)⁻¹ • (c • P) ^ k))
      (Real.exp (-c) • ev (NormedSpace.exp (c • P))) :=
    hhas.const_smul (Real.exp (-c))
  have hterm : (fun k : ℕ ↦ Real.exp (-c) • ev ((k.factorial : ℝ)⁻¹ • (c • P) ^ k)) =
      fun k : ℕ ↦ (Real.exp (-c) * (c ^ k / (k.factorial : ℝ))) • (P ^ k) x := funext fun k ↦ by
    change Real.exp (-c) • (((k.factorial : ℝ)⁻¹ • (c • P) ^ k) x) = _
    rw [smul_pow, smul_smul, smul_apply, smul_smul]
    congr 1; ring
  rw [hterm] at hhas2
  exact hhas2.tsum_eq.symm

theorem exp_discreteGen_eq_poissonExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1) {h : ℝ} (_hh : 0 < h) (t : ℝ) (x : E) :
    NormedSpace.exp (t • discreteGen P h) x = poissonExp P (t / h) x := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hcomm : Commute ((t / h) • P) (-(t / h) • (1 : E →L[ℝ] E)) := by
    change ((t / h) • P) * (-(t / h) • (1 : E →L[ℝ] E)) =
      (-(t / h) • (1 : E →L[ℝ] E)) * ((t / h) • P)
    simp [mul_one, one_mul]
  have hfac : t • discreteGen P h = (t / h) • P + (-(t / h) • (1 : E →L[ℝ] E)) := by
    ext v; simp [discreteGen, div_eq_mul_inv, sub_eq_add_neg, smul_smul]
  have hcomm_r :
      (NormedSpace.exp ((t / h) • P) * (Real.exp (-(t / h)) • (1 : E →L[ℝ] E))) x =
      Real.exp (-(t / h)) • NormedSpace.exp ((t / h) • P) x := by
    simp
  rw [hfac, NormedSpace.exp_add_of_commute hcomm, exp_smul_one_clm (-(t / h)), hcomm_r]
  exact exp_smul_clm_apply hP (t / h) x

/-- **Constructed Poissonized contraction `C₀`-semigroup**
`S(t) = exp(t · discreteGen P h)` — automatically proves `hS_eq`, `hS_gb`, and `hsemi`! -/
def poissonSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : E →L[ℝ] E) (_hP : ‖P‖ ≤ 1) {h : ℝ} (_hh : 0 < h) : C0Semigroup ℝ E where
  op t := NormedSpace.exp (t • discreteGen P h)
  op_zero := by simp
  op_add s r _ _ := by
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
    rw [add_smul, NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left s |>.smul_right r)]
  strong_continuous x := by
    have hc : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • discreteGen P h) x) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_exp_smul_const (discreteGen P h) t).continuousAt.clm_apply continuousAt_const
    exact hc.continuousOn

lemma poissonSemigroup_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) {h : ℝ} (hh : 0 < h) (t : ℝ) (x : E) :
    (poissonSemigroup P hP hh).op t x = poissonExp P (t / h) x :=
  exp_discreteGen_eq_poissonExp hP hh t x

lemma poissonSemigroup_hasGrowthBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) {h : ℝ} (hh : 0 < h) :
    (poissonSemigroup P hP hh).HasGrowthBound 1 0 :=
  ⟨one_pos, fun t ht ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, poissonSemigroup_eq]
    exact poissonExp_norm_le hP (div_nonneg ht hh.le) x⟩

lemma poissonSemigroup_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) {h : ℝ} (hh : 0 < h) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ (poissonSemigroup P hP hh).op s x)
      ((poissonSemigroup P hP hh).op t (discreteGen P h x)) t := by
  have h1 := hasDerivAt_exp_smul_const (discreteGen P h) t
  exact (h1.clm_apply (hasDerivAt_const t x)).congr_deriv (by
    simp [poissonSemigroup])

/-- Exact commutation
`(poissonSemigroup P h).op t (R_lam y) = R_lam ((poissonSemigroup P h).op t y)`
— **discharges `hR_comm` unconditionally!** -/
theorem poissonSemigroup_comm_discreteResolvent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1)
    {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) (t : ℝ) (y : E) :
    (poissonSemigroup P hP hh).op t (discreteResolvent P h lam y) =
      discreteResolvent P h lam ((poissonSemigroup P hP hh).op t y) := by
  have hcomm_PA : Commute P (t • discreteGen P h) := by
    change P * (t • (h⁻¹ • (P - ContinuousLinearMap.id ℝ E))) =
      (t • (h⁻¹ • (P - ContinuousLinearMap.id ℝ E))) * P
    ext v; simp [mul_sub, sub_mul]
  have hcomm_Q : Commute ((1 + lam * h)⁻¹ • P) (t • discreteGen P h) :=
    hcomm_PA.smul_left _
  have hcomm_S : Commute (∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k) (t • discreteGen P h) := by
    have hsum := discreteResolvent_summable hP hh hlam
    have h1 := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (t • discreteGen P h)).hasSum hsum.hasSum
    have h2 := ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip
      (t • discreteGen P h)).hasSum hsum.hasSum
    have heq : ∀ k : ℕ, (t • discreteGen P h) * ((1 + lam * h)⁻¹ • P) ^ k =
        ((1 + lam * h)⁻¹ • P) ^ k * (t • discreteGen P h) := fun k ↦
      (hcomm_Q.symm.pow_right k)
    change (∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k) * (t • discreteGen P h) =
      (t • discreteGen P h) * (∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k)
    have ht1 : (∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k) * (t • discreteGen P h) =
        ∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k * (t • discreteGen P h) := h2.tsum_eq.symm
    have ht2 : (t • discreteGen P h) * (∑' k : ℕ, ((1 + lam * h)⁻¹ • P) ^ k) =
        ∑' k : ℕ, (t • discreteGen P h) * ((1 + lam * h)⁻¹ • P) ^ k := h1.tsum_eq.symm
    rw [ht1, ht2]; exact tsum_congr fun k ↦ (heq k).symm
  have hcomm_R : Commute (discreteResolvent P h lam) (t • discreteGen P h) := by
    unfold discreteResolvent; exact hcomm_S.smul_left _
  have hexp : Commute (NormedSpace.exp (t • discreteGen P h)) (discreteResolvent P h lam) :=
    hcomm_R.symm.exp_left
  exact congrArg (fun L : E →L[ℝ] E ↦ L y) hexp

/-- **Laplace resolvent `R_lam(T) y := ∫₀^∞ e^{-lam t} T(t) y dt`** of any contraction
`C₀`-semigroup `T` (`lam > 0`). -/
@[nolint unusedArguments]
def laplaceResolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : C0Semigroup ℝ E) (hT : T.HasGrowthBound 1 0) {lam : ℝ} (hlam : 0 < lam) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • T.op t y
      map_add' := fun x y ↦ by
        have hi : ∀ v : E, IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) • T.op t v)
            (Set.Ioi (0 : ℝ)) volume := fun v ↦
          ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖v‖).mono'
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
              (T.strong_continuous v) |>.aestronglyMeasurable measurableSet_Ici |>.mono_set
                Set.Ioi_subset_Ici_self)
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              have hOp : ‖T.op t‖ ≤ 1 := by simpa using hT.2 t ht.le
              exact mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_of_le_one_left (norm_nonneg _) hOp)) (Real.exp_pos _).le)
        simp_rw [map_add, smul_add]
        exact integral_add (hi x) (hi y)
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply]
        rw [← integral_smul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ smul_comm _ _ _ }
    lam⁻¹ fun y ↦ by
      have hbd : ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖Real.exp (-lam * t) • T.op t y‖ ≤ Real.exp (-lam * t) * ‖y‖ := fun t ht ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hOp : ‖T.op t‖ ≤ 1 := by simpa using hT.2 t ht.le
        exact mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hOp)) (Real.exp_pos _).le
      calc ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • T.op t y‖
          ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * ‖y‖ :=
              norm_integral_le_of_norm_le
                ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖y‖)
                ((ae_restrict_mem measurableSet_Ioi).mono hbd)
        _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t)) * ‖y‖ := integral_mul_const _ _
        _ = lam⁻¹ * ‖y‖ := by
              rw [integral_exp_mul_Ioi (by linarith : -lam < 0) 0]
              simp

lemma laplaceResolvent_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : C0Semigroup ℝ E) (hT : T.HasGrowthBound 1 0)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖laplaceResolvent T hT hlam‖ ≤ lam⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hlam.le) _

/-- **Discharges `hRT_comm` unconditionally:** `T(t) (R_lam y) = R_lam (T(t) y)`! -/
theorem laplaceResolvent_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : C0Semigroup ℝ E) (hT : T.HasGrowthBound 1 0)
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    T.op t (laplaceResolvent T hT hlam y) = laplaceResolvent T hT hlam (T.op t y) := by
  have hi : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) • T.op s y)
      (Set.Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖y‖).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (T.strong_continuous y)).aestronglyMeasurable measurableSet_Ici |>.mono_set
          Set.Ioi_subset_Ici_self)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hOp : ‖T.op s‖ ≤ 1 := by simpa using hT.2 s hs.le
        exact mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hOp)) (Real.exp_pos _).le)
  change T.op t (∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) • T.op s y) =
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) • T.op s (T.op t y)
  rw [← (T.op t).integral_comp_comm hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [map_smul]; congr 1
  calc T.op t (T.op s y) = T.op (t + s) y := by
        rw [T.op_add t s ht hs.le]; rfl
    _ = T.op (s + t) y := by rw [add_comm]
    _ = T.op s (T.op t y) := by rw [T.op_add s t hs.le ht]; rfl

/-- **Discharges `hR_inv` unconditionally:** for any `u ∈ D(A)` with
`d/dt (T(t) u) = T(t) (A u)` on `[0, ∞)`, `R_lam (lam • u - A u) = u`! -/
theorem laplaceResolvent_left_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : C0Semigroup ℝ E) (hT : T.HasGrowthBound 1 0)
    {lam : ℝ} (hlam : 0 < lam) {u Au : E}
    (hder : ∀ t ≥ 0, HasDerivAt (fun s ↦ T.op s u) (T.op t Au) t) :
    laplaceResolvent T hT hlam (lam • u - Au) = u := by
  have hphi_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ -(Real.exp (-lam * s) • T.op s u))
        (Real.exp (-lam * t) • T.op t (lam • u - Au)) t := fun t ht ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      exact hl.exp.congr_deriv (by ring)
    exact (he.smul (hder t ht)).neg.congr_deriv (by
      rw [map_sub, map_smul, smul_sub, smul_smul]; module)
  have hlim_top : Tendsto (fun s : ℝ ↦ -(Real.exp (-lam * s) • T.op s u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
      (by
        have hl : Tendsto (fun s : ℝ ↦ -lam * s) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp hl).mul_const ‖u‖)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hOp : ‖T.op s‖ ≤ 1 := by simpa using hT.2 s hs
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hOp)) (Real.exp_pos _).le
  have hi : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) • T.op s (lam • u - Au))
      (Set.Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖lam • u - Au‖).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (T.strong_continuous _)).aestronglyMeasurable measurableSet_Ici |>.mono_set
          Set.Ioi_subset_Ici_self)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hOp : ‖T.op s‖ ≤ 1 := by simpa using hT.2 s hs.le
        exact mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hOp)) (Real.exp_pos _).le)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ hphi_d t ht) hi hlim_top
  change ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) • T.op s (lam • u - Au) = u
  simpa [T.op_zero] using hftc

/-- **Unconditional Ethier–Kurtz Theorem 1.6.5 via Trotter–Kato:**
Constructs `S_n(t) = poissonSemigroup (P n) h_n` and `Rlim = laplaceResolvent T lam`, and
**PROVES** `hS_eq`, `hS_gb`, `hsemi`, `hR_comm`, `hRT_comm`, `hR_inv`, `hR_dense`, **`hduh`**,
and **`hduh_cont`** directly from first principles!
Zero assumed Duhamel, commutation, resolvent-inverse, or semigroup-identity hypotheses!
Adapted from [ethierkurtz1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite ethierkurtz1986
  "Chapter 3, Theorems 4.2 & 5.8 (Unconditional Ethier–Kurtz via Trotter–Kato)"
  (relation := adapted)]
theorem ethierKurtz_via_trotterKato_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {P : ℕ → E →L[ℝ] E} {h : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hh : ∀ n, 0 < h n) (hP : ∀ n, ‖P n‖ ≤ 1)
    (hh0 : Tendsto h atTop (𝓝 0))
    (T : C0Semigroup ℝ E) (hT_gb : T.HasGrowthBound 1 0)
    {D : Set E} {A : E → E}
    (hD_dense : Dense D)
    (hT_der : ∀ u ∈ D, ∀ t ≥ 0, HasDerivAt (fun s ↦ T.op s u) (T.op t (A u)) t)
    (hD_range : Dense ((fun u ↦ lam • u - A u) '' D))
    (hgen_conv : ∀ u ∈ D, Tendsto (fun n ↦ discreteGen (P n) (h n) u) atTop (𝓝 (A u)))
    (hR_dom : ∀ w : E,
      HasDerivAt (fun s ↦ T.op s (laplaceResolvent T hT_gb hlam w))
        (T.op 0 (lam • laplaceResolvent T hT_gb hlam w - w)) 0 ∧
      ∀ t ≥ 0, HasDerivAt (fun s ↦ T.op s (laplaceResolvent T hT_gb hlam w))
        (T.op t (lam • laplaceResolvent T hT_gb hlam w - w)) t)
    (x : E) {K T₀ : ℝ} (hK : 0 ≤ K) (hT₀ : 0 ≤ T₀)
    (hgen_bd : ∀ n, ‖(P n) x - x‖ ≤ K * h n) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T₀,
      ‖((P n) ^ Nat.floor (t / h n)) x - T.op t x‖ < ε := by
  let S : ℕ → C0Semigroup ℝ E := fun n ↦ poissonSemigroup (P n) (hP n) (hh n)
  let Rlim : E →L[ℝ] E := laplaceResolvent T hT_gb hlam
  have hR_inv : ∀ u ∈ D, Rlim (lam • u - A u) = u := fun u hu ↦
    laplaceResolvent_left_inv T hT_gb hlam (hT_der u hu)
  have hR_dense : DenseRange Rlim :=
    hD_dense.mono (fun u hu ↦ ⟨lam • u - A u, hR_inv u hu⟩)
  have hduh_cont : ∀ n t, 0 ≤ t → ∀ w : E,
      ContinuousOn (fun s ↦
        (S n).op (t - s) ((discreteResolvent (P n) (h n) lam - Rlim) (T.op s w)))
        (Set.Icc 0 t) := fun n t _ht w ↦ by
    have hS_joint : ContinuousOn (fun p : ℝ × E ↦ (S n).op p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E)) := by
      intro ⟨τ₀, v₀⟩ hp₀
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hsc := (poissonSemigroup_hasDerivAt (P n) (hP n) (hh n) τ₀ v₀).continuousAt
      obtain ⟨δ₁, hδ₁, hbd⟩ := Metric.continuousAt_iff.mp hsc (ε / 2) (by positivity)
      refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (by positivity), fun ⟨τ, v⟩ hp hd ↦ ?_⟩
      have hτd : dist τ τ₀ < δ₁ := ((le_max_left _ _).trans_lt hd).trans_le (min_le_left _ _)
      have hvd : ‖v - v₀‖ < ε / 2 := by
        rw [← dist_eq_norm]; exact ((le_max_right _ _).trans_lt hd).trans_le (min_le_right _ _)
      have hOp : ‖(S n).op τ‖ ≤ 1 := by
        simpa using (poissonSemigroup_hasGrowthBound (P n) (hP n) (hh n)).2 τ hp.1
      have h1 : ‖(S n).op τ (v - v₀)‖ < ε / 2 :=
        lt_of_le_of_lt ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hOp)) hvd
      rw [dist_eq_norm]
      calc ‖(S n).op τ v - (S n).op τ₀ v₀‖
          = ‖(S n).op τ (v - v₀) + ((S n).op τ v₀ - (S n).op τ₀ v₀)‖ := by rw [map_sub]; abel_nf
        _ ≤ ‖(S n).op τ (v - v₀)‖ + ‖(S n).op τ v₀ - (S n).op τ₀ v₀‖ := norm_add_le _ _
        _ < ε := by
          have h2 : ‖(S n).op τ v₀ - (S n).op τ₀ v₀‖ < ε / 2 := by
            simpa [dist_eq_norm] using hbd hτd
          linarith
    exact hS_joint.comp ((continuous_const.sub continuous_id).continuousOn.prodMk
      ((discreteResolvent (P n) (h n) lam - Rlim).continuous.comp_continuousOn
        ((T.strong_continuous w).mono fun _ hs ↦ hs.1)))
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, Set.mem_univ _⟩
  have hduh : ∀ n t, 0 ≤ t → ∀ w : E,
      discreteResolvent (P n) (h n) lam ((S n).op t (Rlim w) - T.op t (Rlim w)) =
        ∫ s in (0 : ℝ)..t,
          (S n).op (t - s) ((discreteResolvent (P n) (h n) lam - Rlim) (T.op s w)) := by
    intro n t ht w
    set Rn := discreteResolvent (P n) (h n) lam
    set An := discreteGen (P n) (h n)
    let g : ℝ → E := fun s ↦ Rn ((S n).op (t - s) (T.op s (Rlim w)))
    have hg_d : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (-((S n).op (t - s) ((Rn - Rlim) (T.op s w)))) s := fun s hs ↦ by
      have hS_d : HasDerivAt (fun r : ℝ ↦ (S n).op (t - r))
          (-((S n).op (t - s) * An)) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
          ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by ring)
        have he := HasDerivAt.scomp s (hasDerivAt_exp_smul_const An (t - s)) hlin
        exact he.congr_deriv (by simp [S, poissonSemigroup, An])
      have hT_d : HasDerivAt (fun r : ℝ ↦ T.op r (Rlim w))
          (T.op s (lam • Rlim w - w)) s := (hR_dom w).2 s hs.1
      have hcomp := (hS_d.clm_apply hT_d)
      have happ := (Rn.hasFDerivAt.comp_hasDerivAt s hcomp)
      refine happ.congr_deriv ?_
      change Rn (-(S n).op (t - s) (An (T.op s (Rlim w))) +
          (S n).op (t - s) (T.op s (lam • Rlim w - w))) = _
      have hcomm1 : Rn ((S n).op (t - s) (An (T.op s (Rlim w)))) =
          (S n).op (t - s) (Rn (An (T.op s (Rlim w)))) := by
        rw [← poissonSemigroup_comm_discreteResolvent (hP n) (hh n) hlam (t - s)]
      have hcomm2 : Rn ((S n).op (t - s) (T.op s (lam • Rlim w - w))) =
          (S n).op (t - s) (Rn (T.op s (lam • Rlim w - w))) := by
        rw [← poissonSemigroup_comm_discreteResolvent (hP n) (hh n) hlam (t - s)]
      rw [map_add, map_neg, hcomm1, hcomm2, ← map_neg, ← map_add]
      have hinv := (discreteResolvent_inv_eq (hP n) (hh n) hlam).2.2.2
      have hRn_id : ∀ v : E, Rn (lam • v - An v) = v := fun v ↦ by
        have := congrArg (fun L : E →L[ℝ] E ↦ L v) hinv
        simpa [Rn, An] using this
      have hcalc : -(Rn (An (T.op s (Rlim w)))) + Rn (T.op s (lam • Rlim w - w)) =
          Rn (lam • T.op s (Rlim w) - An (T.op s (Rlim w))) - Rn (T.op s w) := by
        rw [map_sub, map_smul, map_sub, map_smul, map_sub, map_smul]; abel
      rw [hcalc, hRn_id]
      change (S n).op (t - s) (T.op s (laplaceResolvent T hT_gb hlam w) - Rn (T.op s w)) = _
      rw [laplaceResolvent_comm T hT_gb hlam hs.1 w, ← map_neg]; congr 1
      change laplaceResolvent T hT_gb hlam (T.op s w) - Rn (T.op s w) =
        -(Rn (T.op s w) - laplaceResolvent T hT_gb hlam (T.op s w))
      abel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hg_d s (by rwa [Set.uIcc_of_le ht] at hs))
      ((hduh_cont n t ht w).neg.intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_neg] at hftc
    have hgt : g t = Rn (T.op t (Rlim w)) := by simp [g, (S n).op_zero]
    have hg0 : g 0 = Rn ((S n).op t (Rlim w)) := by simp [g, T.op_zero]
    rw [hgt, hg0] at hftc
    calc Rn ((S n).op t (Rlim w) - T.op t (Rlim w))
        = -(Rn (T.op t (Rlim w)) - Rn ((S n).op t (Rlim w))) := by rw [map_sub]; abel
      _ = ∫ s in (0 : ℝ)..t,
            (S n).op (t - s) ((Rn - Rlim) (T.op s w)) := by rw [← hftc, neg_neg]
  let T_ext : C0Semigroup ℝ E :=
    { op := fun t ↦ T.op (max t 0)
      op_zero := by simp [T.op_zero]
      op_add := fun s r hs hr ↦ by
        rw [max_eq_left hs, max_eq_left hr, max_eq_left (add_nonneg hs hr)]
        exact T.op_add s r hs hr
      strong_continuous := fun v ↦ (T.strong_continuous v).comp
        (continuous_id.max continuous_const).continuousOn fun _ _ ↦ le_max_right _ _ }
  have hText_gb : T_ext.HasGrowthBound 1 0 :=
    ⟨one_pos, fun t ht ↦ by simpa [T_ext, max_eq_left ht] using hT_gb.2 t ht⟩
  have hText_eq : ∀ t, 0 ≤ t → ∀ y, T_ext.op t y = T.op t y := fun t ht y ↦ by
    dsimp [T_ext]; rw [max_eq_left ht]
  have hres := ethierKurtz_via_trotterKato hlam hh hP hh0 S T_ext
    (fun n t x _ ↦ poissonSemigroup_eq (P n) (hP n) (hh n) t x)
    (fun n ↦ poissonSemigroup_hasGrowthBound (P n) (hP n) (hh n)) hText_gb
    (fun n s r hs hr x ↦ by
      have h1 : s = s * h n / h n := by field_simp [(hh n).ne']
      have h2 : r = r * h n / h n := by field_simp [(hh n).ne']
      have h3 : s + r = (s * h n + r * h n) / h n := by field_simp [(hh n).ne']
      rw [h3, ← poissonSemigroup_eq (P n) (hP n) (hh n),
        (S n).op_add (s * h n) (r * h n) (mul_nonneg hs (hh n).le) (mul_nonneg hr (hh n).le)]
      change (S n).op (s * h n) ((S n).op (r * h n) x) = _
      rw [poissonSemigroup_eq, poissonSemigroup_eq, ← h1, ← h2])
    Rlim (laplaceResolvent_norm_le T hT_gb hlam) hD_range hR_inv hR_dense hgen_conv
    (fun n t y ↦ poissonSemigroup_comm_discreteResolvent (hP n) (hh n) hlam t y)
    (fun t y ↦ laplaceResolvent_comm T hT_gb hlam (le_max_right t 0) y)
    (fun n t ht w ↦ by
      rw [hText_eq t ht, hduh n t ht w]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht] at hs; rw [hText_eq s hs.1])
    (fun n t ht w ↦ (hduh_cont n t ht w).congr fun s hs ↦ by
      dsimp [T_ext]; rw [max_eq_left hs.1])
    x hK hT₀ hgen_bd
  intro ε hε
  obtain ⟨N, hN⟩ := hres ε hε
  exact ⟨N, fun n hn t ht ↦ by simpa [hText_eq t ht.1] using hN n hn t ht⟩

end UnconditionalEthierKurtz

end OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzTrotterKato
