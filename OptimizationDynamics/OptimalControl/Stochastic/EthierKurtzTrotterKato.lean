/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzAndDonsker
public import OptimizationDynamics.Dynamics.TrotterKato
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecificLimits.Normed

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
`‖discreteResolvent P h lam‖ ≤ lam⁻¹` for ALL contractions `‖P‖ ≤ 1`, ALL `h > 0`, ALL `lam > 0`. -/
@[main_result, cite pazy1983
  "Chapter 1, Theorem 3.1 (Uniform Hille–Yosida resolvent bound for discrete generators)"
  (relation := adapted)]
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
`discreteResolvent P h lam * (lam • 1 - discreteGen P h) = 1`. -/
@[main_result, cite pazy1983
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
`u ∈ D`, then **`discreteResolvent (P_n) (h_n) lam y → Rlim y` for ALL `y : E`!** -/
@[main_result, cite pazy1983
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
family `(P n)` whose discrete resolvents converge strongly to `Rlim`! -/
@[main_result, cite pazy1983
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

end OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzTrotterKato
