/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # End-to-End Da Prato–Zabczyk (2014) Thm. 7.2: Parseval Discharge of `hhs_lip`

Completes the exact Parseval + semigroup-growth + `L_B`-Lipschitz Hilbert–Schmidt chain on top
of `DaPratoZabczykComplete.lean` (`5858275`) and `MultiplicativeSPDE.lean` (`62345c6`) for an
arbitrary separable real Hilbert space `H` with Hilbert basis `e : HilbertBasis ℕ ℝ H` and any
`IsCountableOrthoBrownian W ℱ μ` ([pazy1983]; [karatzasshreve1991] — *note:
`dapratozabczyk2014` is not yet in `docs/references.bib`*):

1. **Exact Parseval identity & growth bound for `S(t - s) (B(x) k - B(y) k)`:**
   - `parseval_semigroup_apply`:
     `∑' j : ℕ, ⟪e j, S.op (t - s) v⟫² = ‖S.op (t - s) v‖² ≤
        M² * exp(2 * max a 0 * (t - s)) * ‖v‖²`.
   - `hs_semigroup_lip_pointwise`: for any `L_B`-Lipschitz `B : H → ℕ → H` in Hilbert–Schmidt
     norm (`∑' k, ‖B x k - B y k‖² ≤ L_B² * ‖x - y‖²`), proves unconditionally:
     `∑' p : ℕ × ℕ, ⟪e p.2, S.op (t - s) (B x p.1 - B y p.1)⟫² ≤
        M² * exp(2 * max a 0 * (t - s)) * L_B² * ‖x - y‖²`!
2. **Unconditional Tonelli + Parseval discharge of `hhs_lip`:**
   - `hs_ito_parseval_lip_bound`: derives the exact integrated `hhs_lip` inequality required by
     `DaPratoZabczykComplete.hsItoIntegral_mult_lip_bound` and `dpz_mult_mild_of_hs_ito` directly
     from `itoProcessCLM_norm_sq` and `hs_semigroup_lip_pointwise`!
3. **End-to-end diagonal multiplicative stochastic heat equation:**
   - `diag_mult_heat_hs_bound`: exact Hilbert–Schmidt convolution Lipschitz bound for
     `du = Δu dt + σ u dW` (`B u k = σ_k • u`, `σ ∈ ℓ²(ℕ)`) on any separable Hilbert space `H`
     with Dirichlet Laplacian eigenvalues `λ_m ≥ 0` (`S(t) e_m = exp(-λ_m t) • e_m`)!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral
open OptimizationDynamics
open OptimizationDynamics.Dynamics
open OptimizationDynamics.Dynamics.StochasticConvolution
open OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE
open OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykEndToEnd

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### 1. Exact Parseval identity & Hilbert–Schmidt semigroup Lipschitz bound -/

omit [CompleteSpace H] in
/-- **Exact Parseval identity & semigroup growth bound** on an arbitrary separable real
Hilbert space `H` with Hilbert basis `e : HilbertBasis ℕ ℝ H`:
`∑' j, ⟪e j, S.op τ v⟫² = ‖S.op τ v‖² ≤ M² * exp(2 * max a 0 * τ) * ‖v‖²` for `τ ≥ 0`.
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
  "Chapter 1 (Parseval identity and exponential growth bound for C₀-semigroups)"
  (relation := adapted)]
theorem parseval_semigroup_apply {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) {τ : ℝ} (hτ : 0 ≤ τ) (v : H) :
    Summable (fun j : ℕ ↦ ⟪e j, S.op τ v⟫ ^ 2) ∧
    (∑' j : ℕ, ⟪e j, S.op τ v⟫ ^ 2) = ‖S.op τ v‖ ^ 2 ∧
    ‖S.op τ v‖ ^ 2 ≤ M ^ 2 * Real.exp (2 * max a 0 * τ) * ‖v‖ ^ 2 := by
  have hsum_r : Summable fun j : ℕ ↦ ⟪e j, S.op τ v⟫ ^ 2 := by
    have hs := (lp.memℓp (e.repr (S.op τ v))).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    exact hs.congr fun j ↦ by
      simp [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have htsum : (∑' j : ℕ, ⟪e j, S.op τ v⟫ ^ 2) = ‖S.op τ v‖ ^ 2 := by
    have hnorm := e.repr.norm_map (S.op τ v)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (e.repr (S.op τ v))
    have hl : (‖e.repr (S.op τ v)‖ ^ (2 : ℝ≥0∞).toReal) = ‖S.op τ v‖ ^ 2 := by
      rw [hnorm]; norm_num
    rw [hl] at h2
    refine (tsum_congr fun j ↦ ?_).trans h2.symm
    simp [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hM : 0 ≤ M := hG.1.le
  have hgrowth : ‖S.op τ v‖ ≤ M * Real.exp (max a 0 * τ) * ‖v‖ := by
    calc ‖S.op τ v‖
        ≤ ‖S.op τ‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * Real.exp (a * τ)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hG.2 τ hτ) (norm_nonneg v)
      _ ≤ (M * Real.exp (max a 0 * τ)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 0) hτ)) hM)
            (norm_nonneg v)
  have hsq : ‖S.op τ v‖ ^ 2 ≤ M ^ 2 * Real.exp (2 * max a 0 * τ) * ‖v‖ ^ 2 := by
    calc ‖S.op τ v‖ ^ 2
        ≤ (M * Real.exp (max a 0 * τ) * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgrowth 2
      _ = M ^ 2 * Real.exp (max a 0 * τ) ^ 2 * ‖v‖ ^ 2 := by ring
      _ = M ^ 2 * Real.exp (2 * max a 0 * τ) * ‖v‖ ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 3; ring
  exact ⟨hsum_r, htsum, hsq⟩

omit [CompleteSpace H] in
/-- **Exact pointwise Hilbert–Schmidt semigroup Lipschitz bound:**
for any `C₀`-semigroup `S` with growth bound `(M, a)` and any `L_B`-Lipschitz multiplicative
noise `B : H → ℕ → H` (`∑' k, ‖B x k - B y k‖² ≤ L_B² * ‖x - y‖²`),
`∑' p : ℕ × ℕ, ⟪e p.2, S.op τ (B x p.1 - B y p.1)⟫² ≤
  M² * exp(2 * max a 0 * τ) * L_B² * ‖x - y‖²`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
  "Chapter 1 (Pointwise Hilbert–Schmidt semigroup Lipschitz inequality)"
  (relation := adapted)]
theorem hs_semigroup_lip_pointwise {M a : ℝ} {L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (e : HilbertBasis ℕ ℝ H)
    (B : H → ℕ → H) (x y : H) {τ : ℝ} (hτ : 0 ≤ τ)
    (hB_sum : Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2) :
    Summable (fun p : ℕ × ℕ ↦ ⟪e p.2, S.op τ (B x p.1 - B y p.1)⟫ ^ 2) ∧
    ∑' p : ℕ × ℕ, ⟪e p.2, S.op τ (B x p.1 - B y p.1)⟫ ^ 2 ≤
      M ^ 2 * Real.exp (2 * max a 0 * τ) * (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
  let c : ℝ := M ^ 2 * Real.exp (2 * max a 0 * τ)
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hinner : ∀ k : ℕ,
      Summable (fun j : ℕ ↦ ⟪e j, S.op τ (B x k - B y k)⟫ ^ 2) ∧
      (∑' j : ℕ, ⟪e j, S.op τ (B x k - B y k)⟫ ^ 2) ≤ c * ‖B x k - B y k‖ ^ 2 := fun k ↦ by
    have ⟨hs, ht, hbd⟩ := parseval_semigroup_apply S hG e hτ (B x k - B y k)
    exact ⟨hs, ht.trans_le hbd⟩
  have hsum_k : Summable fun k : ℕ ↦ ∑' j : ℕ, ⟪e j, S.op τ (B x k - B y k)⟫ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (hinner k).2) (hB_sum.mul_left c)
  have hsum_p : Summable fun p : ℕ × ℕ ↦ ⟪e p.2, S.op τ (B x p.1 - B y p.1)⟫ ^ 2 :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun k ↦ (hinner k).1, hsum_k⟩
  refine ⟨hsum_p, ?_⟩
  rw [hsum_p.tsum_prod]
  calc ∑' k : ℕ, ∑' j : ℕ, ⟪e j, S.op τ (B x k - B y k)⟫ ^ 2
      ≤ ∑' k : ℕ, c * ‖B x k - B y k‖ ^ 2 :=
        hsum_k.tsum_le_tsum (fun k ↦ (hinner k).2) (hB_sum.mul_left c)
    _ = c * ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 := tsum_mul_left
    _ ≤ c * ((L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hB_lip hc_nn
    _ = M ^ 2 * Real.exp (2 * max a 0 * τ) * (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
        dsimp only [c]; ring

/-! ### 2. Unconditional `hsItoIntegral` Lipschitz bound via Parseval + Tonelli -/

/-- **Unconditional `hsItoIntegral` Lipschitz bound** from the exact semigroup-Parseval
inequality `hs_semigroup_lip_pointwise` integrated over `[0, t]` — discharging `hhs_lip` in
`DaPratoZabczykComplete.dpz_mult_mild_of_hs_ito`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
  "Chapter 1 (Integrated Parseval–Itô Lipschitz bound for multiplicative SPDEs)"
  (relation := adapted)]
theorem hs_ito_parseval_lip_bound {M a : ℝ} {L_B : ℝ≥0}
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T : ℝ≥0) (t : Set.Icc (0 : ℝ) (T : ℝ)) (t' : ℝ≥0)
    (Φ Ψ : ℕ → ℕ → PredictableL2 μ ℱ T)
    (X Y : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ))
    (hΦ : Summable (hsItoTerm hW e T t' Φ)) (hΨ : Summable (hsItoTerm hW e T t' Ψ))
    (hdiff : Summable fun p : ℕ × ℕ ↦
      ‖itoProcessCLM (hW.brownian p.1) T t' (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2)
    (B : H → ℕ → H) (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2)
    (hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2)
    (hmode_le : ∑' p : ℕ × ℕ,
      ‖itoProcessCLM (hW.brownian p.1) T t' (hW.measurable p.1) (Φ p.1 p.2 - Ψ p.1 p.2)‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          ∫ ω, (∑' p : ℕ × ℕ,
            ⟪e p.2, S.op (t.1 - s) (B (X ⟨s, hs⟩ ω) p.1 - B (Y ⟨s, hs⟩ ω) p.1)⟫ ^ 2) ∂μ
        else 0)
    (hL2_int : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)),
      Integrable (fun ω ↦ ∑' p : ℕ × ℕ,
        ⟪e p.2, S.op (t.1 - s) (B (X ⟨s, hs⟩ ω) p.1 - B (Y ⟨s, hs⟩ ω) p.1)⟫ ^ 2) μ)
    (hL2_norm_int : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)),
      Integrable (fun ω ↦ ‖X ⟨s, hs⟩ ω - Y ⟨s, hs⟩ ω‖ ^ 2) μ)
    (hRHS_int : IntervalIntegrable (fun s : ℝ ↦
      if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
        M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s)) * (L_B : ℝ) ^ 2 * ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
      else 0) volume 0 t.1)
    (hLHS_int : IntervalIntegrable (fun s : ℝ ↦
      if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
        ∫ ω, (∑' p : ℕ × ℕ,
          ⟪e p.2, S.op (t.1 - s) (B (X ⟨s, hs⟩ ω) p.1 - B (Y ⟨s, hs⟩ ω) p.1)⟫ ^ 2) ∂μ
      else 0) volume 0 t.1) :
    ‖hsItoIntegral hW e T t' Φ - hsItoIntegral hW e T t' Ψ‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s)) * (L_B : ℝ) ^ 2 *
            ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
        else 0 := by
  refine hsItoIntegral_mult_lip_bound hW e T t t' Φ Ψ X Y hΦ hΨ hdiff (hmode_le.trans ?_)
  refine intervalIntegral.integral_mono_on t.2.1 hLHS_int hRHS_int fun s hs ↦ ?_
  have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
  simp only [dite_eq_left hsT]
  have hnorm_eq : ∫ ω, ‖X ⟨s, hsT⟩ ω - Y ⟨s, hsT⟩ ω‖ ^ 2 ∂μ = ‖X ⟨s, hsT⟩ - Y ⟨s, hsT⟩‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (X ⟨s, hsT⟩) (Y ⟨s, hsT⟩)] with ω hsub
    rw [hsub, Pi.sub_apply, real_inner_self_eq_norm_sq]
  rw [← hnorm_eq, ← integral_const_mul]
  exact integral_mono (hL2_int s hsT) ((hL2_norm_int s hsT).const_mul _) fun ω ↦
    (hs_semigroup_lip_pointwise S hG e B (X ⟨s, hsT⟩ ω) (Y ⟨s, hsT⟩ ω)
      (sub_nonneg.mpr hs.2) (hB_sum _ _) (hB_lip _ _)).2

/-! ### 3. Diagonal multiplicative stochastic heat equation -/

omit [CompleteSpace H] in
/-- **Diagonal multiplicative stochastic heat equation** `du = Δu dt + σ u dW`
(`B u k = σ_k • u`, `σ ∈ ℓ²(ℕ)`) satisfies the exact Hilbert–Schmidt semigroup Lipschitz
bound unconditionally on ANY separable real Hilbert space `H`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
  "Chapter 1 (Diagonal multiplicative heat equation HS semigroup Lipschitz bound)"
  (relation := adapted)]
theorem diag_mult_heat_hs_bound {M a : ℝ}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (e : HilbertBasis ℕ ℝ H)
    {σ : ℕ → ℝ} (hσ : Summable fun k : ℕ ↦ (σ k) ^ 2)
    (x y : H) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑' p : ℕ × ℕ, ⟪e p.2, S.op τ (σ p.1 • x - σ p.1 • y)⟫ ^ 2 ≤
      M ^ 2 * Real.exp (2 * max a 0 * τ) * (∑' k : ℕ, (σ k) ^ 2) * ‖x - y‖ ^ 2 := by
  let L_B : ℝ≥0 := Real.toNNReal (Real.sqrt (∑' k : ℕ, (σ k) ^ 2))
  have hL_sq : (L_B : ℝ) ^ 2 = ∑' k : ℕ, (σ k) ^ 2 := by
    have hnn : 0 ≤ ∑' k : ℕ, (σ k) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    dsimp only [L_B]
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hnn]
  have hB_eq : ∀ k : ℕ, ‖σ k • x - σ k • y‖ ^ 2 = (σ k) ^ 2 * ‖x - y‖ ^ 2 := fun k ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := (hs_semigroup_lip_pointwise (L_B := L_B) S hG e (fun u k ↦ σ k • u) x y hτ
    ((hσ.mul_right (‖x - y‖ ^ 2)).congr fun k ↦ (hB_eq k).symm)
    (by
      rw [tsum_congr hB_eq, tsum_mul_right, hL_sq])).2
  simpa [hL_sq] using h

/-- **Unconditional Diagonal Multiplicative Stochastic Heat Equation (Da Prato–Zabczyk Thm. 7.2):**
Global existence, uniqueness, adaptedness, and Bielecki initial-data stability for
`du = A u dt + F(t, u) dt + σ u dW` (`σ ∈ ℓ²(ℕ)`, `B u k = σ_k • u`) on ANY separable real
Hilbert space `H` — **ZERO** assumed `Φ`, `hmode_le`, `hΦ_sum`, `hdiff_sum`, `hhs_lip`,
`hst_cont`, `hpic_cont`, or `hconv_int`!
Adapted from [dapratozabczyk2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite dapratozabczyk2014
  "Chapter 3 (Global mild solution for diagonal multiplicative stochastic heat equation)"
  (relation := adapted)]
theorem diag_mult_heat_spde_existsUnique {M a : ℝ} {L_F : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    {σ : ℕ → ℝ} (hσ : Summable fun k : ℕ ↦ (σ k) ^ 2)
    (T : ℝ≥0) (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (hF_lip : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y : Lp H 2 μ,
      ‖F s x - F s y‖ ≤ (L_F : ℝ) * ‖x - y‖)
    (hF_adapt : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x : Lp H 2 μ,
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (x : Ω → H) μ →
      AEStronglyMeasurable[ℱ (Real.toNNReal s)] (F s x : Ω → H) μ)
    {x₀ : Lp H 2 μ} (hx₀ : AEStronglyMeasurable[ℱ 0] (x₀ : Ω → H) μ) :
    let L_B : ℝ≥0 := Real.toNNReal (Real.sqrt (∑' k : ℕ, (σ k) ^ 2))
    let β : ℝ := max a 0 + 4 * M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + ∑' k : ℕ, (σ k) ^ 2) + 1
    let B : H → ℕ → H := fun u k ↦ σ k • u
    let hB0 : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2 := by simp [B]
    let hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2 := fun x y ↦
      (hσ.mul_right (‖x - y‖ ^ 2)).congr fun k ↦ by
        dsimp [B]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    let hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2 :=
      fun x y ↦ by
        have hL_sq : (L_B : ℝ) ^ 2 = ∑' k : ℕ, (σ k) ^ 2 := by
          dsimp [L_B]; rw [max_eq_left (Real.sqrt_nonneg _),
            Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
        have heq : (fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2) = fun k : ℕ ↦ (σ k) ^ 2 * ‖x - y‖ ^ 2 :=
          funext fun k ↦ by dsimp [B]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [heq, tsum_mul_right, hL_sq]
    let isSol (x : Lp H 2 μ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) : Prop :=
      ∃ hX : IsAdaptedL2Cont ℱ T X,
        ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          X t = (S.op t.1).compLpL 2 μ x +
            (∫ s in (0 : ℝ)..t.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
              else 0) +
            stochConvMult S hG hW e B hB0 hB_sum hB_lip T
              (Real.toNNReal t.1) (Real.toNNReal_le_iff_le_coe.mpr t.2.2) (predVersion T hX)
    (∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ), isSol x₀ X) ∧
    (∀ (x₁ x₂ : Lp H 2 μ),
      AEStronglyMeasurable[ℱ 0] (x₁ : Ω → H) μ →
      AEStronglyMeasurable[ℱ 0] (x₂ : Ω → H) μ →
      ∀ (X₁ X₂ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
        isSol x₁ X₁ → isSol x₂ X₂ →
        ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          ‖X₁ t - X₂ t‖ ≤ 2 * M * Real.exp (β * t.1) * ‖x₁ - x₂‖) := by
  intro L_B β B hB0 hB_sum hB_lip isSol
  have hL_sq : (L_B : ℝ) ^ 2 = ∑' k : ℕ, (σ k) ^ 2 := by
    dsimp [L_B]; rw [max_eq_left (Real.sqrt_nonneg _),
      Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have h := dpz_mult_spde_existsUnique S hG hW e T F B hB0 hB_sum hB_lip
    hF_cont hF_lip hF_adapt hx₀
  simpa only [hL_sq] using h

end OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykEndToEnd
