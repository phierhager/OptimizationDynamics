/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Infinite-Dimensional Fritz–John Multiplier Theorem with Radon Measures

This module establishes the first-order normal-and-abnormal Fritz–John multiplier theorem
`exists_radon_multiplier_fritz_john` on a convex subset `K` of an arbitrary real normed space `U`
with:

* finitely many affine equality constraints `G_eq : Fin m → U → ℝ`,
* finitely many Fréchet-differentiable inequality constraints `G_ineq : Fin r → U → ℝ`,
* a compact-Hausdorff state-path inequality constraint `G_path : U → (X →ᵇ ℝ)`.

The proof separates `0` from the interior of the linearized constraint image via Hahn–Banach
(`geometric_hahn_banach_point_open`) and represents the positive dual functional on `C(X, ℝ)`
by a finite regular Borel measure via `RealRMK.rieszMeasure` (`[clarke1990]`, `[vinter2000]`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped ENNReal BoundedContinuousFunction CompactlySupported

namespace OptimizationDynamics.OptimalControl

/-- Convert a nonnegative continuous linear functional on `X →ᵇ ℝ` (for compact Hausdorff `X`)
into a finite regular Borel measure representing it by Bochner integration. -/
private theorem exists_regular_measure_of_nonneg_clm
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (Λ : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (hΛ_nn : ∀ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ Λ g) :
    ∃ (μ : Measure X), μ.Regular ∧ IsFiniteMeasure μ ∧
      ∀ g : X →ᵇ ℝ, ∫ x, g x ∂μ = Λ g := by
  let posΛ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ Λ (BoundedContinuousFunction.mkOfCompact f.toContinuousMap)
      map_add' := fun f g ↦ by
        rw [← map_add]; congr 1
      map_smul' := fun r f ↦ by
        change Λ (BoundedContinuousFunction.mkOfCompact (r • f).toContinuousMap) =
          r * Λ (BoundedContinuousFunction.mkOfCompact f.toContinuousMap)
        have : BoundedContinuousFunction.mkOfCompact (r • f).toContinuousMap =
            r • BoundedContinuousFunction.mkOfCompact f.toContinuousMap := by ext x; rfl
        rw [this, map_smul, smul_eq_mul]
      monotone' := fun f g hfg ↦ by
        have := hΛ_nn (BoundedContinuousFunction.mkOfCompact g.toContinuousMap -
          BoundedContinuousFunction.mkOfCompact f.toContinuousMap) fun x ↦
            sub_nonneg.mpr (hfg x)
        rw [map_sub] at this; linarith }
  let μ : Measure X := RealRMK.rieszMeasure posΛ
  have hμ_reg : μ.Regular := RealRMK.regular_rieszMeasure posΛ
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_int : ∀ g : X →ᵇ ℝ, ∫ x, g x ∂μ = Λ g := fun g ↦ by
    have h1 := RealRMK.integral_rieszMeasure posΛ
      ⟨g.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
    change ∫ x, g x ∂μ = Λ (BoundedContinuousFunction.mkOfCompact g.toContinuousMap)
    exact h1
  exact ⟨μ, hμ_reg, hμ_fin, hμ_int⟩

/-- Finite-dimensional separation helper: if `E : Set (Fin m → ℝ)` is convex, contains `0`,
and `0 ∉ interior E`, then there is a nonzero `ν : Fin m → ℝ` with `∀ e ∈ E, 0 ≤ ∑ i, ν i * e i`. -/
private theorem exists_nonzero_sep_of_zero_not_mem_interior
    {m : ℕ} {E : Set (Fin m → ℝ)}
    (hE_conv : Convex ℝ E) (h0 : (0 : Fin m → ℝ) ∈ E) (h0_not : (0 : Fin m → ℝ) ∉ interior E) :
    ∃ ν : Fin m → ℝ, (∃ i, ν i ≠ 0) ∧ ∀ e ∈ E, 0 ≤ ∑ i, ν i * e i := by
  by_cases hspan : Submodule.span ℝ E = ⊤
  · -- `E` spans `ℝ^m` and contains `0`, so it contains a basis plus `0` and has nonempty interior.
    have hint_ne : (interior E).Nonempty := by
      obtain ⟨s, hs_sub, hs_span_eq, hs_li⟩ := exists_linearIndependent ℝ E
      have hs_span : Submodule.span ℝ (Set.range (fun i : s ↦ (i : Fin m → ℝ))) = ⊤ := by
        have hrg : Set.range (fun i : s ↦ (i : Fin m → ℝ)) = s := Subtype.range_coe
        rw [hrg, hs_span_eq, hspan]
      let B : Module.Basis s ℝ (Fin m → ℝ) := Module.Basis.mk hs_li hs_span.ge
      have hfin_s : Finite s := Module.Finite.finite_basis B
      let : Fintype s := Fintype.ofFinite s
      let S : Set (Fin m → ℝ) := {y | (∀ i : s, 0 < B.repr y i) ∧ ∑ i : s, B.repr y i < 1}
      have hS_open : IsOpen S := by
        have hrepr_cont : ∀ i : s, Continuous (fun y : Fin m → ℝ ↦ B.repr y i) := fun i ↦
          (continuous_apply i).comp
            ((Finsupp.linearEquivFunOnFinite ℝ ℝ s).toLinearMap.comp
              B.repr.toLinearMap).continuous_of_finiteDimensional
        have h1 : IsOpen {y : Fin m → ℝ | ∀ i : s, 0 < B.repr y i} := by
          have h := isOpen_iInter_of_finite fun i : s ↦
            isOpen_lt (continuous_const (y := (0 : ℝ))) (hrepr_cont i)
          convert h using 1; ext y; simp
        have h2 : IsOpen {y : Fin m → ℝ | ∑ i : s, B.repr y i < 1} :=
          isOpen_lt (continuous_finsetSum _ fun i _ ↦ hrepr_cont i) continuous_const
        exact h1.inter h2
      have hS_sub : S ⊆ E := fun y hy ↦ by
        have hcomb : y = ∑ i : s, B.repr y i • (i : Fin m → ℝ) +
            (1 - ∑ i : s, B.repr y i) • (0 : Fin m → ℝ) := by
          simp only [smul_zero, add_zero]
          simpa [B] using (B.sum_repr y).symm
        rw [hcomb]
        let t : Option s → ℝ := Option.elim' (1 - ∑ i : s, B.repr y i) (fun i ↦ B.repr y i)
        let p : Option s → Fin m → ℝ := Option.elim' 0 (fun i ↦ (i : Fin m → ℝ))
        have hsum := hE_conv.sum_mem (t := Finset.univ) (w := t) (z := p)
          (fun o _ ↦ by
            cases o with
            | none => exact sub_nonneg.mpr hy.2.le
            | some i => exact (hy.1 i).le)
          (by rw [Fintype.sum_option]; simp [t])
          (fun o _ ↦ by
            cases o with
            | none => exact h0
            | some i => exact hs_sub i.2)
        simpa [Fintype.sum_option, t, p, add_comm] using hsum
      have hS_ne : S.Nonempty := by
        let n : ℝ := (Fintype.card s : ℝ) + 1
        have hn : 0 < n := by positivity
        have hrepr_v : ∀ i : s, B.repr (∑ j : s, (1 / n) • (j : Fin m → ℝ)) i = 1 / n := by
          intro i
          rw [map_sum]
          simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          have hB : ∀ j : s, B.repr (j : Fin m → ℝ) = Finsupp.single j (1 : ℝ) := fun j ↦ by
            simpa [B] using B.repr_self j
          simp [hB, Finsupp.single_apply]
        refine ⟨∑ i : s, (1 / n) • (i : Fin m → ℝ), fun i ↦ ?_, ?_⟩
        · rw [hrepr_v i]; positivity
        · simp only [hrepr_v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_one_div, div_lt_one hn]; linarith
      exact hS_ne.mono (interior_maximal hS_sub hS_open)
    obtain ⟨L, hL_sep⟩ := geometric_hahn_banach_point_open hE_conv.interior isOpen_interior h0_not
    rw [map_zero] at hL_sep
    have hL_ge : ∀ e ∈ E, 0 ≤ L e := fun e he ↦ by
      obtain ⟨e₀, he₀⟩ := hint_ne
      have htend : Tendsto (fun t : ℝ ↦ L ((1 - t) • e + t • e₀)) (𝓝[>] 0) (𝓝 (L e)) := by
        have hc : Continuous (fun t : ℝ ↦ L ((1 - t) • e + t • e₀)) :=
          L.continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : (1 - t) • e + t • e₀ ∈ interior E :=
        hE_conv.combo_self_interior_subset_interior (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
          (Set.add_mem_add (Set.smul_mem_smul_set he) (Set.smul_mem_smul_set he₀))
      exact (hL_sep _ hmem).le
    refine ⟨fun i ↦ L (Pi.single i 1), ?_, fun e he ↦ ?_⟩
    · by_contra hall
      push Not at hall
      obtain ⟨e₀, he₀⟩ := hint_ne
      have hpos : 0 < L e₀ := hL_sep e₀ he₀
      have heq0 : L e₀ = 0 := by
        have hsum : e₀ = ∑ i : Fin m, e₀ i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum, map_sum]
        simp [map_smul, hall]
      linarith
    · have hsum : e = ∑ i : Fin m, e i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hLe : L e = ∑ i : Fin m, L (Pi.single i 1) * e i := by
        conv_lhs => rw [hsum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [← hLe]
      exact hL_ge e he
  · -- `E` lies in a proper subspace of `ℝ^m`.
    obtain ⟨v, hv⟩ : ∃ v : Fin m → ℝ, v ∉ Submodule.span ℝ E := by
      by_contra hall; push Not at hall
      exact hspan (Submodule.eq_top_iff'.mpr hall)
    have hclosed : IsClosed ((Submodule.span ℝ E : Set (Fin m → ℝ))) :=
      Submodule.closed_of_finiteDimensional _
    obtain ⟨L, u_sep, hL_sub, hL_v⟩ :=
      geometric_hahn_banach_closed_point (Submodule.span ℝ E).convex hclosed hv
    have hL_ker : ∀ y ∈ Submodule.span ℝ E, L y = 0 := fun y hy ↦ by
      by_contra hne
      have hbd : ∀ t : ℝ, L (t • y) < u_sep := fun t ↦
        hL_sub (t • y) ((Submodule.span ℝ E).smul_mem t hy)
      have h1 := hbd ((|u_sep| + 1) / L y)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
      linarith [le_abs_self u_sep]
    have hLv : L v ≠ 0 := by
      have h0_lt : 0 < u_sep := by simpa using hL_sub 0 (Submodule.zero_mem _)
      linarith
    refine ⟨fun i ↦ L (Pi.single i 1), ?_, fun e he ↦ ?_⟩
    · by_contra hall; push Not at hall
      have hsum : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have : L v = 0 := by
        rw [hsum, map_sum]; simp [map_smul, hall]
      exact hLv this
    · have hsum : e = ∑ i : Fin m, e i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hLe : L e = 0 := hL_ker e (Submodule.subset_span he)
      have hrep : ∑ i : Fin m, L (Pi.single i 1) * e i = L e := by
        conv_rhs => rw [hsum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [hrep, hLe]

/-- **13.15–13.16 Infinite-dimensional Fritz–John multiplier theorem with Radon measures**
(`[clarke1990]`, `[vinter2000]`).
Let `K` be a convex subset of a real normed space `U` and `X` a compact Hausdorff space. If
`u ∈ K` minimizes `J : U → ℝ` subject to finitely many affine equality constraints `G_eq i = 0`,
finitely many Fréchet-differentiable inequality constraints `G_ineq j ≤ 0`, and a compact-Hausdorff
path inequality constraint `G_path u x ≤ 0` for all `x ∈ X`, then there exists a **nontrivial**
multiplier tuple `(λ₀, ν_eq, ν_ineq, μ)` with `λ₀ ≥ 0`, `ν_ineq ≥ 0`, finite regular Borel measure
`μ` on `X`, complementary slackness, support containment, and first-order stationarity on `K`. -/
@[main_result, folklore]
theorem exists_radon_multiplier_fritz_john
    {U X : Type*} {m r : ℕ} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (K : Set U) (hK_conv : Convex ℝ K)
    (J : U → ℝ) (G_eq : Fin m → U → ℝ) (G_ineq : Fin r → U → ℝ) (G_path : U → (X →ᵇ ℝ))
    {u : U} (hu : u ∈ K)
    (hG_eq_feas : ∀ i, G_eq i u = 0)
    (hG_ineq_feas : ∀ j, G_ineq j u ≤ 0)
    (hG_path_feas : ∀ x, G_path u x ≤ 0)
    (hopt : ∀ v ∈ K, (∀ i, G_eq i v = 0) → (∀ j, G_ineq j v ≤ 0) → (∀ x, G_path v x ≤ 0) →
      J u ≤ J v)
    (J' : U →L[ℝ] ℝ) (hJ_fderiv : HasFDerivAt J J' u)
    (G_eq' : Fin m → U →L[ℝ] ℝ)
    (hG_eq_aff : ∀ i v, G_eq i v = G_eq i u + G_eq' i (v - u))
    (G_ineq' : Fin r → U →L[ℝ] ℝ) (hG_ineq_fderiv : ∀ j, HasFDerivAt (G_ineq j) (G_ineq' j) u)
    (G_path' : U →L[ℝ] (X →ᵇ ℝ)) (hG_path_fderiv : HasFDerivAt G_path G_path' u) :
    ∃ (lam : ℝ) (ν_eq : Fin m → ℝ) (ν_ineq : Fin r → ℝ) (μ : Measure X),
      0 ≤ lam ∧
      (∀ j, 0 ≤ ν_ineq j) ∧
      (∀ j, ν_ineq j * G_ineq j u = 0) ∧
      μ.Regular ∧ IsFiniteMeasure μ ∧
      (∫ x, G_path u x ∂μ = 0) ∧
      μ {x | G_path u x < 0} = 0 ∧
      (lam ≠ 0 ∨ (∃ i, ν_eq i ≠ 0) ∨ (∃ j, ν_ineq j ≠ 0) ∨ μ ≠ 0) ∧
      (∀ v ∈ K, 0 ≤ lam * J' (v - u) + ∑ i, ν_eq i * G_eq' i (v - u) +
        ∑ j, ν_ineq j * G_ineq' j (v - u) + ∫ x, G_path' (v - u) x ∂μ) := by
  let E_K : Set (Fin m → ℝ) := (fun v i ↦ G_eq' i (v - u)) '' K
  have hE_conv : Convex ℝ E_K := by
    intro e₁ ⟨v₁, hv₁, h1⟩ e₂ ⟨v₂, hv₂, h2⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, hK_conv hv₁ hv₂ ha hb hab, funext fun i ↦ ?_⟩
    have hsub : a • v₁ + b • v₂ - u = a • (v₁ - u) + b • (v₂ - u) := by
      rw [smul_sub, smul_sub]
      calc a • v₁ + b • v₂ - u = a • v₁ + b • v₂ - (a + b) • u := by rw [hab, one_smul]
        _ = _ := by rw [add_smul]; abel
    simp only [hsub, map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    rw [← h1, ← h2]
  have h0_E : (0 : Fin m → ℝ) ∈ E_K := ⟨u, hu, by ext i; simp⟩
  by_cases h0_int : (0 : Fin m → ℝ) ∈ interior E_K
  · -- Main case: `0 ∈ interior E_K`. Separate `0` from `interior C` in the product space.
    let Y := ℝ × (Fin r → ℝ) × (X →ᵇ ℝ) × (Fin m → ℝ)
    let C : Set Y := {z | ∃ v ∈ K,
      J' (v - u) < z.1 ∧
      (∀ j, G_ineq j u + G_ineq' j (v - u) < z.2.1 j) ∧
      (∀ x, G_path u x + G_path' (v - u) x < z.2.2.1 x) ∧
      (∀ i, G_eq' i (v - u) = z.2.2.2 i)}
    have hC_conv : Convex ℝ C := by
      rintro ⟨α₁, c₁, g₁, e₁⟩ ⟨v₁, hv₁, hα₁, hc₁, hg₁, he₁⟩
        ⟨α₂, c₂, g₂, e₂⟩ ⟨v₂, hv₂, hα₂, hc₂, hg₂, he₂⟩ a b ha hb hab
      have hsub : a • v₁ + b • v₂ - u = a • (v₁ - u) + b • (v₂ - u) := by
        rw [smul_sub, smul_sub]
        calc a • v₁ + b • v₂ - u = a • v₁ + b • v₂ - (a + b) • u := by rw [hab, one_smul]
          _ = _ := by rw [add_smul]; abel
      refine ⟨a • v₁ + b • v₂, hK_conv hv₁ hv₂ ha hb hab, ?_, ?_, ?_, ?_⟩
      · change J' (a • v₁ + b • v₂ - u) < a * α₁ + b * α₂
        rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simpa using hα₂
        · linarith [mul_lt_mul_of_pos_left hα₁ ha', mul_le_mul_of_nonneg_left hα₂.le hb]
      · intro j
        change G_ineq j u + G_ineq' j (a • v₁ + b • v₂ - u) < a * c₁ j + b * c₂ j
        rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hlin : G_ineq j u = a * G_ineq j u + b * G_ineq j u := by
          rw [← add_mul, hab, one_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simpa using hc₂ j
        · linarith [mul_lt_mul_of_pos_left (hc₁ j) ha',
            mul_le_mul_of_nonneg_left (hc₂ j).le hb, hlin]
      · intro x
        change G_path u x + (G_path' (a • v₁ + b • v₂ - u)) x < a * g₁ x + b * g₂ x
        rw [hsub, map_add, map_smul, map_smul]
        simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
          smul_eq_mul]
        have hlin : G_path u x = a * G_path u x + b * G_path u x := by
          rw [← add_mul, hab, one_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simpa using hg₂ x
        · linarith [mul_lt_mul_of_pos_left (hg₁ x) ha',
            mul_le_mul_of_nonneg_left (hg₂ x).le hb, hlin]
      · intro i
        change G_eq' i (a • v₁ + b • v₂ - u) = a * e₁ i + b * e₂ i
        rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he₁ i, he₂ i]
    have h0_not_C : (0 : Y) ∉ C := by
      rintro ⟨v, hvK, hJ_neg, hGi_neg, hGp_neg, hGe_zero⟩
      -- Show `u + s • (v - u)` is feasible and strictly better for small `s > 0`.
      let d : U := v - u
      have hline : HasDerivAt (fun s : ℝ ↦ u + s • d) d 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add u
      have hJ_d : HasDerivAt (fun s : ℝ ↦ J (u + s • d)) (J' d) 0 :=
        (by simpa only [zero_smul, add_zero] using hJ_fderiv : HasFDerivAt J J' _).comp_hasDerivAt
          0 hline
      have hJ_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), J (u + s • d) < J u := by
        have ht : Tendsto (fun s : ℝ ↦ (J (u + s • d) - J u) / s) (𝓝[>] 0) (𝓝 (J' d)) := by
          refine hJ_d.tendsto_slope_zero_right.congr fun s ↦ ?_
          simp only [smul_eq_mul, zero_add, zero_smul, add_zero, inv_mul_eq_div]
        filter_upwards [ht.eventually (gt_mem_nhds hJ_neg), self_mem_nhdsWithin] with s hs hs0
        have := (div_lt_iff₀ hs0).mp hs
        simp only [Prod.fst_zero, zero_mul] at this
        linarith
      have hGi_ev : ∀ j : Fin r, ∀ᶠ s in 𝓝[>] (0 : ℝ), G_ineq j (u + s • d) ≤ 0 := fun j ↦ by
        have hdj : HasDerivAt (fun s : ℝ ↦ G_ineq j (u + s • d)) (G_ineq' j d) 0 :=
          (by simpa only [zero_smul, add_zero] using hG_ineq_fderiv j :
            HasFDerivAt (G_ineq j) (G_ineq' j) _).comp_hasDerivAt 0 hline
        by_cases hlt : G_ineq j u < 0
        · have hc : ContinuousAt (fun s : ℝ ↦ G_ineq j (u + s • d)) 0 := hdj.continuousAt
          filter_upwards [(hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (gt_mem_nhds (by simpa only [zero_smul, add_zero] using hlt))] with s hs
          exact hs.le
        · have heq : G_ineq j u = 0 := le_antisymm (hG_ineq_feas j) (not_lt.mp hlt)
          have hdj_neg : G_ineq' j d < 0 := by
            have := hGi_neg j; simp only [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply] at this
            linarith
          have ht : Tendsto (fun s : ℝ ↦ (G_ineq j (u + s • d) - G_ineq j u) / s)
              (𝓝[>] 0) (𝓝 (G_ineq' j d)) :=
            hdj.tendsto_slope_zero_right.congr fun s ↦ by
              simp only [smul_eq_mul, zero_add, zero_smul, add_zero, inv_mul_eq_div]
          filter_upwards [ht.eventually (gt_mem_nhds hdj_neg), self_mem_nhdsWithin] with s hs hs0
          have := (div_lt_iff₀ hs0).mp hs
          rw [zero_mul] at this
          linarith
      have hGp_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x : X, G_path (u + s • d) x ≤ 0 := by
        have hc_ex : ∃ c > 0, ∀ x : X, G_path u x + G_path' d x ≤ -c := by
          rcases (show Nonempty X ∨ IsEmpty X by tauto) with hne | hempty
          · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
              ((G_path u).continuous.add (G_path' d).continuous).neg.continuousOn
            exact ⟨-(G_path u x₀ + G_path' d x₀), neg_pos.mpr (hGp_neg x₀), fun x ↦ by
              have := hx₀ (mem_univ x); dsimp at this; linarith⟩
          · exact ⟨1, one_pos, fun x ↦ (hempty.false x).elim⟩
        obtain ⟨c, hc_pos, hc_bd⟩ := hc_ex
        have hpd : HasDerivAt (fun s : ℝ ↦ G_path (u + s • d)) (G_path' d) 0 :=
          (by simpa only [zero_smul, add_zero] using hG_path_fderiv :
            HasFDerivAt G_path G_path' _).comp_hasDerivAt 0 hline
        have hslope := hpd.tendsto_slope_zero_right
        have hball : ∀ᶠ s in 𝓝[>] (0 : ℝ),
            ‖s⁻¹ • (G_path (u + s • d) - G_path u) - G_path' d‖ < c / 2 := by
          have := hslope.eventually (Metric.ball_mem_nhds (G_path' d) (half_pos hc_pos))
          filter_upwards [this] with s hs
          simpa only [Metric.mem_ball, dist_eq_norm, slope_def_module, zero_add, sub_zero,
            zero_smul, add_zero] using hs
        filter_upwards [hball, Ioo_mem_nhdsGT zero_lt_one] with s hs ⟨hs0, hs1⟩ x
        have hnx : |s⁻¹ * (G_path (u + s • d) x - G_path u x) - G_path' d x| ≤ c / 2 := by
          have := (BoundedContinuousFunction.norm_coe_le_norm
            (s⁻¹ • (G_path (u + s • d) - G_path u) - G_path' d) x).trans hs.le
          simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply,
            BoundedContinuousFunction.smul_apply, smul_eq_mul] using this
        have hle := (abs_le.mp hnx).2
        have hmul : G_path (u + s • d) x - G_path u x - s * G_path' d x ≤ (c / 2) * s := by
          have := mul_le_mul_of_nonneg_right hle hs0.le
          field_simp [hs0.ne'] at this
          linarith
        have h1 : (1 - s) * G_path u x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1.le) (hG_path_feas x)
        have h2 : s * (G_path u x + G_path' d x) ≤ -c * s :=
          (mul_le_mul_of_nonneg_left (hc_bd x) hs0.le).trans_eq (mul_comm _ _)
        nlinarith [h1, h2, hmul, hs0]
      have hall_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          s ∈ Ioo (0 : ℝ) 1 ∧ J (u + s • d) < J u ∧
          (∀ j, G_ineq j (u + s • d) ≤ 0) ∧ (∀ x, G_path (u + s • d) x ≤ 0) :=
        Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
          (hJ_ev.and ((Filter.eventually_all.mpr hGi_ev).and hGp_ev))
      obtain ⟨s, ⟨hs0, hs1⟩, hJs, hGis, hGps⟩ := hall_ev.exists
      have hu_s : u + s • d ∈ K := by
        have heq : u + s • d = (1 - s) • u + s • v := by
          dsimp only [d]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]; exact hK_conv hu hvK (sub_nonneg.mpr hs1.le) hs0.le (by ring)
      have hGe_s : ∀ i, G_eq i (u + s • d) = 0 := fun i ↦ by
        rw [hG_eq_aff i (u + s • d), hG_eq_feas i, zero_add]
        simp [d, map_smul, hGe_zero i]
      linarith [hopt (u + s • d) hu_s hGe_s hGis hGps]
    -- Show `interior C` is nonempty using `0 ∈ interior E_K` and a finite `ℓ¹` cross-polytope.
    have hint_ne : (interior C).Nonempty := by
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
      let η : ℝ := δ / 2
      have hη_pos : 0 < η := half_pos hδ_pos
      have hpos_mem : ∀ i : Fin m, ∃ v ∈ K, (fun k ↦ G_eq' k (v - u)) = η • Pi.single i 1 := by
        intro i
        have hm : η • Pi.single i (1 : ℝ) ∈ Metric.ball (0 : Fin m → ℝ) δ := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_pos]
          intro k
          by_cases hki : k = i
          · subst hki; simp [η, Real.norm_of_nonneg hη_pos.le]; linarith
          · simp [Pi.single_eq_of_ne hki, hδ_pos]
        exact hball hm
      have hneg_mem : ∀ i : Fin m, ∃ v ∈ K, (fun k ↦ G_eq' k (v - u)) = (-η) • Pi.single i 1 := by
        intro i
        have hm : (-η) • Pi.single i (1 : ℝ) ∈ Metric.ball (0 : Fin m → ℝ) δ := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_pos]
          intro k
          by_cases hki : k = i
          · subst hki
            simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Real.norm_eq_abs,
              abs_neg, abs_of_pos hη_pos]
            exact half_lt_self hδ_pos
          · simp [Pi.single_eq_of_ne hki, hδ_pos]
        exact hball hm
      choose vp hvpK hvp_eq using hpos_mem
      choose vn hvnK hvn_eq using hneg_mem
      let B_pt : U → ℝ := fun v ↦ max (J' (v - u))
        (max (∑ j : Fin r, max (G_ineq j u + G_ineq' j (v - u)) 0)
          (‖G_path u + G_path' (v - u)‖))
      let M : ℝ := 1 + max (B_pt u) (∑ i : Fin m, (max (B_pt (vp i)) 0 + max (B_pt (vn i)) 0))
      have hB_le_M : ∀ v, v = u ∨ (∃ i, v = vp i) ∨ (∃ i, v = vn i) → B_pt v ≤ M - 1 := by
        rintro v (hv | ⟨i, rfl⟩ | ⟨i, rfl⟩)
        · rw [hv]; dsimp only [M]; linarith [le_max_left (B_pt u)
            (∑ i : Fin m, (max (B_pt (vp i)) 0 + max (B_pt (vn i)) 0))]
        · have hle := Finset.single_le_sum (f := fun k ↦ max (B_pt (vp k)) 0 + max (B_pt (vn k)) 0)
            (fun k _ ↦ by positivity) (Finset.mem_univ i)
          dsimp only [M]
          linarith [le_max_right (B_pt u)
            (∑ k : Fin m, (max (B_pt (vp k)) 0 + max (B_pt (vn k)) 0)),
            le_max_left (B_pt (vp i)) 0, le_max_right (B_pt (vn i)) 0]
        · have hle := Finset.single_le_sum (f := fun k ↦ max (B_pt (vp k)) 0 + max (B_pt (vn k)) 0)
            (fun k _ ↦ by positivity) (Finset.mem_univ i)
          dsimp only [M]
          linarith [le_max_right (B_pt u)
            (∑ k : Fin m, (max (B_pt (vp k)) 0 + max (B_pt (vn k)) 0)),
            le_max_left (B_pt (vp i)) 0, le_max_left (B_pt (vn i)) 0,
            le_max_right (B_pt (vp i)) 0]
      let ε_e : ℝ := η / ((m : ℝ) + 1)
      have hε_pos : 0 < ε_e := by positivity
      let U_open : Set Y := {z | M < z.1 ∧ (∀ j, M < z.2.1 j) ∧
        (∀ x, M < z.2.2.1 x) ∧ z.2.2.2 ∈ Metric.ball 0 ε_e}
      have hU_open : IsOpen U_open := by
        have h1 : IsOpen {z : Y | M < z.1} := isOpen_lt continuous_const continuous_fst
        have h2 : IsOpen {z : Y | ∀ j : Fin r, M < z.2.1 j} := by
          have hc : ∀ j : Fin r, Continuous (fun z : Y ↦ z.2.1 j) := fun j ↦
            (continuous_apply j).comp (continuous_fst.comp continuous_snd)
          have h := isOpen_iInter_of_finite fun j ↦
            isOpen_lt (continuous_const (y := M)) (hc j)
          convert h using 1
          ext z; simp
        have h3 : IsOpen {z : Y | ∀ x : X, M < z.2.2.1 x} := by
          rw [isOpen_iff_forall_mem_open]
          intro z hz
          have hgap : ∃ γ > 0, ∀ x : X, M + γ < z.2.2.1 x := by
            rcases (show Nonempty X ∨ IsEmpty X by tauto) with hne | hempty
            · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
                z.2.2.1.continuous.continuousOn
              exact ⟨(z.2.2.1 x₀ - M) / 2, by linarith [hz x₀], fun x ↦ by
                have := hx₀ (mem_univ x); dsimp at this; linarith [hz x₀]⟩
            · exact ⟨1, one_pos, fun x ↦ (hempty.false x).elim⟩
          obtain ⟨γ, hγ_pos, hγ⟩ := hgap
          refine ⟨{w : Y | ‖w.2.2.1 - z.2.2.1‖ < γ}, fun w hw x ↦ ?_,
            isOpen_lt (continuous_norm.comp
              ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const))
              continuous_const, by simp [hγ_pos]⟩
          have hd := (BoundedContinuousFunction.norm_coe_le_norm (w.2.2.1 - z.2.2.1) x).trans_lt hw
          simp only [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] at hd
          linarith [(abs_lt.mp hd).1, hγ x]
        have h4 : IsOpen {z : Y | z.2.2.2 ∈ Metric.ball 0 ε_e} :=
          isOpen_ball.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
        exact h1.inter (h2.inter (h3.inter h4))
      have hU_sub : U_open ⊆ C := by
        rintro ⟨α, c, g, e⟩ ⟨hα, hc, hg, he⟩
        have he_l1 : ∑ i : Fin m, |e i| / η ≤ 1 := by
          have hb : ∀ i : Fin m, |e i| < ε_e := fun i ↦ by
            have := (Metric.mem_ball.mp he)
            rw [dist_zero_right, pi_norm_lt_iff hε_pos] at this
            simpa only [Real.norm_eq_abs] using this i
          calc ∑ i : Fin m, |e i| / η
              ≤ ∑ _i : Fin m, ε_e / η := Finset.sum_le_sum fun i _ ↦
                  div_le_div_of_nonneg_right (hb i).le hη_pos.le
            _ = (m : ℝ) * (ε_e / η) := by simp
            _ = (m : ℝ) / ((m : ℝ) + 1) := by
                  dsimp only [ε_e]; field_simp [hη_pos.ne']
            _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        -- Construct convex combination `v` from `u` and `{vp i, vn i}` matching `e`.
        let wp : Fin m → ℝ := fun i ↦ max (e i) 0 / η
        let wn : Fin m → ℝ := fun i ↦ max (-e i) 0 / η
        have hwp_nn : ∀ i, 0 ≤ wp i := fun i ↦ div_nonneg (le_max_right _ _) hη_pos.le
        have hwn_nn : ∀ i, 0 ≤ wn i := fun i ↦ div_nonneg (le_max_right _ _) hη_pos.le
        have hsum_abs : ∀ i, wp i + wn i = |e i| / η := fun i ↦ by
          dsimp only [wp, wn]; rw [← add_div]; congr 1
          by_cases hi : 0 ≤ e i
          · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi, add_zero]
          · rw [max_eq_right (by linarith), max_eq_left (by linarith),
              abs_of_neg (lt_of_not_ge hi), zero_add]
        have hdiff_i : ∀ i, wp i - wn i = e i / η := fun i ↦ by
          dsimp only [wp, wn]; rw [← sub_div]; congr 1
          by_cases hi : 0 ≤ e i
          · rw [max_eq_left hi, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, neg_neg]
        let w0 : ℝ := 1 - ∑ i : Fin m, (wp i + wn i)
        have hw0_nn : 0 ≤ w0 := by
          dsimp only [w0]
          have : ∑ i : Fin m, (wp i + wn i) = ∑ i : Fin m, |e i| / η :=
            Finset.sum_congr rfl fun i _ ↦ hsum_abs i
          linarith
        let v : U := w0 • u + ∑ i : Fin m, (wp i • vp i + wn i • vn i)
        have hv_K : v ∈ K := by
          let ι := Unit ⊕ (Fin m ⊕ Fin m)
          let w : ι → ℝ := Sum.elim (fun _ ↦ w0) (Sum.elim wp wn)
          let p : ι → U := Sum.elim (fun _ ↦ u) (Sum.elim vp vn)
          have hw_sum : ∑ idx : ι, w idx = 1 := by
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp only [Finset.univ_unique, Finset.sum_singleton, w, Sum.elim_inl, Sum.elim_inr,
              w0, Finset.sum_add_distrib]
            ring
          have hmem := hK_conv.sum_mem (t := Finset.univ) (w := w) (z := p)
            (fun idx _ ↦ by
              rcases idx with ⟨⟩ | (i | i)
              · exact hw0_nn
              · exact hwp_nn i
              · exact hwn_nn i)
            hw_sum
            (fun idx _ ↦ by
              rcases idx with ⟨⟩ | (i | i)
              · exact hu
              · exact hvpK i
              · exact hvnK i)
          have heq_v : ∑ idx : ι, w idx • p idx = v := by
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp [v, w, p, Finset.sum_add_distrib]
          rwa [heq_v] at hmem
        have hv_sub : v - u =
            w0 • (u - u) + ∑ i : Fin m, (wp i • (vp i - u) + wn i • (vn i - u)) := by
          have hwsum : w0 + ∑ i : Fin m, (wp i + wn i) = 1 := by dsimp only [w0]; ring
          have hu_sum : (∑ i : Fin m, (wp i + wn i)) • u =
              ∑ i : Fin m, (wp i • u + wn i • u) := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun i _ ↦ add_smul _ _ _
          have hrhs_eq : ∑ i : Fin m, (wp i • (vp i - u) + wn i • (vn i - u)) =
              (∑ i : Fin m, (wp i • vp i + wn i • vn i)) -
                ∑ i : Fin m, (wp i • u + wn i • u) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_sub, smul_sub]; abel
          simp only [sub_self, smul_zero, zero_add, hrhs_eq]
          dsimp only [v]
          calc (w0 • u + ∑ i : Fin m, (wp i • vp i + wn i • vn i)) - u
              = (w0 • u + ∑ i : Fin m, (wp i • vp i + wn i • vn i)) -
                  (w0 + ∑ i : Fin m, (wp i + wn i)) • u := by rw [hwsum, one_smul]
            _ = _ := by rw [add_smul, hu_sum]; abel
        have hlin_real : ∀ (L : U →L[ℝ] ℝ) (f0 : ℝ),
            (∀ q, q = u ∨ (∃ i, q = vp i) ∨ (∃ i, q = vn i) → f0 + L (q - u) ≤ M - 1) →
            f0 + L (v - u) ≤ M - 1 := fun L f0 hbd_each ↦ by
          have hw_sum : w0 + ∑ i : Fin m, (wp i + wn i) = 1 := by dsimp only [w0]; ring
          have hrep : f0 + L (v - u) = w0 * (f0 + L (u - u)) +
              ∑ i : Fin m, (wp i * (f0 + L (vp i - u)) + wn i * (f0 + L (vn i - u))) := by
            rw [hv_sub, map_add, map_sum]
            simp only [map_add, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib]
            have h1 : w0 * f0 + (∑ i : Fin m, wp i * f0 + ∑ i : Fin m, wn i * f0) = f0 := by
              rw [← Finset.sum_add_distrib (f := fun i ↦ wp i * f0) (g := fun i ↦ wn i * f0)]
              have : ∑ i : Fin m, (wp i * f0 + wn i * f0) = (∑ i : Fin m, (wp i + wn i)) * f0 := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm
              rw [this, ← add_mul, hw_sum, one_mul]
            linarith
          rw [hrep]
          have h0_le : w0 * (f0 + L (u - u)) ≤ w0 * (M - 1) :=
            mul_le_mul_of_nonneg_left (hbd_each u (Or.inl rfl)) hw0_nn
          have hs_le : ∑ i : Fin m, (wp i * (f0 + L (vp i - u)) + wn i * (f0 + L (vn i - u))) ≤
              ∑ i : Fin m, (wp i + wn i) * (M - 1) :=
            Finset.sum_le_sum fun i _ ↦ by
              have h1 := mul_le_mul_of_nonneg_left
                (hbd_each (vp i) (Or.inr (Or.inl ⟨i, rfl⟩))) (hwp_nn i)
              have h2 := mul_le_mul_of_nonneg_left
                (hbd_each (vn i) (Or.inr (Or.inr ⟨i, rfl⟩))) (hwn_nn i)
              linarith
          calc w0 * (f0 + L (u - u)) +
                  ∑ i : Fin m, (wp i * (f0 + L (vp i - u)) + wn i * (f0 + L (vn i - u)))
              ≤ w0 * (M - 1) + ∑ i : Fin m, (wp i + wn i) * (M - 1) := add_le_add h0_le hs_le
            _ = (w0 + ∑ i : Fin m, (wp i + wn i)) * (M - 1) := by rw [← Finset.sum_mul, ← add_mul]
            _ = M - 1 := by rw [hw_sum, one_mul]
        refine ⟨v, hv_K, ?_, ?_, ?_, ?_⟩
        · have hJ_le := hlin_real J' 0 fun q hq ↦ by
            rw [zero_add]; exact (le_max_left _ _).trans (hB_le_M q hq)
          rw [zero_add] at hJ_le
          linarith [show M < α from hα]
        · intro j
          have hGi_le := hlin_real (G_ineq' j) (G_ineq j u) fun q hq ↦ by
            have h1 : G_ineq j u + G_ineq' j (q - u) ≤ max (G_ineq j u + G_ineq' j (q - u)) 0 :=
              le_max_left _ _
            have h2 := Finset.single_le_sum (f := fun k ↦ max (G_ineq k u + G_ineq' k (q - u)) 0)
              (fun k _ ↦ le_max_right _ _) (Finset.mem_univ j)
            exact h1.trans (h2.trans ((le_max_left _ _).trans
              ((le_max_right _ _).trans (hB_le_M q hq))))
          linarith [show M < c j from hc j]
        · intro x
          have hw_sum : w0 + ∑ i : Fin m, (wp i + wn i) = 1 := by dsimp only [w0]; ring
          have hrep_p : G_path u + G_path' (v - u) = w0 • (G_path u + G_path' (u - u)) +
              ∑ i : Fin m, (wp i • (G_path u + G_path' (vp i - u)) +
                wn i • (G_path u + G_path' (vn i - u))) := by
            rw [hv_sub, map_add, map_sum]
            simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib]
            have h1 : w0 • G_path u +
                (∑ i : Fin m, wp i • G_path u + ∑ i : Fin m, wn i • G_path u) = G_path u := by
              rw [← Finset.sum_add_distrib (f := fun i ↦ wp i • G_path u)
                (g := fun i ↦ wn i • G_path u)]
              have : ∑ i : Fin m, (wp i • G_path u + wn i • G_path u) =
                  (∑ i : Fin m, (wp i + wn i)) • G_path u := by
                rw [Finset.sum_smul]
                exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
              rw [this, ← add_smul, hw_sum, one_smul]
            ext x
            have h1x := congrFun (congrArg DFunLike.coe h1) x
            simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
              BoundedContinuousFunction.coe_sum, Finset.sum_apply, smul_eq_mul] at h1x ⊢
            linarith [h1x]
          have hnorm : ‖G_path u + G_path' (v - u)‖ ≤ M - 1 := by
            rw [hrep_p]
            have hbd_q : ∀ q, q = u ∨ (∃ i, q = vp i) ∨ (∃ i, q = vn i) →
                ‖G_path u + G_path' (q - u)‖ ≤ M - 1 := fun q hq ↦
              (le_max_right _ _).trans ((le_max_right _ _).trans (hB_le_M q hq))
            calc ‖w0 • (G_path u + G_path' (u - u)) +
                    ∑ i : Fin m, (wp i • (G_path u + G_path' (vp i - u)) +
                      wn i • (G_path u + G_path' (vn i - u)))‖
                ≤ ‖w0 • (G_path u + G_path' (u - u))‖ +
                    ∑ i : Fin m, ‖wp i • (G_path u + G_path' (vp i - u)) +
                      wn i • (G_path u + G_path' (vn i - u))‖ :=
                    (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
              _ ≤ w0 * (M - 1) + ∑ i : Fin m, (wp i + wn i) * (M - 1) := by
                  refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
                  · rw [norm_smul, Real.norm_of_nonneg hw0_nn]
                    exact mul_le_mul_of_nonneg_left (hbd_q u (Or.inl rfl)) hw0_nn
                  · calc ‖wp i • (G_path u + G_path' (vp i - u)) +
                            wn i • (G_path u + G_path' (vn i - u))‖
                        ≤ ‖wp i • (G_path u + G_path' (vp i - u))‖ +
                            ‖wn i • (G_path u + G_path' (vn i - u))‖ := norm_add_le _ _
                      _ = wp i * ‖G_path u + G_path' (vp i - u)‖ +
                            wn i * ‖G_path u + G_path' (vn i - u)‖ := by
                          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hwp_nn i),
                            Real.norm_of_nonneg (hwn_nn i)]
                      _ ≤ wp i * (M - 1) + wn i * (M - 1) :=
                          add_le_add
                            (mul_le_mul_of_nonneg_left
                              (hbd_q (vp i) (Or.inr (Or.inl ⟨i, rfl⟩))) (hwp_nn i))
                            (mul_le_mul_of_nonneg_left
                              (hbd_q (vn i) (Or.inr (Or.inr ⟨i, rfl⟩))) (hwn_nn i))
                      _ = (wp i + wn i) * (M - 1) := by ring
              _ = (w0 + ∑ i : Fin m, (wp i + wn i)) * (M - 1) := by
                  rw [← Finset.sum_mul, ← add_mul]
              _ = M - 1 := by rw [hw_sum, one_mul]
          have hx := BoundedContinuousFunction.norm_coe_le_norm (G_path u + G_path' (v - u)) x
          have hval : G_path u x + G_path' (v - u) x ≤ ‖G_path u + G_path' (v - u)‖ :=
            (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hx)
          linarith [show M < g x from hg x]
        · intro i
          rw [hv_sub, map_add, map_sum]
          simp only [sub_self, map_zero, smul_zero, zero_add, map_add, map_smul, smul_eq_mul]
          have hterm : ∀ k : Fin m,
              wp k * G_eq' i (vp k - u) + wn k * G_eq' i (vn k - u) =
                (wp k - wn k) * (η * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) i) := fun k ↦ by
            have hpk : G_eq' i (vp k - u) = η * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) i := by
              have := congrFun (hvp_eq k) i
              simpa only [Pi.smul_apply, smul_eq_mul] using this
            have hnk : G_eq' i (vn k - u) = (-η) * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) i := by
              have := congrFun (hvn_eq k) i
              simpa only [Pi.smul_apply, smul_eq_mul] using this
            rw [hpk, hnk]; ring
          simp only [hterm, hdiff_i]
          calc ∑ k : Fin m, (e k / η) * (η * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) i)
              = ∑ k : Fin m, e k * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) i := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hη_pos.ne']
            _ = e i := by simp [Pi.single_apply]
      have hz0_in : ((M + 1 : ℝ), (fun _ : Fin r ↦ M + 1),
          BoundedContinuousFunction.const X (M + 1), (0 : Fin m → ℝ)) ∈ U_open := by
        refine ⟨by change M < M + 1; linarith, fun _ ↦ by change M < M + 1; linarith,
          fun _ ↦ by change M < M + 1; linarith, ?_⟩
        simp [Metric.mem_ball, hε_pos]
      exact ⟨_, interior_maximal hU_sub hU_open hz0_in⟩
    have h0_not_intC : (0 : Y) ∉ interior C := fun h ↦ h0_not_C (interior_subset h)
    obtain ⟨L, hL_sep⟩ :=
      geometric_hahn_banach_point_open hC_conv.interior isOpen_interior h0_not_intC
    rw [map_zero] at hL_sep
    have hL_ge : ∀ z ∈ C, 0 ≤ L z := fun z hz ↦ by
      obtain ⟨z₀, hz₀⟩ := hint_ne
      have htend : Tendsto (fun t : ℝ ↦ L ((1 - t) • z + t • z₀)) (𝓝[>] 0) (𝓝 (L z)) := by
        have hc : Continuous (fun t : ℝ ↦ L ((1 - t) • z + t • z₀)) :=
          L.continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem := hC_conv.combo_self_interior_subset_interior (a := 1 - t) (b := t)
        (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
        ⟨(1 - t) • z, Set.smul_mem_smul_set hz, t • z₀, Set.smul_mem_smul_set hz₀, rfl⟩
      exact (hL_sep _ hmem).le
    -- Decompose `L(α, c, g, e) = lam * α + ∑ j, ν_ineq j * c j + Λ g + ∑ i, ν_eq i * e i`.
    let lam : ℝ := L (1, 0, 0, 0)
    let ν_ineq : Fin r → ℝ := fun j ↦ L (0, Pi.single j 1, 0, 0)
    let Λ : (X →ᵇ ℝ) →L[ℝ] ℝ :=
      { toFun := fun g ↦ L (0, 0, g, 0)
        map_add' := fun g₁ g₂ ↦ by
          have : ((0 : ℝ), (0 : Fin r → ℝ), g₁ + g₂, (0 : Fin m → ℝ)) =
              (0, 0, g₁, 0) + (0, 0, g₂, 0) := by
            apply Prod.ext <;> [simp; (apply Prod.ext <;> [simp; (apply Prod.ext <;> simp)])]
          rw [this, L.map_add]
        map_smul' := fun t g ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          have : ((0 : ℝ), (0 : Fin r → ℝ), t • g, (0 : Fin m → ℝ)) =
              t • ((0 : ℝ), (0 : Fin r → ℝ), g, (0 : Fin m → ℝ)) := by
            apply Prod.ext <;> [simp; (apply Prod.ext <;> [simp; (apply Prod.ext <;> simp)])]
          rw [this, L.map_smul, smul_eq_mul]
        cont := L.continuous.comp (continuous_const.prodMk
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))) }
    let ν_eq : Fin m → ℝ := fun i ↦ L (0, 0, 0, Pi.single i 1)
    have hL_decomp : ∀ (α : ℝ) (c : Fin r → ℝ) (g : X →ᵇ ℝ) (e : Fin m → ℝ),
        L (α, c, g, e) = lam * α + ∑ j, ν_ineq j * c j + Λ g + ∑ i, ν_eq i * e i := by
      intro α c g e
      have hsplit : (α, c, g, e) = α • (1, 0, 0, 0) +
          ∑ j : Fin r, c j • (0, Pi.single j (1 : ℝ), 0, 0) +
          (0, 0, g, 0) + ∑ i : Fin m, e i • (0, 0, 0, Pi.single i (1 : ℝ)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · apply Prod.ext
          · ext j; simp [Prod.snd_sum, Prod.fst_sum, Pi.single_apply]
          · apply Prod.ext
            · simp [Prod.snd_sum, Prod.fst_sum]
            · ext i; simp [Prod.snd_sum, Pi.single_apply]
      rw [hsplit, map_add, map_add, map_add, map_smul, map_sum, map_sum]
      simp only [smul_eq_mul, map_smul, lam, ν_ineq, ν_eq, Λ, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      · congr 1
        · congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hlam_nn' : 0 ≤ lam := by
      by_contra hneg; push Not at hneg
      let K0 : ℝ := ∑ j, ν_ineq j + Λ (BoundedContinuousFunction.const X 1)
      let t : ℝ := max 1 ((|K0| + 1) / (-lam))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hge := hL_ge (t, fun _ ↦ 1, BoundedContinuousFunction.const X 1, 0)
        ⟨u, hu, by simp [ht_pos], fun j ↦ by simp; linarith [hG_ineq_feas j],
          fun x ↦ by simp; linarith [hG_path_feas x], fun _ ↦ by simp⟩
      rw [hL_decomp] at hge
      simp only [mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hge
      have hmul : |K0| + 1 ≤ t * (-lam) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((|K0| + 1) / (-lam)))
          (neg_pos.mpr hneg).le
        rwa [div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'] at this
      linarith [le_abs_self K0]
    have hν_ineq_nn : ∀ j : Fin r, 0 ≤ ν_ineq j := fun j ↦ by
      by_contra hneg; push Not at hneg
      let K0 : ℝ := lam * 1 + ∑ k, ν_ineq k + Λ (BoundedContinuousFunction.const X 1)
      let t : ℝ := max 1 ((|K0| + 1) / (-ν_ineq j))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let c : Fin r → ℝ := (fun _ ↦ 1) + t • Pi.single j 1
      have hge := hL_ge (1, c, BoundedContinuousFunction.const X 1, 0)
        ⟨u, hu, by simp, fun k ↦ by
          simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_self, map_zero, add_zero]
          have hnn : 0 ≤ t * Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) k := by
            by_cases hkj : k = j
            · subst hkj; simp [ht_pos.le]
            · simp [Pi.single_eq_of_ne hkj]
          linarith [hG_ineq_feas k],
          fun x ↦ by simp; linarith [hG_path_feas x], fun _ ↦ by simp⟩
      rw [hL_decomp] at hge
      have hcsum : ∑ k, ν_ineq k * c k = ∑ k, ν_ineq k + t * ν_ineq j := by
        simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_one,
          Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, mul_one, mul_comm]
        · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hcsum] at hge
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hge
      have hmul : |K0| + 1 ≤ t * (-ν_ineq j) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((|K0| + 1) / (-ν_ineq j)))
          (neg_pos.mpr hneg).le
        rwa [div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'] at this
      linarith [le_abs_self K0]
    have hΛ_nn : ∀ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ Λ g := fun g hg ↦ by
      by_contra hneg; push Not at hneg
      let K0 : ℝ := lam * 1 + ∑ k, ν_ineq k + Λ (BoundedContinuousFunction.const X 1)
      let t : ℝ := max 1 ((|K0| + 1) / (-Λ g))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hge := hL_ge (1, fun _ ↦ 1, BoundedContinuousFunction.const X 1 + t • g, 0)
        ⟨u, hu, by simp, fun j ↦ by simp; linarith [hG_ineq_feas j], fun x ↦ by
          simp only [sub_self, map_zero, BoundedContinuousFunction.add_apply,
            BoundedContinuousFunction.const_apply, BoundedContinuousFunction.smul_apply,
            smul_eq_mul, BoundedContinuousFunction.coe_zero, Pi.zero_apply, add_zero]
          linarith [hG_path_feas x, mul_nonneg ht_pos.le (hg x)], fun _ ↦ by simp⟩
      rw [hL_decomp, map_add, map_smul, smul_eq_mul] at hge
      simp only [mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hge
      have hmul : |K0| + 1 ≤ t * (-Λ g) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((|K0| + 1) / (-Λ g)))
          (neg_pos.mpr hneg).le
        rwa [div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'] at this
      linarith [le_abs_self K0]
    obtain ⟨μ, hμ_reg, hμ_fin, hμ_int⟩ := exists_regular_measure_of_nonneg_clm Λ hΛ_nn
    -- Master inequality from `hL_ge` as `ε → 0⁺`.
    have hmaster : ∀ v ∈ K, 0 ≤ lam * J' (v - u) + ∑ i, ν_eq i * G_eq' i (v - u) +
        ∑ j, ν_ineq j * (G_ineq j u + G_ineq' j (v - u)) +
        ∫ x, (G_path u x + G_path' (v - u) x) ∂μ := fun v hv ↦ by
      have hconst_smul : ∀ ε : ℝ, BoundedContinuousFunction.const X ε =
          ε • BoundedContinuousFunction.const X (1 : ℝ) := fun ε ↦ by ext x; simp
      have htend : Tendsto (fun ε : ℝ ↦
          lam * (J' (v - u) + ε) +
          ∑ j, ν_ineq j * (G_ineq j u + G_ineq' j (v - u) + ε) +
          (Λ (G_path u + G_path' (v - u)) + ε * Λ (BoundedContinuousFunction.const X 1)) +
          ∑ i, ν_eq i * G_eq' i (v - u))
          (𝓝[>] 0) (𝓝 (lam * J' (v - u) +
            ∑ j, ν_ineq j * (G_ineq j u + G_ineq' j (v - u)) +
            Λ (G_path u + G_path' (v - u)) +
            ∑ i, ν_eq i * G_eq' i (v - u))) := by
        have hc : Continuous (fun ε : ℝ ↦
            lam * (J' (v - u) + ε) +
            ∑ j, ν_ineq j * (G_ineq j u + G_ineq' j (v - u) + ε) +
            (Λ (G_path u + G_path' (v - u)) + ε * Λ (BoundedContinuousFunction.const X 1)) +
            ∑ i, ν_eq i * G_eq' i (v - u)) :=
          (((continuous_const.mul (continuous_const.add continuous_id)).add
            (continuous_finsetSum _ fun j _ ↦
              continuous_const.mul (continuous_const.add continuous_id))).add
            (continuous_const.add (continuous_id.mul continuous_const))).add continuous_const
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
      have hge := ge_of_tendsto htend (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := hε
        have := hL_ge (J' (v - u) + ε, fun j ↦ G_ineq j u + G_ineq' j (v - u) + ε,
          G_path u + G_path' (v - u) + BoundedContinuousFunction.const X ε,
          fun i ↦ G_eq' i (v - u))
          ⟨v, hv, by dsimp; linarith, fun j ↦ by dsimp; linarith, fun x ↦ by
            dsimp; simp only [BoundedContinuousFunction.const_apply]; linarith, fun _ ↦ rfl⟩
        rw [hL_decomp, map_add, hconst_smul ε, map_smul, smul_eq_mul] at this
        exact this)
      have hμ_eq : Λ (G_path u + G_path' (v - u)) =
          ∫ x, (G_path u x + G_path' (v - u) x) ∂μ := (hμ_int _).symm
      rw [hμ_eq] at hge
      linarith
    have hcomp_sum : ∑ j, ν_ineq j * G_ineq j u + ∫ x, G_path u x ∂μ = 0 := by
      have hm := hmaster u hu
      simp only [sub_self, map_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at hm
      have hGp0 : ∫ x, ((G_path u) x + (0 : X →ᵇ ℝ) x) ∂μ = ∫ x, G_path u x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
      rw [hGp0] at hm
      have hle1 : ∑ j, ν_ineq j * G_ineq j u ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hν_ineq_nn j) (hG_ineq_feas j)
      have hle2 : ∫ x, G_path u x ∂μ ≤ 0 := integral_nonpos hG_path_feas
      linarith
    have hcomp_ineq : ∀ j, ν_ineq j * G_ineq j u = 0 := fun j ↦ by
      have hle1 : ∑ k, ν_ineq k * G_ineq k u ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hν_ineq_nn k) (hG_ineq_feas k)
      have hle2 : ∫ x, G_path u x ∂μ ≤ 0 := integral_nonpos hG_path_feas
      have hsum0 : ∑ k, ν_ineq k * G_ineq k u = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hν_ineq_nn k) (hG_ineq_feas k)).mp hsum0 j
        (Finset.mem_univ j)
    have hcomp_path : ∫ x, G_path u x ∂μ = 0 := by
      have : ∑ j, ν_ineq j * G_ineq j u = 0 := Finset.sum_eq_zero fun j _ ↦ hcomp_ineq j
      linarith
    have hsupp : μ {x | G_path u x < 0} = 0 := by
      have hint : Integrable (fun x ↦ -G_path u x) μ :=
        (G_path u).continuous.neg.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hae : (fun x ↦ -G_path u x) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ neg_nonneg.mpr (hG_path_feas x)) hint).mp
          (by rw [integral_neg, hcomp_path, neg_zero])
      exact measure_mono_null (fun x hx ↦ by
        simp only [Pi.zero_apply, neg_eq_zero]; exact ne_of_lt hx) hae
    have hnontriv : lam ≠ 0 ∨ (∃ i, ν_eq i ≠ 0) ∨ (∃ j, ν_ineq j ≠ 0) ∨ μ ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨hlam0, hνeq0, hνin0, hμ0⟩ := hall
      obtain ⟨z₀, hz₀⟩ := hint_ne
      have hpos : 0 < L z₀ := hL_sep z₀ hz₀
      have hzero : L z₀ = 0 := by
        rcases z₀ with ⟨α, c, g, e⟩
        rw [hL_decomp, hlam0, zero_mul, zero_add]
        have hΛ0 : Λ g = 0 := by rw [← hμ_int g, hμ0, integral_zero_measure]
        simp [hνin0, hνeq0, hΛ0]
      linarith
    refine ⟨lam, ν_eq, ν_ineq, μ, hlam_nn', hν_ineq_nn, hcomp_ineq, hμ_reg, hμ_fin,
      hcomp_path, hsupp, hnontriv, fun v hv ↦ ?_⟩
    have hm := hmaster v hv
    have hi_add : ∑ j, ν_ineq j * (G_ineq j u + G_ineq' j (v - u)) =
        ∑ j, ν_ineq j * G_ineq' j (v - u) := by
      simp only [mul_add, hcomp_ineq, zero_add]
    have hp_add : ∫ x, (G_path u x + G_path' (v - u) x) ∂μ =
        ∫ x, G_path' (v - u) x ∂μ := by
      rw [integral_add
        ((G_path u).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((G_path' (v - u)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), hcomp_path, zero_add]
    linarith
  · -- Abnormal equality case: `0 ∉ interior E_K`.
    obtain ⟨ν_eq, hν_ne, hν_ge⟩ := exists_nonzero_sep_of_zero_not_mem_interior hE_conv h0_E h0_int
    refine ⟨0, ν_eq, fun _ ↦ 0, 0, le_rfl, fun _ ↦ le_rfl, fun _ ↦ by simp,
      Measure.Regular.zero, inferInstance, by simp, by simp, Or.inr (Or.inl hν_ne), fun v hv ↦ ?_⟩
    simpa only [zero_mul, zero_add, Finset.sum_const_zero, add_zero, integral_zero_measure] using
      hν_ge (fun i ↦ G_eq' i (v - u)) ⟨v, hv, rfl⟩

/-- **13.15 Abstract Banach-space Slater Riesz–Markov Lagrange multiplier theorem**
(`[clarke1990]`).
Corollary of `exists_radon_multiplier_fritz_john` (`m = 0, r = 0`): under Slater's condition
`∃ v₀ ∈ K, ∀ x, G v₀ x < 0` and pointwise convexity of `G`, the multiplier is normal (`λ₀ > 0`)
and rescales to `λ₀ = 1`. -/
@[main_result, folklore]
theorem exists_radon_multiplier_slater
    {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {K : Set U} (hK : Convex ℝ K)
    {J : U → ℝ} {G : U → (X →ᵇ ℝ)} (hG_conv : ∀ x : X, ConvexOn ℝ K (fun u ↦ G u x))
    {u : U} {J' : StrongDual ℝ U} {G' : U →L[ℝ] (X →ᵇ ℝ)}
    (hJ_fderiv : HasFDerivAt J J' u) (hG_fderiv : HasFDerivAt G G' u)
    (hu : u ∈ K) (hfeas : ∀ x, G u x ≤ 0)
    (hmin : IsMinOn J {v ∈ K | ∀ x, G v x ≤ 0} u)
    (hslater : ∃ v₀ ∈ K, ∀ x, G v₀ x < 0) :
    ∃ μ : Measure X, μ.Regular ∧ IsFiniteMeasure μ ∧
      (∫ x, G u x ∂μ = 0) ∧ μ {x | G u x < 0} = 0 ∧
      ∀ v ∈ K, 0 ≤ J' (v - u) + ∫ x, (G' (v - u)) x ∂μ := by
  obtain ⟨lam, _, _, μ, hlam_nn, _, _, hμ_reg, hμ_fin, hcomp, hsupp, hnontriv, hkkt⟩ :=
    exists_radon_multiplier_fritz_john (m := 0) (r := 0) K hK J Fin.elim0 Fin.elim0 G hu
      (fun i ↦ i.elim0) (fun j ↦ j.elim0) hfeas
      (fun v hv _ _ hGp ↦ hmin ⟨hv, hGp⟩)
      J' hJ_fderiv Fin.elim0 (fun i ↦ i.elim0) Fin.elim0 (fun j ↦ j.elim0) G' hG_fderiv
  obtain ⟨v₀, hv₀K, hv₀_sl⟩ := hslater
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_nn fun h0 ↦ ?_
    symm at h0
    have hμ_ne : μ ≠ 0 := by
      rcases hnontriv with h1 | ⟨i, _⟩ | ⟨j, _⟩ | h4
      · exact absurd h0 h1
      · exact i.elim0
      · exact j.elim0
      · exact h4
    have hder : ∀ x : X, G u x + G' (v₀ - u) x < 0 := fun x ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ u + s • (v₀ - u)) (v₀ - u) 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v₀ - u)).const_add u
      have hgd : HasDerivAt (fun s : ℝ ↦ G (u + s • (v₀ - u)) x) (G' (v₀ - u) x) 0 := by
        have hcomp := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp
          (u + (0 : ℝ) • (v₀ - u))
          (by simpa only [zero_smul, add_zero] using hG_fderiv)
        exact hcomp.comp_hasDerivAt 0 hline
      have hlim : Tendsto (fun s : ℝ ↦ (G (u + s • (v₀ - u)) x - G u x) / s) (𝓝[>] 0)
          (𝓝 (G' (v₀ - u) x)) :=
        hgd.tendsto_slope_zero_right.congr fun s ↦ by
          simp only [smul_eq_mul, zero_add, zero_smul, add_zero, inv_mul_eq_div]
      have hsec : ∀ s ∈ Ioo (0 : ℝ) 1,
          (G (u + s • (v₀ - u)) x - G u x) / s ≤ G v₀ x - G u x := fun s hs ↦ by
        have hc := (hG_conv x).2 hu hv₀K (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
        have heq : (1 - s) • u + s • v₀ = u + s • (v₀ - u) := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq, smul_eq_mul, smul_eq_mul] at hc
        exact (div_le_iff₀ hs.1).mpr (by linarith)
      have hev_sec : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          (G (u + s • (v₀ - u)) x - G u x) / s ≤ G v₀ x - G u x :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hsec
      linarith [le_of_tendsto hlim hev_sec, hv₀_sl x]
    have hk := hkkt v₀ hv₀K
    simp only [h0, zero_mul, zero_add, Fin.sum_univ_zero, add_zero] at hk
    have hGu_i : Integrable (fun x ↦ G u x) μ :=
      (G u).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hG'_i : Integrable (fun x ↦ G' (v₀ - u) x) μ :=
      (G' (v₀ - u)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_nn : 0 ≤ ∫ x, (G u x + G' (v₀ - u) x) ∂μ := by
      rw [integral_add hGu_i hG'_i, hcomp, zero_add]; exact hk
    have hneg_ae : (fun x ↦ -(G u x + G' (v₀ - u) x)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ neg_nonneg.mpr (hder x).le)
        (hGu_i.add hG'_i).neg).mp (by
          rw [integral_neg]
          have : ∫ x, (G u x + G' (v₀ - u) x) ∂μ ≤ 0 := integral_nonpos fun x ↦ (hder x).le
          linarith)
    have huniv : μ univ = 0 := by
      refine measure_mono_null (fun x _ ↦ ?_) hneg_ae
      simp only [Pi.zero_apply, neg_eq_zero]; exact (hder x).ne
    exact hμ_ne (Measure.measure_univ_eq_zero.mp huniv)
  have : IsFiniteMeasure (ENNReal.ofReal lam⁻¹ • μ) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩
  refine ⟨ENNReal.ofReal lam⁻¹ • μ, hμ_reg.smul ENNReal.ofReal_ne_top, inferInstance,
    ?_, ?_, fun v hv ↦ ?_⟩
  · simp [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hlam_pos.le), hcomp]
  · simp [Measure.smul_apply, hsupp]
  · have hk := hkkt v hv
    simp only [Fin.sum_univ_zero, add_zero] at hk
    have hdiv := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hlam_pos.le)
    rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul] at hdiv
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hlam_pos.le), smul_eq_mul]
    exact hdiv

end OptimizationDynamics.OptimalControl
