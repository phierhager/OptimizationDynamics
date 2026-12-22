/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Infinite-Dimensional Optimal Control Existence (`13.11`)

Complements the finite-dimensional Filippov–Cesari existence theorem
(`FilippovCesari.lean`) and Young-measure relaxed existence (`Relaxed.lean`) with
**infinite-dimensional** reflexive Banach and Hilbert `L²` optimal control existence
theorems via the Tonelli–Weierstrass direct method and weak compactness
(`NormedSpace.IsReflexive.isCompact_toWeakSpace_image`, `Convex.isClosed_toWeakSpace_image`):

1. `exists_min_of_convex_coercive_reflexive`: any proper closed convex coercive functional
   on a nonempty closed convex subset `K` of an arbitrary (even non-separable) real reflexive
   Banach space `E` attains its global minimum.
2. `exists_optimal_control_reflexive_affine`: optimal control existence for affine control-to-state
   operators `x(u) = x₀ + S_lin u` on arbitrary reflexive Banach spaces `(U, E)` with simultaneous
   closed convex control constraints `u ∈ K` and state constraints `x(u) ∈ C`.
3. `exists_optimal_control_hilbert_L2`: continuous-time finite-horizon `L²([a, b], V)` Bolza
   optimal control existence on arbitrary (possibly infinite-dimensional) real Hilbert spaces
   `(H, V)` with coercive quadratic control regularization (`[brezis2011]`).
4. `exists_optimal_control_infiniteHorizon_hilbert`: continuous-time infinite-horizon discounted
   `L²((0, ∞), e^{-ρ t} dt; V)` optimal control existence on arbitrary real Hilbert spaces
   `(H, V)`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Bornology
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamics.OptimalControl.HilbertExistence

section ReflexiveDirectMethod

/-- **13.11 Tonelli–Weierstrass direct method on reflexive Banach spaces.**
On any real reflexive Banach space `E` (including arbitrary, even non-separable, real Hilbert
spaces and `Lp` spaces), a convex functional `J : E → ℝ` that is lower semicontinuous (closed
epigraph) and coercive on a nonempty closed convex subset `K` attains its global minimum on `K`. -/
@[main_result, folklore]
theorem exists_min_of_convex_coercive_reflexive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsReflexive ℝ E]
    {K : Set E} (hK_ne : K.Nonempty)
    {J : E → ℝ} (hJ_conv : ConvexOn ℝ K J)
    (hJ_lsc : ∀ c : ℝ, IsClosed {u ∈ K | J u ≤ c})
    (hJ_coer : ∀ c : ℝ, IsBounded {u ∈ K | J u ≤ c}) :
    ∃ u_star ∈ K, IsMinOn J K u_star := by
  obtain ⟨u₀, hu₀⟩ := hK_ne
  let c₀ : ℝ := J u₀
  have hS0_ne : ({u ∈ K | J u ≤ c₀}).Nonempty := ⟨u₀, hu₀, le_rfl⟩
  let W : ℝ → Set (WeakSpace ℝ E) := fun c ↦ toWeakSpace ℝ E '' {u ∈ K | J u ≤ c}
  have hW0_compact : IsCompact (W c₀) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image
      (hJ_coer c₀) (hJ_lsc c₀) (hJ_conv.convex_le c₀)
  -- Show `J '' K` is bounded below using coercivity + convexity (or directly via `bddBelow`).
  -- Actually prove `BddBelow (J '' K)` from weak compactness: if unbounded below,
  -- `W (-n)` has the FIP inside `W c₀`, contradiction!
  have hbdd_below : BddBelow (J '' K) := by
    by_contra hnot
    have hneg_ne : ∀ n : ℕ, ∃ u ∈ K, J u ≤ -(n : ℝ) := fun n ↦ by
      by_contra h; push Not at h
      exact hnot ⟨-(n : ℝ), by rintro _ ⟨u, hu, rfl⟩; exact (h u hu).le⟩
    have hW_closed : ∀ n : ℕ, IsClosed (W (-(n : ℝ))) := fun n ↦
      (hJ_conv.convex_le (-(n : ℝ))).isClosed_toWeakSpace_image (hJ_lsc (-(n : ℝ)))
    have hFIP : ∀ s : Finset ℕ, (W c₀ ∩ ⋂ n ∈ s, W (-(n : ℝ))).Nonempty := fun s ↦ by
      let N : ℕ := s.sup id
      obtain ⟨u, huK, huN⟩ := hneg_ne (max N 0 + Nat.ceil (max (-c₀) 0))
      have hle_c0 : J u ≤ c₀ := by
        have h1 : (max (-c₀) 0 : ℝ) ≤ (Nat.ceil (max (-c₀) 0) : ℝ) := Nat.le_ceil _
        have h2 : -c₀ ≤ max (-c₀) 0 := le_max_left _ _
        have h3 : (0 : ℝ) ≤ (max N 0 : ℕ) := Nat.cast_nonneg _
        have hcast : ((max N 0 + Nat.ceil (max (-c₀) 0) : ℕ) : ℝ) =
            ((max N 0 : ℕ) : ℝ) + ((Nat.ceil (max (-c₀) 0) : ℕ) : ℝ) := Nat.cast_add _ _
        rw [hcast] at huN
        linarith
      refine ⟨toWeakSpace ℝ E u, ⟨u, ⟨huK, hle_c0⟩, rfl⟩, mem_iInter.mpr fun n ↦
        mem_iInter.mpr fun hn ↦ ⟨u, ⟨huK, ?_⟩, rfl⟩⟩
      have hns : (n : ℝ) ≤ ((max N 0 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := id) hn).trans (le_max_left N 0)
      have hc0 : (0 : ℝ) ≤ ((Nat.ceil (max (-c₀) 0) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast : ((max N 0 + Nat.ceil (max (-c₀) 0) : ℕ) : ℝ) =
          ((max N 0 : ℕ) : ℝ) + ((Nat.ceil (max (-c₀) 0) : ℕ) : ℝ) := Nat.cast_add _ _
      rw [hcast] at huN
      linarith
    obtain ⟨_, ⟨p, _, rfl⟩, hp_all⟩ := hW0_compact.inter_iInter_nonempty _ hW_closed hFIP
    obtain ⟨n, hn⟩ := exists_nat_gt (-J p)
    obtain ⟨y, hy, heq⟩ := mem_iInter.mp hp_all n
    have : y = p := (toWeakSpace ℝ E).injective heq
    subst this
    linarith [hy.2]
  let L : ℝ := sInf (J '' K)
  have hL_le : L ≤ c₀ := csInf_le hbdd_below (mem_image_of_mem J hu₀)
  let C : ℕ → ℝ := fun n ↦ L + 1 / ((n : ℝ) + 1)
  let M : ℝ := c₀ + 1
  have hWM_compact : IsCompact (W M) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image
      (hJ_coer M) (hJ_lsc M) (hJ_conv.convex_le M)
  have hW_closed : ∀ n : ℕ, IsClosed (W (C n)) := fun n ↦
    (hJ_conv.convex_le (C n)).isClosed_toWeakSpace_image (hJ_lsc (C n))
  have hFIP : ∀ s : Finset ℕ, (W M ∩ ⋂ n ∈ s, W (C n)).Nonempty := fun s ↦ by
    let N : ℕ := s.sup id
    have hlt : L < C N := lt_add_of_pos_right L (by positivity)
    obtain ⟨_, ⟨y, hyK, rfl⟩, hy_lt⟩ :=
      exists_lt_of_csInf_lt (show (J '' K).Nonempty from ⟨J u₀, u₀, hu₀, rfl⟩) hlt
    have hCN_le_M : C N ≤ M := by
      have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
      dsimp only [C, M]; linarith
    refine ⟨toWeakSpace ℝ E y, ⟨y, ⟨hyK, hy_lt.le.trans hCN_le_M⟩, rfl⟩,
      mem_iInter.mpr fun n ↦ mem_iInter.mpr fun hn ↦ ⟨y, ⟨hyK, ?_⟩, rfl⟩⟩
    have hmono : C N ≤ C n := add_le_add le_rfl
      (one_div_le_one_div_of_le (Nat.cast_add_one_pos n)
        (by exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := id) hn) 1))
    exact hy_lt.le.trans hmono
  obtain ⟨_, ⟨p, hp, rfl⟩, hp_all⟩ := hWM_compact.inter_iInter_nonempty _ hW_closed hFIP
  have hpC : ∀ n : ℕ, J p ≤ C n := fun n ↦ by
    obtain ⟨y, hy, heq⟩ := mem_iInter.mp hp_all n
    have : y = p := (toWeakSpace ℝ E).injective heq
    simpa only [this] using hy.2
  have hlim : Tendsto C atTop (𝓝 L) := by
    simpa only [C, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add L
  exact ⟨p, hp.1, fun y hy ↦ (ge_of_tendsto' hlim hpC).trans
    (csInf_le hbdd_below (mem_image_of_mem J hy))⟩

/-- **13.11 Continuous-time optimal control existence for affine systems on reflexive Banach
spaces** (`[brezis2011]`).
Given arbitrary real reflexive Banach spaces `U` (control space) and `E` (state space), a
bounded linear control-to-state operator `S_lin : U →L[ℝ] E` with initial state `x₀`, closed
convex control constraints `K ⊆ U` and state constraints `C ⊆ E` with at least one feasible
control, a convex lower-semicontinuous bounded-below state cost `Φ : E → ℝ`, and a convex
lower-semicontinuous coercive control cost `R : U → ℝ`, there exists an optimal feasible control
`u* ∈ K` with `x₀ + S_lin u* ∈ C`. -/
@[main_result, folklore]
theorem exists_optimal_control_reflexive_affine
    {U E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace.IsReflexive ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set U) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (C : Set E) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (x₀ : E) (S_lin : U →L[ℝ] E)
    (hfeas_ne : {u ∈ K | x₀ + S_lin u ∈ C}.Nonempty)
    (Φ : E → ℝ) (hΦ_conv : ConvexOn ℝ C Φ) (hΦ_lsc : LowerSemicontinuousOn Φ C)
    {mΦ : ℝ} (hΦ_bd : ∀ y ∈ C, mΦ ≤ Φ y)
    (R : U → ℝ) (hR_conv : ConvexOn ℝ K R) (hR_lsc : LowerSemicontinuousOn R K)
    (hR_coer : ∀ c : ℝ, IsBounded {u ∈ K | R u ≤ c}) :
    ∃ u_star ∈ K, x₀ + S_lin u_star ∈ C ∧
      ∀ u ∈ K, x₀ + S_lin u ∈ C →
        Φ (x₀ + S_lin u_star) + R u_star ≤ Φ (x₀ + S_lin u) + R u := by
  let F : Set U := {u ∈ K | x₀ + S_lin u ∈ C}
  let J : U → ℝ := fun u ↦ Φ (x₀ + S_lin u) + R u
  have haff_cont : Continuous (fun u : U ↦ x₀ + S_lin u) := continuous_const.add S_lin.continuous
  have hF_closed : IsClosed F := hK_closed.inter (hC_closed.preimage haff_cont)
  have hF_conv : Convex ℝ F := by
    rintro u₁ ⟨hu₁K, hu₁C⟩ u₂ ⟨hu₂K, hu₂C⟩ a b ha hb hab
    refine ⟨hK_conv hu₁K hu₂K ha hb hab, ?_⟩
    have hlin : x₀ + S_lin (a • u₁ + b • u₂) = a • (x₀ + S_lin u₁) + b • (x₀ + S_lin u₂) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add,
        show a • x₀ + a • S_lin u₁ + (b • x₀ + b • S_lin u₂) =
          (a • x₀ + b • x₀) + (a • S_lin u₁ + b • S_lin u₂) by abel,
        ← add_smul, hab, one_smul]
    rw [hlin]
    exact hC_conv hu₁C hu₂C ha hb hab
  have hΦ_comp_conv : ConvexOn ℝ F (fun u ↦ Φ (x₀ + S_lin u)) := by
    refine ⟨hF_conv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    have hlin : x₀ + S_lin (a • u₁ + b • u₂) = a • (x₀ + S_lin u₁) + b • (x₀ + S_lin u₂) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add,
        show a • x₀ + a • S_lin u₁ + (b • x₀ + b • S_lin u₂) =
          (a • x₀ + b • x₀) + (a • S_lin u₁ + b • S_lin u₂) by abel,
        ← add_smul, hab, one_smul]
    dsimp only
    rw [hlin]
    exact hΦ_conv.2 hu₁.2 hu₂.2 ha hb hab
  have hJ_conv : ConvexOn ℝ F J :=
    hΦ_comp_conv.add (hR_conv.subset (fun _ hu ↦ hu.1) hF_conv)
  have hJ_lsc : ∀ c : ℝ, IsClosed {u ∈ F | J u ≤ c} := fun c ↦ by
    have hsub_lsc : LowerSemicontinuousOn J F := fun u hu ↦ by
      have h1 : LowerSemicontinuousWithinAt (fun v ↦ Φ (x₀ + S_lin v)) F u := fun y hy ↦
        (haff_cont.continuousWithinAt (s := F) (x := u)).tendsto_nhdsWithin (fun _ hv ↦ hv.2)
          |>.eventually (hΦ_lsc (x₀ + S_lin u) hu.2 y hy)
      have h2 : LowerSemicontinuousWithinAt R F u := (hR_lsc u hu.1).mono (fun _ hv ↦ hv.1)
      exact h1.add h2
    -- Convert `LowerSemicontinuousOn J F` + `IsClosed F` to closed sublevel set.
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro u hu
    by_cases huF : u ∈ F
    · have hgt : c < J u := lt_of_not_ge (fun hle ↦ hu ⟨huF, hle⟩)
      have hev : ∀ᶠ v in 𝓝[F] u, c < J v := hsub_lsc u huF c hgt
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨O, hO_sub, hO_open, huO⟩ := mem_nhds_iff.mp hev
      exact ⟨O, fun v hvO ⟨hvF, hvl⟩ ↦ not_lt.mpr hvl (hO_sub hvO hvF), hO_open, huO⟩
    · exact ⟨Fᶜ, fun v hv hv' ↦ hv hv'.1, hF_closed.isOpen_compl, huF⟩
  have hJ_coer : ∀ c : ℝ, IsBounded {u ∈ F | J u ≤ c} := fun c ↦
    (hR_coer (c - mΦ)).subset fun u ⟨⟨huK, huC⟩, hJu⟩ ↦
      ⟨huK, by dsimp only [J] at hJu; linarith [hΦ_bd (x₀ + S_lin u) huC]⟩
  obtain ⟨u_star, ⟨huK, huC⟩, hmin⟩ :=
    exists_min_of_convex_coercive_reflexive hfeas_ne hJ_conv hJ_lsc hJ_coer
  exact ⟨u_star, huK, huC, fun u h1 h2 ↦ hmin ⟨h1, h2⟩⟩

end ReflexiveDirectMethod

section HilbertL2Control

/-- Bounded linear operator `u ↦ ∫ s in a..b, B s (u s)` from `L²([a, b], V)` to `H`
when `s ↦ ‖B s‖` is square-integrable on `[a, b]`. -/
def hilbertControlTerminalOp
    {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure ℝ}
    (B : ℝ → V →L[ℝ] H)
    (hB : AEStronglyMeasurable B μ)
    (hB2 : Integrable (fun s ↦ ‖B s‖ ^ 2) μ) :
    Lp V 2 μ →L[ℝ] H :=
  let lm : Lp V 2 μ →ₗ[ℝ] H :=
    { toFun := fun u ↦ ∫ s, B s (u s) ∂μ
      map_add' := fun u₁ u₂ ↦ by
        have hi : ∀ v : Lp V 2 μ, Integrable (fun s ↦ B s (v s)) μ := fun v ↦ by
          have hv2 : Integrable (fun s ↦ ‖v s‖ ^ 2) μ := by
            simpa only [Real.norm_eq_abs, sq_abs] using
              (Lp.memLp v).integrable_norm_pow (by norm_num)
          refine ((hB2.add hv2).div_const 2).mono'
            (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
              (hB.prodMk (Lp.aestronglyMeasurable v))) ?_
          exact Eventually.of_forall fun s ↦
            (ContinuousLinearMap.le_opNorm (B s) (v s)).trans
              (by
                change ‖B s‖ * ‖v s‖ ≤ (‖B s‖ ^ 2 + ‖v s‖ ^ 2) / 2
                nlinarith [sq_nonneg (‖B s‖ - ‖v s‖)])
        have heq : (fun s ↦ B s ((u₁ + u₂ : Lp V 2 μ) s)) =ᵐ[μ]
            fun s ↦ B s (u₁ s) + B s (u₂ s) :=
          (Lp.coeFn_add u₁ u₂).mono fun s hs ↦ by dsimp only; rw [hs, Pi.add_apply, map_add]
        rw [integral_congr_ae heq, integral_add (hi u₁) (hi u₂)]
      map_smul' := fun c u ↦ by
        have heq : (fun s ↦ B s ((c • u : Lp V 2 μ) s)) =ᵐ[μ]
            fun s ↦ c • B s (u s) :=
          (Lp.coeFn_smul c u).mono fun s hs ↦ by simp [hs, map_smul]
        rw [integral_congr_ae heq, integral_smul, RingHom.id_apply] }
  let KB : ℝ := Real.sqrt (∫ s, ‖B s‖ ^ 2 ∂μ)
  lm.mkContinuous KB fun u ↦ by
    have hv2 : Integrable (fun s ↦ ‖u s‖ ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp u).integrable_norm_pow (by norm_num)
    have hmul_int : Integrable (fun s ↦ ‖B s‖ * ‖u s‖) μ :=
      ((hB2.add hv2).div_const 2).mono' (hB.norm.mul (Lp.aestronglyMeasurable u).norm)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          change ‖B s‖ * ‖u s‖ ≤ (‖B s‖ ^ 2 + ‖u s‖ ^ 2) / 2
          nlinarith [sq_nonneg (‖B s‖ - ‖u s‖)])
    have hcs : ∫ s, ‖B s‖ * ‖u s‖ ∂μ ≤
        Real.sqrt (∫ s, ‖B s‖ ^ 2 ∂μ) * Real.sqrt (∫ s, ‖u s‖ ^ 2 ∂μ) := by
      by_cases h0 : ∫ s, ‖B s‖ ^ 2 ∂μ = 0
      · have hB0 : ∀ᵐ s ∂μ, ‖B s‖ ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hB2).mp h0
        have : ∫ s, ‖B s‖ * ‖u s‖ ∂μ = 0 := integral_eq_zero_of_ae
          (hB0.mono fun s hs ↦ by simp [sq_eq_zero_iff.mp hs])
        simp [this, h0]
      · have hpos : 0 < ∫ s, ‖B s‖ ^ 2 ∂μ :=
          lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h0)
        by_cases h1 : ∫ s, ‖u s‖ ^ 2 ∂μ = 0
        · have hu0 : ∀ᵐ s ∂μ, ‖u s‖ ^ 2 = 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv2).mp h1
          have : ∫ s, ‖B s‖ * ‖u s‖ ∂μ = 0 := integral_eq_zero_of_ae
            (hu0.mono fun s hs ↦ by simp [sq_eq_zero_iff.mp hs])
          simp [this, h1]
        · have hpos1 : 0 < ∫ s, ‖u s‖ ^ 2 ∂μ :=
            lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h1)
          let a : ℝ := Real.sqrt (∫ s, ‖B s‖ ^ 2 ∂μ)
          let b : ℝ := Real.sqrt (∫ s, ‖u s‖ ^ 2 ∂μ)
          have ha : 0 < a := Real.sqrt_pos.mpr hpos
          have hb : 0 < b := Real.sqrt_pos.mpr hpos1
          have hpt : ∫ s, (‖B s‖ / a - ‖u s‖ / b) ^ 2 ∂μ ≥ 0 := integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : ∫ s, (‖B s‖ / a - ‖u s‖ / b) ^ 2 ∂μ =
              (∫ s, ‖B s‖ ^ 2 ∂μ) / a ^ 2 - 2 * (∫ s, ‖B s‖ * ‖u s‖ ∂μ) / (a * b) +
                (∫ s, ‖u s‖ ^ 2 ∂μ) / b ^ 2 := by
            have hfn : (fun s ↦ (‖B s‖ / a - ‖u s‖ / b) ^ 2) =
                fun s ↦ (‖B s‖ ^ 2 / a ^ 2 - 2 / (a * b) * (‖B s‖ * ‖u s‖)) +
                  ‖u s‖ ^ 2 / b ^ 2 := by
              ext s; ring
            have h12 : Integrable (fun s ↦ ‖B s‖ ^ 2 / a ^ 2 - 2 / (a * b) * (‖B s‖ * ‖u s‖)) μ :=
              (hB2.div_const (a ^ 2)).sub (hmul_int.const_mul (2 / (a * b)))
            rw [hfn, integral_add h12 (hv2.div_const (b ^ 2)),
              integral_sub (hB2.div_const (a ^ 2)) (hmul_int.const_mul (2 / (a * b))),
              integral_div, integral_const_mul, integral_div]
            ring
          rw [hexp, Real.sq_sqrt hpos.le, Real.sq_sqrt hpos1.le, div_self hpos.ne',
            div_self hpos1.ne'] at hpt
          have hdiv : (∫ s, ‖B s‖ * ‖u s‖ ∂μ) / (a * b) ≤ 1 := by
            have h2eq : 2 * (∫ s, ‖B s‖ * ‖u s‖ ∂μ) / (a * b) =
                2 * ((∫ s, ‖B s‖ * ‖u s‖ ∂μ) / (a * b)) := by ring
            linarith
          have hle1 : ∫ s, ‖B s‖ * ‖u s‖ ∂μ ≤ a * b :=
            (div_le_one (mul_pos ha hb)).mp hdiv
          exact hle1
    have hunorm : Real.sqrt (∫ s, ‖u s‖ ^ 2 ∂μ) = ‖u‖ := by
      rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      -- Use `L2.norm_def` / `inner_self_eq_norm_sq_to_K`.
      have hsq : ‖u‖ ^ 2 = ∫ s, ‖u s‖ ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ real_inner_self_eq_norm_sq (u s))
      rw [← hsq, Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg u)]
    calc ‖∫ s, B s (u s) ∂μ‖
        ≤ ∫ s, ‖B s (u s)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, ‖B s‖ * ‖u s‖ ∂μ :=
          integral_mono_ae
            (((hB2.add hv2).div_const 2).mono'
              (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
                (hB.prodMk (Lp.aestronglyMeasurable u))).norm
              (Eventually.of_forall fun s ↦ by
                rw [norm_norm]
                exact (ContinuousLinearMap.le_opNorm (B s) (u s)).trans
                  (by
                    change ‖B s‖ * ‖u s‖ ≤ (‖B s‖ ^ 2 + ‖u s‖ ^ 2) / 2
                    nlinarith [sq_nonneg (‖B s‖ - ‖u s‖)])))
            hmul_int
            (Eventually.of_forall fun s ↦ ContinuousLinearMap.le_opNorm (B s) (u s))
      _ ≤ KB * Real.sqrt (∫ s, ‖u s‖ ^ 2 ∂μ) := hcs
      _ = KB * ‖u‖ := by rw [hunorm]

/-- **13.11 Continuous-time `L²` Hilbert-space optimal control existence** (`[brezis2011]`).
For **arbitrary (possibly infinite-dimensional) real Hilbert spaces** `H` (state) and `V`
(control), any measure `μ` on `ℝ` (covering both finite-horizon Lebesgue measure `volume.restrict
(Icc a b)` and infinite-horizon discounted measure `volume.withDensity (fun t ↦ e^{-ρ t})` on
`(0, ∞)`!), a bounded linear control-to-state map `x(u) = x₀ + ∫ B(s) u(s) dμ`, nonempty closed
convex control set `K ⊆ L²(μ; V)` and terminal state constraint set `C ⊆ H`, convex lsc
bounded-below terminal cost `Φ : H → ℝ`, and coercive quadratic control cost
`c ‖u‖_{L²}² + ⟪g, u⟫_{L²}` (`c > 0`), there exists a global optimal control `u* ∈ K`. -/
@[main_result, folklore]
theorem exists_optimal_control_hilbert_l2
    {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {μ : Measure ℝ}
    (B : ℝ → V →L[ℝ] H) (hB : AEStronglyMeasurable B μ)
    (hB2 : Integrable (fun s ↦ ‖B s‖ ^ 2) μ)
    (K : Set (Lp V 2 μ)) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (C : Set H) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (x₀ : H)
    (hfeas_ne : {u ∈ K | x₀ + hilbertControlTerminalOp B hB hB2 u ∈ C}.Nonempty)
    (Φ : H → ℝ) (hΦ_conv : ConvexOn ℝ C Φ) (hΦ_lsc : LowerSemicontinuousOn Φ C)
    {mΦ : ℝ} (hΦ_bd : ∀ y ∈ C, mΦ ≤ Φ y)
    {c_reg : ℝ} (hc_pos : 0 < c_reg) (g : Lp V 2 μ) :
    ∃ u_star ∈ K, x₀ + hilbertControlTerminalOp B hB hB2 u_star ∈ C ∧
      ∀ u ∈ K, x₀ + hilbertControlTerminalOp B hB hB2 u ∈ C →
        Φ (x₀ + hilbertControlTerminalOp B hB hB2 u_star) +
            (c_reg * ‖u_star‖ ^ 2 + ⟪g, u_star⟫_ℝ) ≤
          Φ (x₀ + hilbertControlTerminalOp B hB hB2 u) +
            (c_reg * ‖u‖ ^ 2 + ⟪g, u⟫_ℝ) := by
  let R : Lp V 2 μ → ℝ := fun u ↦ c_reg * ‖u‖ ^ 2 + ⟪g, u⟫_ℝ
  have hR_conv : ConvexOn ℝ K R := by
    have hnorm : ConvexOn ℝ K (fun u : Lp V 2 μ ↦ ‖u‖ ^ 2) := by
      refine ⟨hK_conv, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := by
        calc ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
          _ = a * ‖u₁‖ + b * ‖u₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hsq : (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
        have hdiff : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
            a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by
          have ha' : a = 1 - b := by linarith
          rw [ha']; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u₁‖ - ‖u₂‖))]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have hlin : ConvexOn ℝ K (fun u : Lp V 2 μ ↦ ⟪g, u⟫_ℝ) :=
      ⟨hK_conv, fun u₁ _ u₂ _ a b _ _ _ ↦ by
        simp [inner_add_right, real_inner_smul_right]⟩
    exact (hnorm.smul hc_pos.le).add hlin
  have hR_cont : Continuous R :=
    (continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_const.inner continuous_id)
  have hR_coer : ∀ c : ℝ, IsBounded {u ∈ K | R u ≤ c} := fun c ↦ by
    let rad : ℝ := Real.sqrt (max ((2 * c + ‖g‖ ^ 2 / c_reg) / c_reg) 0) + 1
    refine (Metric.isBounded_closedBall (x := (0 : Lp V 2 μ)) (r := rad)).subset ?_
    intro u ⟨_, hu⟩
    have hcs : -⟪g, u⟫_ℝ ≤ ‖g‖ * ‖u‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm g u)
    have hquad : ‖g‖ * ‖u‖ ≤ (c_reg / 2) * ‖u‖ ^ 2 + ‖g‖ ^ 2 / (2 * c_reg) := by
      rw [← sub_nonneg]
      have : (c_reg / 2) * ‖u‖ ^ 2 + ‖g‖ ^ 2 / (2 * c_reg) - ‖g‖ * ‖u‖ =
          (c_reg * ‖u‖ - ‖g‖) ^ 2 / (2 * c_reg) := by field_simp [hc_pos.ne']; ring
      rw [this]; positivity
    have hsq : ‖u‖ ^ 2 ≤ (2 * c + ‖g‖ ^ 2 / c_reg) / c_reg := by
      rw [le_div_iff₀ hc_pos]
      dsimp only [R] at hu
      have h1 : c_reg * ‖u‖ ^ 2 - ‖g‖ * ‖u‖ ≤ c := by linarith
      have h2 : (c_reg / 2) * ‖u‖ ^ 2 ≤ c + ‖g‖ ^ 2 / (2 * c_reg) := by linarith
      have h3 : 2 * (‖g‖ ^ 2 / (2 * c_reg)) = ‖g‖ ^ 2 / c_reg := by field_simp [hc_pos.ne']
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖u‖ ≤ Real.sqrt (max ((2 * c + ‖g‖ ^ 2 / c_reg) / c_reg) 0) :=
      (Real.le_sqrt (norm_nonneg u) (le_max_right _ _)).mpr (hsq.trans (le_max_left _ _))
    linarith
  exact exists_optimal_control_reflexive_affine K hK_closed hK_conv C hC_closed hC_conv
    x₀ (hilbertControlTerminalOp B hB hB2) hfeas_ne Φ hΦ_conv hΦ_lsc hΦ_bd
    R hR_conv (hR_cont.lowerSemicontinuous.lowerSemicontinuousOn K) hR_coer

/-- **13.11 Infinite-horizon discounted `L²` Hilbert optimal control existence**
(`[brezis2011]`).
Specializes `exists_optimal_control_hilbert_l2` to the exponentially weighted measure
`μ_ρ = (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (exp (-ρ * t)))`
with `ρ > 0`, yielding an attained optimal control over any closed convex set of controls
`K ⊆ L²(μ_ρ; V)` driving an arbitrary infinite-dimensional Hilbert space `H`. -/
@[main_result, folklore]
theorem exists_optimal_control_infinite_horizon_hilbert
    {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {ρ : ℝ}
    (B : ℝ → V →L[ℝ] H)
    (hB : AEStronglyMeasurable B
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)))))
    (hB2 : Integrable (fun s ↦ ‖B s‖ ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)))))
    (K : Set (Lp V 2
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t))))))
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (C : Set H) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (x₀ : H)
    (hfeas_ne : {u ∈ K | x₀ + hilbertControlTerminalOp B hB hB2 u ∈ C}.Nonempty)
    (Φ : H → ℝ) (hΦ_conv : ConvexOn ℝ C Φ) (hΦ_lsc : LowerSemicontinuousOn Φ C)
    {mΦ : ℝ} (hΦ_bd : ∀ y ∈ C, mΦ ≤ Φ y)
    {c_reg : ℝ} (hc_pos : 0 < c_reg)
    (g : Lp V 2
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t))))) :
    ∃ u_star ∈ K, x₀ + hilbertControlTerminalOp B hB hB2 u_star ∈ C ∧
      ∀ u ∈ K, x₀ + hilbertControlTerminalOp B hB hB2 u ∈ C →
        Φ (x₀ + hilbertControlTerminalOp B hB hB2 u_star) +
            (c_reg * ‖u_star‖ ^ 2 + ⟪g, u_star⟫_ℝ) ≤
          Φ (x₀ + hilbertControlTerminalOp B hB hB2 u) +
            (c_reg * ‖u‖ ^ 2 + ⟪g, u⟫_ℝ) :=
  exists_optimal_control_hilbert_l2 B hB hB2 K hK_closed hK_conv C hC_closed hC_conv
    x₀ hfeas_ne Φ hΦ_conv hΦ_lsc hΦ_bd hc_pos g

end HilbertL2Control

end OptimizationDynamics.OptimalControl.HilbertExistence
