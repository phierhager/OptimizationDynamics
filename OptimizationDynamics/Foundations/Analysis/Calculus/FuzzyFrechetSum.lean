/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.VariationalGeometry
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Foundations.Analysis.Calculus.BorweinPreiss
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeJacobian

/-!
# Finite-Dimensional Fuzzy Fréchet Sum Rule (`2.13`)

Proves the finite-dimensional fuzzy Fréchet sum rule for arbitrary pairs of lower
semicontinuous extended-real functions on any finite-dimensional real normed space `E`:

* **`frechetSubdiff_fuzzy_sum_finiteDimensional`** (`[mordukhovich2006]`): product-space
  quadratic penalization with Euclidean transfer via `toEuclideanSpaceEquiv`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamics.VariationalAnalysis

private lemma mem_frechetSubdiff_comp_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {φ : F → EReal} {x : E}
    {η : StrongDual ℝ F} (hη : η ∈ frechetSubdiff φ (e x)) :
    η.comp (e : E →L[ℝ] F) ∈ frechetSubdiff (fun y ↦ φ (e y)) x := by
  refine ⟨hη.1, hη.2.1, fun ε hε ↦ ?_⟩
  let C : ℝ := ‖(e : E →L[ℝ] F)‖ + 1
  have hC : 0 < C := by positivity
  have hnhds := e.continuous.continuousAt.tendsto.eventually (hη.2.2 (ε / C) (div_pos hε hC))
  filter_upwards [hnhds] with y hy
  have hbd : (ε / C) * ‖e y - e x‖ ≤ ε * ‖y - x‖ := by
    have hnorm : ‖e y - e x‖ ≤ C * ‖y - x‖ := by
      rw [← map_sub]
      exact ((e : E →L[ℝ] F).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
    calc (ε / C) * ‖e y - e x‖ ≤ (ε / C) * (C * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ε * ‖y - x‖ := by field_simp [hC.ne']
  calc (((φ (e x)).toReal + (η.comp (e : E →L[ℝ] F)) (y - x) - ε * ‖y - x‖ : ℝ) : EReal)
      ≤ (((φ (e x)).toReal + η (e y - e x) - (ε / C) * ‖e y - e x‖ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          map_sub]
        linarith
    _ ≤ φ (e y) := hy

private lemma frechetSubdiff_fuzzy_sum_finiteDim_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ₁ φ₂ : H → EReal} {x₀ : H} {ξ : StrongDual ℝ H}
    (hφ₁_lsc : LowerSemicontinuous φ₁) (hφ₂_lsc : LowerSemicontinuous φ₂)
    (hφ₁_bot : ∀ y, φ₁ y ≠ ⊥) (hφ₂_bot : ∀ y, φ₂ y ≠ ⊥)
    (hξ : ξ ∈ frechetSubdiff (fun y ↦ φ₁ y + φ₂ y) x₀) :
    ∀ ε > 0, ∃ x₁ x₂ : H, ∃ ξ₁ ∈ frechetSubdiff φ₁ x₁, ∃ ξ₂ ∈ frechetSubdiff φ₂ x₂,
      ‖x₁ - x₀‖ < ε ∧ ‖x₂ - x₀‖ < ε ∧
      |(φ₁ x₁).toReal - (φ₁ x₀).toReal| < ε ∧
      |(φ₂ x₂).toReal - (φ₂ x₀).toReal| < ε ∧ ‖ξ - (ξ₁ + ξ₂)‖ < ε := by
  intro ε hε
  have h1_top : φ₁ x₀ ≠ ⊤ := fun ht ↦ hξ.2.1
    (by dsimp; rw [ht, EReal.top_add_of_ne_bot (hφ₂_bot x₀)])
  have h2_top : φ₂ x₀ ≠ ⊤ := fun ht ↦ hξ.2.1
    (by dsimp; rw [ht, EReal.add_top_of_ne_bot (hφ₁_bot x₀)])
  let η : ℝ := ε / 8
  have hη_pos : 0 < η := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hξ.2.2 η hη_pos)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
    (hφ₁_lsc x₀ _ (by
      change (((φ₁ x₀).toReal - ε / 4 : ℝ) : EReal) < φ₁ x₀
      conv_rhs => rw [← EReal.coe_toReal h1_top (hφ₁_bot x₀)]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)))
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.mp
    (hφ₂_lsc x₀ _ (by
      change (((φ₂ x₀).toReal - ε / 4 : ℝ) : EReal) < φ₂ x₀
      conv_rhs => rw [← EReal.coe_toReal h2_top (hφ₂_bot x₀)]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)))
  let r₀ : ℝ := min (ε / (4 * (‖ξ‖ + 1))) (min (ε / 2) (min (r₁ / 2) (min (r₂ / 2) (r₃ / 2))))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_r₁ : r₀ < r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)) |>.trans_lt (half_lt_self hr₁_pos)
  have hr₀_r₂ : r₀ < r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))) |>.trans_lt (half_lt_self hr₂_pos)
  have hr₀_r₃ : r₀ < r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))) |>.trans_lt (half_lt_self hr₃_pos)
  have hr₀_ξ : ‖ξ‖ * r₀ ≤ ε / 4 := by
    have h1 : r₀ ≤ ε / (4 * (‖ξ‖ + 1)) := min_le_left _ _
    have h2 : ‖ξ‖ * r₀ ≤ ‖ξ‖ * (ε / (4 * (‖ξ‖ + 1))) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have hpos : 0 < ‖ξ‖ + 1 := by positivity
    calc ‖ξ‖ * r₀ ≤ ‖ξ‖ * (ε / (4 * (‖ξ‖ + 1))) := h2
      _ ≤ (‖ξ‖ + 1) * (ε / (4 * (‖ξ‖ + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp [hpos.ne']
  let B : Set H := Metric.closedBall x₀ r₀
  let S : Set (H × H) := B ×ˢ B
  have hS_ne : S.Nonempty := ⟨(x₀, x₀), Metric.mem_closedBall_self hr₀_pos.le,
    Metric.mem_closedBall_self hr₀_pos.le⟩
  have hS_comp : IsCompact S := (isCompact_closedBall x₀ r₀).prod (isCompact_closedBall x₀ r₀)
  let c : ℝ := ε / r₀
  have hc_pos : 0 < c := by positivity
  let Ψ₀ : H × H → EReal := fun z ↦ φ₁ z.1 + (φ₂ z.2 +
      (((c / 2) * ‖z.1 - x₀‖ ^ 2 - ξ (z.1 - x₀) : ℝ) : EReal))
  let Ψ : ℕ → H × H → EReal := fun k z ↦ Ψ₀ z + (((k : ℝ) / 2 * ‖z.1 - z.2‖ ^ 2 : ℝ) : EReal)
  have hΨ₀_lsc : LowerSemicontinuous Ψ₀ := by
    refine lowerSemicontinuous_ereal_add (hφ₁_lsc.comp continuous_fst)
      (lowerSemicontinuous_ereal_add (hφ₂_lsc.comp continuous_snd)
        (Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp ?_))
        (fun _ ↦ hφ₂_bot _) (fun _ ↦ EReal.coe_ne_bot _))
      (fun _ ↦ hφ₁_bot _) (fun _ ↦ ?_)
    · exact ((continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2)).sub
        (ξ.continuous.comp (continuous_fst.sub continuous_const)))
    · intro hbot
      rcases EReal.add_eq_bot_iff.mp hbot with h | h
      · exact hφ₂_bot _ h
      · exact EReal.coe_ne_bot _ h
  have hΨ_lsc (k : ℕ) : LowerSemicontinuous (Ψ k) := by
    refine lowerSemicontinuous_ereal_add hΨ₀_lsc
      (Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp
        (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))))
      (fun z ↦ ?_) (fun _ ↦ EReal.coe_ne_bot _)
    intro hbot
    rcases EReal.add_eq_bot_iff.mp hbot with h | h
    · exact hφ₁_bot _ h
    · rcases EReal.add_eq_bot_iff.mp h with h' | h'
      · exact hφ₂_bot _ h'
      · exact EReal.coe_ne_bot _ h'
  have hmin : ∀ k : ℕ, ∃ z ∈ S, IsMinOn (Ψ k) S z := fun k ↦
    LowerSemicontinuousOn.exists_isMinOn hS_ne hS_comp ((hΨ_lsc k).lowerSemicontinuousOn S)
  let zk : ℕ → H × H := fun k ↦ (hmin k).choose
  have hzk_S : ∀ k, zk k ∈ S := fun k ↦ (hmin k).choose_spec.1
  have hzk_min : ∀ k, IsMinOn (Ψ k) S (zk k) := fun k ↦ (hmin k).choose_spec.2
  have hx₀_S : (x₀, x₀) ∈ S :=
    ⟨Metric.mem_closedBall_self hr₀_pos.le, Metric.mem_closedBall_self hr₀_pos.le⟩
  have hΨ_x₀ : ∀ k, Ψ k (x₀, x₀) = ((φ₁ x₀).toReal + (φ₂ x₀).toReal : ℝ) := by
    intro k
    dsimp [Ψ, Ψ₀]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, map_zero, sub_zero,
      EReal.coe_zero, add_zero]
    conv_lhs => rw [← EReal.coe_toReal h1_top (hφ₁_bot x₀),
      ← EReal.coe_toReal h2_top (hφ₂_bot x₀)]
  have hzk_bd : ∀ k, φ₁ (zk k).1 ≠ ⊤ ∧ φ₂ (zk k).2 ≠ ⊤ ∧
      ((k : ℝ) / 2) * ‖(zk k).1 - (zk k).2‖ ^ 2 ≤ ε := by
    intro k
    have hle0 : Ψ k (zk k) ≤ Ψ k (x₀, x₀) := hzk_min k hx₀_S
    rw [hΨ_x₀ k] at hle0
    have hz1_r2 : (φ₁ x₀).toReal - ε / 4 < (φ₁ (zk k).1).toReal ∨ φ₁ (zk k).1 = ⊤ := by
      by_cases ht : φ₁ (zk k).1 = ⊤
      · exact Or.inr ht
      · left
        have hmem := hr₂_sub (Metric.closedBall_subset_ball hr₀_r₂ (hzk_S k).1)
        change (((φ₁ x₀).toReal - ε / 4 : ℝ) : EReal) < φ₁ (zk k).1 at hmem
        rwa [← EReal.coe_toReal ht (hφ₁_bot _), EReal.coe_lt_coe_iff] at hmem
    have hz2_r3 : (φ₂ x₀).toReal - ε / 4 < (φ₂ (zk k).2).toReal ∨ φ₂ (zk k).2 = ⊤ := by
      by_cases ht : φ₂ (zk k).2 = ⊤
      · exact Or.inr ht
      · left
        have hmem := hr₃_sub (Metric.closedBall_subset_ball hr₀_r₃ (hzk_S k).2)
        change (((φ₂ x₀).toReal - ε / 4 : ℝ) : EReal) < φ₂ (zk k).2 at hmem
        rwa [← EReal.coe_toReal ht (hφ₂_bot _), EReal.coe_lt_coe_iff] at hmem
    have h1nt : φ₁ (zk k).1 ≠ ⊤ := by
      intro ht
      dsimp [Ψ, Ψ₀] at hle0
      rw [ht, EReal.top_add_of_ne_bot (by
        intro hb; rcases EReal.add_eq_bot_iff.mp hb with hb1 | hb2
        · exact hφ₂_bot _ hb1
        · rw [← EReal.coe_mul, ← EReal.coe_sub] at hb2
          exact EReal.coe_ne_bot _ hb2),
        EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _)] at hle0
      exact not_le_of_gt (EReal.coe_lt_top _) hle0
    have h2nt : φ₂ (zk k).2 ≠ ⊤ := by
      intro ht
      dsimp [Ψ, Ψ₀] at hle0
      rw [ht, EReal.top_add_of_ne_bot (by
        rw [← EReal.coe_mul, ← EReal.coe_sub]; exact EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (hφ₁_bot _),
        EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _)] at hle0
      exact not_le_of_gt (EReal.coe_lt_top _) hle0
    refine ⟨h1nt, h2nt, ?_⟩
    have h1l := hz1_r2.resolve_right h1nt
    have h2l := hz2_r3.resolve_right h2nt
    have hξbd : |ξ ((zk k).1 - x₀)| ≤ ε / 4 := (ξ.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using
        (hzk_S k).1) (norm_nonneg _)).trans hr₀_ξ)
    have hcsq : 0 ≤ (c / 2) * ‖(zk k).1 - x₀‖ ^ 2 := by positivity
    dsimp [Ψ, Ψ₀] at hle0
    rw [← EReal.coe_toReal h1nt (hφ₁_bot _), ← EReal.coe_toReal h2nt (hφ₂_bot _)] at hle0
    simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle0
    linarith [(abs_le.mp hξbd).2]
  obtain ⟨zlim, hzlim_S, sub, hsub_mono, hsub_lim⟩ := hS_comp.tendsto_subseq hzk_S
  have hlim_eq : zlim.1 = zlim.2 := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ε / δ ^ 2)
    have h12 : Tendsto (fun m ↦ ‖(zk (sub m)).1 - (zk (sub m)).2‖) atTop (𝓝 ‖zlim.1 - zlim.2‖) :=
      (continuous_fst.sub continuous_snd).norm.continuousAt.tendsto.comp hsub_lim
    refine le_of_tendsto h12 (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hle := (hzk_bd (sub m)).2.2
    have hsubm : (N : ℝ) ≤ (sub m : ℝ) := by exact_mod_cast hm.trans (hsub_mono.id_le m)
    have hpos : 2 * ε < (sub m : ℝ) * δ ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (hN.trans_le hsubm)
    by_contra! hlt
    have hsq : δ ^ 2 < ‖(zk (sub m)).1 - (zk (sub m)).2‖ ^ 2 := by nlinarith
    have hsm : (0 : ℝ) < (sub m : ℝ) := by
      have : (0 : ℝ) ≤ 2 * ε / δ ^ 2 := by positivity
      linarith [hN.trans_le hsubm]
    nlinarith [mul_lt_mul_of_pos_left hsq hsm]
  have hΨ₀_zlim : Ψ₀ zlim ≤ ((φ₁ x₀).toReal + (φ₂ x₀).toReal : ℝ) := by
    by_contra! hgt
    have hnhds := hΨ₀_lsc zlim ((φ₁ x₀).toReal + (φ₂ x₀).toReal : ℝ) hgt
    obtain ⟨m, hm⟩ := (hsub_lim.eventually hnhds).exists
    have hle0 : Ψ (sub m) (zk (sub m)) ≤ Ψ (sub m) (x₀, x₀) := hzk_min (sub m) hx₀_S
    rw [hΨ_x₀ (sub m)] at hle0
    have hquad : Ψ₀ (zk (sub m)) ≤ Ψ (sub m) (zk (sub m)) := by
      dsimp [Ψ]
      have hne1 : Ψ₀ (zk (sub m)) ≠ ⊥ := by
        intro hb; rcases EReal.add_eq_bot_iff.mp hb with h | h
        · exact hφ₁_bot _ h
        · rcases EReal.add_eq_bot_iff.mp h with h' | h'
          · exact hφ₂_bot _ h'
          · exact EReal.coe_ne_bot _ h'
      have hne2 : Ψ₀ (zk (sub m)) ≠ ⊤ := by
        dsimp [Ψ₀]
        exact EReal.add_ne_top (hzk_bd (sub m)).1
          (EReal.add_ne_top (hzk_bd (sub m)).2.1 (EReal.coe_ne_top _))
      rw [← EReal.coe_toReal hne2 hne1, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have : 0 ≤ (sub m : ℝ) / 2 * ‖(zk (sub m)).1 - (zk (sub m)).2‖ ^ 2 := by positivity
      linarith
    exact not_lt_of_ge (hquad.trans hle0) hm
  have hzlim_bd : c * ‖zlim.1 - x₀‖ ≤ 2 * η := by
    have h1nt : φ₁ zlim.1 ≠ ⊤ := by
      intro ht; dsimp [Ψ₀] at hΨ₀_zlim
      rw [ht, EReal.top_add_of_ne_bot (by
        intro hb; rcases EReal.add_eq_bot_iff.mp hb with h | h
        · exact hφ₂_bot _ h
        · exact EReal.coe_ne_bot _ h)] at hΨ₀_zlim
      exact not_le_of_gt (EReal.coe_lt_top _) hΨ₀_zlim
    have h2nt : φ₂ zlim.2 ≠ ⊤ := by
      intro ht; dsimp [Ψ₀] at hΨ₀_zlim
      rw [ht, EReal.top_add_of_ne_bot (by
        rw [← EReal.coe_mul, ← EReal.coe_sub]; exact EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (hφ₁_bot _)] at hΨ₀_zlim
      exact not_le_of_gt (EReal.coe_lt_top _) hΨ₀_zlim
    have h2nt1 : φ₂ zlim.1 ≠ ⊤ := by rw [hlim_eq]; exact h2nt
    dsimp [Ψ₀] at hΨ₀_zlim
    rw [← EReal.coe_toReal h1nt (hφ₁_bot _), ← EReal.coe_toReal h2nt (hφ₂_bot _)] at hΨ₀_zlim
    simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hΨ₀_zlim
    have hfr := hr₁_sub (Metric.closedBall_subset_ball hr₀_r₁ hzlim_S.1)
    change ((((φ₁ x₀ + φ₂ x₀).toReal + ξ (zlim.1 - x₀) - η * ‖zlim.1 - x₀‖ : ℝ) : EReal)) ≤
      φ₁ zlim.1 + φ₂ zlim.1 at hfr
    have hsum_x₀ : (φ₁ x₀ + φ₂ x₀).toReal = (φ₁ x₀).toReal + (φ₂ x₀).toReal := by
      conv_lhs =>
        rw [← EReal.coe_toReal h1_top (hφ₁_bot x₀), ← EReal.coe_toReal h2_top (hφ₂_bot x₀),
          ← EReal.coe_add, EReal.toReal_coe]
    rw [hsum_x₀, ← EReal.coe_toReal h1nt (hφ₁_bot _), ← EReal.coe_toReal h2nt1 (hφ₂_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hfr
    have hquad : (c / 2) * ‖zlim.1 - x₀‖ ^ 2 ≤ η * ‖zlim.1 - x₀‖ := by
      rw [← hlim_eq] at hΨ₀_zlim; linarith
    by_cases hz : ‖zlim.1 - x₀‖ = 0
    · rw [hz, mul_zero]; positivity
    · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have := (mul_le_mul_iff_left₀ hpos).mp (by linarith : (c / 2 * ‖zlim.1 - x₀‖) *
        ‖zlim.1 - x₀‖ ≤ η * ‖zlim.1 - x₀‖)
      linarith
  have hzlim_norm : ‖zlim.1 - x₀‖ ≤ r₀ / 4 := by
    have : c * ‖zlim.1 - x₀‖ ≤ ε / 4 := hzlim_bd.trans (by dsimp [η]; linarith)
    dsimp [c] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hr₀_pos] at this
    nlinarith
  have hclose_ev : ∀ᶠ m in atTop,
      ‖(zk (sub m)).1 - zlim.1‖ < min (r₀ / 4) (ε / (4 * c)) ∧
      ‖(zk (sub m)).2 - zlim.1‖ < r₀ / 4 := by
    have h1 : Tendsto (fun m ↦ (zk (sub m)).1) atTop (𝓝 zlim.1) :=
      continuous_fst.continuousAt.tendsto.comp hsub_lim
    have h2 : Tendsto (fun m ↦ (zk (sub m)).2) atTop (𝓝 zlim.1) := by
      rw [hlim_eq]; exact continuous_snd.continuousAt.tendsto.comp hsub_lim
    exact ((h1.eventually (Metric.ball_mem_nhds zlim.1
        (lt_min (by positivity) (by positivity) : 0 < min (r₀ / 4) (ε / (4 * c))))).and
      (h2.eventually (Metric.ball_mem_nhds zlim.1 (by positivity : 0 < r₀ / 4)))).mono
      fun m hm ↦ ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hm.1,
        by simpa [Metric.mem_ball, dist_eq_norm] using hm.2⟩
  obtain ⟨m, hm1, hm2⟩ := hclose_ev.exists
  let k := sub m
  let x₁ : H := (zk k).1
  let x₂ : H := (zk k).2
  have hx₁_r0 : ‖x₁ - x₀‖ < r₀ / 2 := calc
    ‖x₁ - x₀‖ = ‖(x₁ - zlim.1) + (zlim.1 - x₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x₁ - zlim.1‖ + ‖zlim.1 - x₀‖ := norm_add_le _ _
    _ < r₀ / 4 + r₀ / 4 := add_lt_add_of_lt_of_le (hm1.trans_le (min_le_left _ _)) hzlim_norm
    _ = r₀ / 2 := by ring
  have hx₂_r0 : ‖x₂ - x₀‖ < r₀ / 2 := calc
    ‖x₂ - x₀‖ = ‖(x₂ - zlim.1) + (zlim.1 - x₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x₂ - zlim.1‖ + ‖zlim.1 - x₀‖ := norm_add_le _ _
    _ < r₀ / 4 + r₀ / 4 := add_lt_add_of_lt_of_le hm2 hzlim_norm
    _ = r₀ / 2 := by ring
  have hx₁_ball : x₁ ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hx₂_ball : x₂ ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  let g₁ : H → ℝ := fun y ↦ ((k : ℝ) / 2) * ‖y - x₂‖ ^ 2 + (c / 2) * ‖y - x₀‖ ^ 2 - ξ (y - x₀)
  let g₂ : H → ℝ := fun y ↦ ((k : ℝ) / 2) * ‖x₁ - y‖ ^ 2
  have hloc₁ : IsLocalMin (fun y ↦ φ₁ y + (g₁ y : EReal)) x₁ := by
    filter_upwards [Metric.ball_mem_nhds x₁ (sub_pos.mpr (by
      simpa [Metric.mem_ball, dist_eq_norm] using hx₁_ball))] with y hy
    have hyB : y ∈ B := Metric.ball_subset_closedBall (by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖y - x₀‖ = ‖(y - x₁) + (x₁ - x₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - x₁‖ + ‖x₁ - x₀‖ := norm_add_le _ _
        _ < (r₀ - ‖x₁ - x₀‖) + ‖x₁ - x₀‖ := by
          gcongr; simpa [Metric.mem_ball, dist_eq_norm] using hy
        _ = r₀ := sub_add_cancel _ _)
    have hmemS : (y, (zk k).2) ∈ S := ⟨hyB, (hzk_S k).2⟩
    have hmin_y := hzk_min k hmemS
    have h1nt := (hzk_bd k).1
    have h2nt := (hzk_bd k).2.1
    dsimp [Ψ, Ψ₀] at hmin_y
    have hy_bot := hφ₁_bot y
    generalize φ₁ y = wy at hmin_y hy_bot ⊢
    induction wy with
    | bot => exact False.elim (hy_bot rfl)
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    | coe s =>
      rw [← EReal.coe_toReal h1nt (hφ₁_bot _), ← EReal.coe_toReal h2nt (hφ₂_bot _)] at hmin_y
      simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_y
      rw [← EReal.coe_toReal h1nt (hφ₁_bot _), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      dsimp [g₁, x₁, x₂] at *
      linarith
  have hloc₂ : IsLocalMin (fun y ↦ φ₂ y + (g₂ y : EReal)) x₂ := by
    filter_upwards [Metric.ball_mem_nhds x₂ (sub_pos.mpr (by
      simpa [Metric.mem_ball, dist_eq_norm] using hx₂_ball))] with y hy
    have hyB : y ∈ B := Metric.ball_subset_closedBall (by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖y - x₀‖ = ‖(y - x₂) + (x₂ - x₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - x₂‖ + ‖x₂ - x₀‖ := norm_add_le _ _
        _ < (r₀ - ‖x₂ - x₀‖) + ‖x₂ - x₀‖ := by
          gcongr; simpa [Metric.mem_ball, dist_eq_norm] using hy
        _ = r₀ := sub_add_cancel _ _)
    have hmemS : ((zk k).1, y) ∈ S := ⟨(hzk_S k).1, hyB⟩
    have hmin_y := hzk_min k hmemS
    have h1nt := (hzk_bd k).1
    have h2nt := (hzk_bd k).2.1
    dsimp [Ψ, Ψ₀] at hmin_y
    have hy_bot := hφ₂_bot y
    generalize φ₂ y = wy at hmin_y hy_bot ⊢
    induction wy with
    | bot => exact False.elim (hy_bot rfl)
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    | coe s =>
      rw [← EReal.coe_toReal h1nt (hφ₁_bot _), ← EReal.coe_toReal h2nt (hφ₂_bot _)] at hmin_y
      simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_y
      rw [← EReal.coe_toReal h2nt (hφ₂_bot _), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      dsimp [g₂, x₁, x₂] at *
      linarith
  let ξ₁ : StrongDual ℝ H := ξ - (k : ℝ) • innerSL ℝ (x₁ - x₂) - c • innerSL ℝ (x₁ - x₀)
  let ξ₂ : StrongDual ℝ H := (k : ℝ) • innerSL ℝ (x₁ - x₂)
  have hg₁_deriv : HasFDerivAt g₁
      ((k : ℝ) • innerSL ℝ (x₁ - x₂) + c • innerSL ℝ (x₁ - x₀) - ξ) x₁ := by
    have hq1 : HasFDerivAt (fun y : H ↦ ((k : ℝ) / 2) * ‖y - x₂‖ ^ 2)
        ((k : ℝ) • innerSL ℝ (x₁ - x₂)) x₁ := by
      have hm := (hasFDerivAt_const ((k : ℝ) / 2) x₁).mul
        ((hasStrictFDerivAt_norm_sq (x₁ - x₂)).hasFDerivAt.comp x₁
          ((hasFDerivAt_id x₁).sub_const x₂))
      exact hm.congr_fderiv (by ext w; simp; ring)
    have hq2 : HasFDerivAt (fun y : H ↦ (c / 2) * ‖y - x₀‖ ^ 2)
        (c • innerSL ℝ (x₁ - x₀)) x₁ := by
      have hm := (hasFDerivAt_const (c / 2) x₁).mul
        ((hasStrictFDerivAt_norm_sq (x₁ - x₀)).hasFDerivAt.comp x₁
          ((hasFDerivAt_id x₁).sub_const x₀))
      exact hm.congr_fderiv (by ext w; simp; ring)
    have hξd : HasFDerivAt (fun y : H ↦ ξ (y - x₀)) ξ x₁ :=
      (ξ.hasFDerivAt.comp x₁ ((hasFDerivAt_id x₁).sub_const x₀)).congr_fderiv
        (ContinuousLinearMap.comp_id ξ)
    exact (hq1.add hq2).sub hξd
  have hg₂_deriv : HasFDerivAt g₂ (-((k : ℝ) • innerSL ℝ (x₁ - x₂))) x₂ := by
    have hm := (hasFDerivAt_const ((k : ℝ) / 2) x₂).mul
      ((hasStrictFDerivAt_norm_sq (x₁ - x₂)).hasFDerivAt.comp x₂
        ((hasFDerivAt_id x₂).const_sub x₁))
    exact hm.congr_fderiv (by ext w; simp; ring)
  have hξ₁ : ξ₁ ∈ frechetSubdiff φ₁ x₁ := by
    have hz := zero_mem_frechetSubdiff_of_isLocalMin (f := fun y ↦ φ₁ y + (g₁ y : EReal))
      (by
        dsimp; rw [← EReal.coe_toReal (hzk_bd k).1 (hφ₁_bot _), ← EReal.coe_add]
        exact EReal.coe_ne_bot _)
      (by
        dsimp; rw [← EReal.coe_toReal (hzk_bd k).1 (hφ₁_bot _), ← EReal.coe_add]
        exact EReal.coe_ne_top _) hloc₁
    rw [mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg₁_deriv] at hz
    convert hz using 1; ext w; simp [ξ₁]; ring
  have hξ₂ : ξ₂ ∈ frechetSubdiff φ₂ x₂ := by
    have hz := zero_mem_frechetSubdiff_of_isLocalMin (f := fun y ↦ φ₂ y + (g₂ y : EReal))
      (by
        dsimp; rw [← EReal.coe_toReal (hzk_bd k).2.1 (hφ₂_bot _), ← EReal.coe_add]
        exact EReal.coe_ne_bot _)
      (by
        dsimp; rw [← EReal.coe_toReal (hzk_bd k).2.1 (hφ₂_bot _), ← EReal.coe_add]
        exact EReal.coe_ne_top _) hloc₂
    rw [mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg₂_deriv] at hz
    convert hz using 1; ext w; simp [ξ₂]
  have hr₀_ε2 : r₀ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbd_12 : |(φ₁ x₁).toReal - (φ₁ x₀).toReal| < ε ∧
      |(φ₂ x₂).toReal - (φ₂ x₀).toReal| < ε := by
    have hlow1 : (φ₁ x₀).toReal - ε / 4 < (φ₁ x₁).toReal := by
      have hm := hr₂_sub (Metric.closedBall_subset_ball hr₀_r₂ (hzk_S k).1)
      change (((φ₁ x₀).toReal - ε / 4 : ℝ) : EReal) < φ₁ x₁ at hm
      rwa [← EReal.coe_toReal (hzk_bd k).1 (hφ₁_bot _), EReal.coe_lt_coe_iff] at hm
    have hlow2 : (φ₂ x₀).toReal - ε / 4 < (φ₂ x₂).toReal := by
      have hm := hr₃_sub (Metric.closedBall_subset_ball hr₀_r₃ (hzk_S k).2)
      change (((φ₂ x₀).toReal - ε / 4 : ℝ) : EReal) < φ₂ x₂ at hm
      rwa [← EReal.coe_toReal (hzk_bd k).2.1 (hφ₂_bot _), EReal.coe_lt_coe_iff] at hm
    have hle0 : Ψ k (zk k) ≤ Ψ k (x₀, x₀) := hzk_min k hx₀_S
    rw [hΨ_x₀ k] at hle0
    dsimp [Ψ, Ψ₀] at hle0
    rw [← EReal.coe_toReal (hzk_bd k).1 (hφ₁_bot _),
      ← EReal.coe_toReal (hzk_bd k).2.1 (hφ₂_bot _)] at hle0
    simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle0
    have hξbd : |ξ (x₁ - x₀)| ≤ ε / 4 := (ξ.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using
        (hzk_S k).1) (norm_nonneg _)).trans hr₀_ξ)
    have hq1 : 0 ≤ (c / 2) * ‖x₁ - x₀‖ ^ 2 := by positivity
    have hq2 : 0 ≤ (k : ℝ) / 2 * ‖x₁ - x₂‖ ^ 2 := by positivity
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith [(abs_le.mp hξbd).2]⟩,
      abs_lt.mpr ⟨by linarith, by linarith [(abs_le.mp hξbd).2]⟩⟩
  have hdual : ‖ξ - (ξ₁ + ξ₂)‖ < ε := by
    have heq : ξ - (ξ₁ + ξ₂) = c • innerSL ℝ (x₁ - x₀) := by ext w; simp [ξ₁, ξ₂]; ring
    rw [heq]
    have hnorm_in : ‖innerSL ℝ (x₁ - x₀)‖ ≤ ‖x₁ - x₀‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
        change |⟪x₁ - x₀, w⟫| ≤ ‖x₁ - x₀‖ * ‖w‖
        exact abs_real_inner_le_norm (x₁ - x₀) w
    have htri : ‖x₁ - x₀‖ ≤ ‖x₁ - zlim.1‖ + ‖zlim.1 - x₀‖ := by
      rw [← sub_add_sub_cancel x₁ zlim.1 x₀]; exact norm_add_le _ _
    have hcx : c * ‖x₁ - x₀‖ < ε := by
      calc c * ‖x₁ - x₀‖ ≤ c * (‖x₁ - zlim.1‖ + ‖zlim.1 - x₀‖) :=
            mul_le_mul_of_nonneg_left htri hc_pos.le
        _ < c * (ε / (4 * c)) + c * ‖zlim.1 - x₀‖ := by
            rw [mul_add]; gcongr; exact hm1.trans_le (min_le_right _ _)
        _ ≤ ε / 4 + 2 * η := by
            have hcne : c ≠ 0 := hc_pos.ne'
            have : c * (ε / (4 * c)) = ε / 4 := by field_simp [hcne]
            linarith [hzlim_bd]
        _ < ε := by dsimp [η]; linarith
    calc ‖c • innerSL ℝ (x₁ - x₀)‖ = c * ‖innerSL ℝ (x₁ - x₀)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      _ ≤ c * ‖x₁ - x₀‖ := mul_le_mul_of_nonneg_left hnorm_in hc_pos.le
      _ < ε := hcx
  exact ⟨x₁, x₂, ξ₁, hξ₁, ξ₂, hξ₂, hx₁_r0.trans_le (by linarith),
    hx₂_r0.trans_le (by linarith), hbd_12.1, hbd_12.2, hdual⟩

/-- **Finite-dimensional fuzzy Fréchet sum rule** `[mordukhovich2006]`:
on any finite-dimensional real normed space `E`, for any two lower semicontinuous
extended-real functions `φ₁, φ₂ : E → EReal` never taking `⊥` and any
`ξ ∈ frechetSubdiff (φ₁ + φ₂) x₀`, every `ε > 0` yields nearby points `x₁, x₂ ∈ ball x₀ ε`,
subgradients `ξ₁ ∈ frechetSubdiff φ₁ x₁`, `ξ₂ ∈ frechetSubdiff φ₂ x₂` with
`|(φ₁ x₁).toReal - (φ₁ x₀).toReal| < ε`, `|(φ₂ x₂).toReal - (φ₂ x₀).toReal| < ε`,
and `‖ξ - (ξ₁ + ξ₂)‖ < ε`. -/
@[main_result, cite mordukhovich2006 "Theorem 2.33, Finite-dimensional fuzzy Fréchet sum rule"]
theorem frechetSubdiff_fuzzy_sum_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ₁ φ₂ : E → EReal} {x₀ : E} {ξ : StrongDual ℝ E}
    (hφ₁_lsc : LowerSemicontinuous φ₁) (hφ₂_lsc : LowerSemicontinuous φ₂)
    (hφ₁_bot : ∀ y, φ₁ y ≠ ⊥) (hφ₂_bot : ∀ y, φ₂ y ≠ ⊥)
    (hξ : ξ ∈ frechetSubdiff (fun y ↦ φ₁ y + φ₂ y) x₀) :
    ∀ ε > 0, ∃ x₁ x₂ : E, ∃ ξ₁ ∈ frechetSubdiff φ₁ x₁, ∃ ξ₂ ∈ frechetSubdiff φ₂ x₂,
      ‖x₁ - x₀‖ < ε ∧ ‖x₂ - x₀‖ < ε ∧
      |(φ₁ x₁).toReal - (φ₁ x₀).toReal| < ε ∧
      |(φ₂ x₂).toReal - (φ₂ x₀).toReal| < ε ∧ ‖ξ - (ξ₁ + ξ₂)‖ < ε := by
  intro ε hε
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := toEuclideanSpaceEquiv E
  let M : ℝ := max ‖(e : E →L[ℝ] H)‖ ‖(e.symm : H →L[ℝ] E)‖ + 1
  have hM : 0 < M := by positivity
  have heM : ‖(e : E →L[ℝ] H)‖ ≤ M := by
    dsimp [M]; linarith [le_max_left ‖(e : E →L[ℝ] H)‖ ‖(e.symm : H →L[ℝ] E)‖]
  have heSymmM : ‖(e.symm : H →L[ℝ] E)‖ ≤ M := by
    dsimp [M]; linarith [le_max_right ‖(e : E →L[ℝ] H)‖ ‖(e.symm : H →L[ℝ] E)‖]
  have hξ' : ξ.comp (e.symm : H →L[ℝ] E) ∈
      frechetSubdiff (fun z ↦ φ₁ (e.symm z) + φ₂ (e.symm z)) (e x₀) :=
    mem_frechetSubdiff_comp_cle e.symm (φ := fun y ↦ φ₁ y + φ₂ y) (x := e x₀)
      (by rw [e.symm_apply_apply]; exact hξ)
  obtain ⟨y₁, y₂, η₁, hη₁, η₂, hη₂, hy₁, hy₂, hv₁, hv₂, hη_bd⟩ :=
    frechetSubdiff_fuzzy_sum_finiteDim_hilbert (hφ₁_lsc.comp e.symm.continuous)
      (hφ₂_lsc.comp e.symm.continuous) (fun z ↦ hφ₁_bot _) (fun z ↦ hφ₂_bot _) hξ'
      (min ε (ε / M)) (lt_min hε (div_pos hε hM))
  refine ⟨e.symm y₁, e.symm y₂, η₁.comp (e : E →L[ℝ] H), ?_, η₂.comp (e : E →L[ℝ] H), ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hcomp := mem_frechetSubdiff_comp_cle e (φ := fun z ↦ φ₁ (e.symm z)) (x := e.symm y₁)
      (by rw [e.apply_symm_apply]; exact hη₁)
    simpa [ContinuousLinearEquiv.symm_apply_apply] using hcomp
  · have hcomp := mem_frechetSubdiff_comp_cle e (φ := fun z ↦ φ₂ (e.symm z)) (x := e.symm y₂)
      (by rw [e.apply_symm_apply]; exact hη₂)
    simpa [ContinuousLinearEquiv.symm_apply_apply] using hcomp
  · calc ‖e.symm y₁ - x₀‖ = ‖e.symm (y₁ - e x₀)‖ := by simp [map_sub]
      _ ≤ ‖(e.symm : H →L[ℝ] E)‖ * ‖y₁ - e x₀‖ := (e.symm : H →L[ℝ] E).le_opNorm _
      _ ≤ M * ‖y₁ - e x₀‖ := mul_le_mul_of_nonneg_right heSymmM (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (hy₁.trans_le (min_le_right _ _)) hM
      _ = ε := by field_simp [hM.ne']
  · calc ‖e.symm y₂ - x₀‖ = ‖e.symm (y₂ - e x₀)‖ := by simp [map_sub]
      _ ≤ ‖(e.symm : H →L[ℝ] E)‖ * ‖y₂ - e x₀‖ := (e.symm : H →L[ℝ] E).le_opNorm _
      _ ≤ M * ‖y₂ - e x₀‖ := mul_le_mul_of_nonneg_right heSymmM (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (hy₂.trans_le (min_le_right _ _)) hM
      _ = ε := by field_simp [hM.ne']
  · simpa using hv₁.trans_le (min_le_left _ _)
  · simpa using hv₂.trans_le (min_le_left _ _)
  · have heq : ξ - (η₁.comp (e : E →L[ℝ] H) + η₂.comp (e : E →L[ℝ] H)) =
        (ξ.comp (e.symm : H →L[ℝ] E) - (η₁ + η₂)).comp (e : E →L[ℝ] H) := by
      ext w; simp
    rw [heq]
    calc ‖(ξ.comp (e.symm : H →L[ℝ] E) - (η₁ + η₂)).comp (e : E →L[ℝ] H)‖
        ≤ ‖ξ.comp (e.symm : H →L[ℝ] E) - (η₁ + η₂)‖ * ‖(e : E →L[ℝ] H)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ξ.comp (e.symm : H →L[ℝ] E) - (η₁ + η₂)‖ * M :=
          mul_le_mul_of_nonneg_left heM (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right (hη_bd.trans_le (min_le_right _ _)) hM
      _ = ε := by field_simp [hM.ne']


end OptimizationDynamics.VariationalAnalysis
