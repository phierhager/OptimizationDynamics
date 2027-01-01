/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.SpectralStability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Trotter–Kato Resolvent-to-Semigroup Convergence Theorem

This module formalizes the core estimate and uniform-on-compacts convergence theorem of
Trotter–Kato approximation theory (Pazy 1983, Chapter 3, Theorem 4.2; Engel–Nagel 2000,
Chapter III, Theorem 4.8) for `C₀`-semigroups `C0Semigroup ℝ E` on an arbitrary real Banach
space `E`:

- **Second-order resolvent Duhamel bound** (`trotterKato_duhamel_bound`):
  for any `C₀`-semigroups `S, T` with uniform growth bound `HasGrowthBound M ω` and resolvents
  `R_S, R_T ∈ B(E)` satisfying the exact Duhamel identity
  `R_S (S(t) - T(t)) R_T x = ∫ s in 0..t, S(t - s) ((R_S - R_T) (T(s) x)) ds`, we have:
  `‖R_S (S(t) - T(t)) R_T x‖ ≤ M * exp (max ω 0 * t) * ∫ s in 0..t, ‖(R_S - R_T) (T(s) x)‖`.
- **Uniform convergence on compact trajectories** (`tendsto_uniform_on_compact_orbit`):
  pointwise strong convergence `R_n y → R y` with uniform operator-norm bound `‖R_n‖ ≤ C_R`
  automatically upgrades to uniform convergence `sup_{s ∈ [0, T₀]} ‖(R_n - R) (T(s) x)‖ → 0`
  via a finite `ε`-net over the compact orbit `{T(s) x | s ∈ [0, T₀]}`!
- **Trotter–Kato Convergence Theorem** (`trotterKato_uniform_on_compacts`):
  for uniformly exponentially bounded `C₀`-semigroups `S_n, T` (`HasGrowthBound M ω`),
  strong resolvent convergence `R_n y → R y` (with `‖R_n‖ ≤ C_R`, `R` commuting with `T(t)`,
  `R_n` commuting with `S_n(t)`, and dense range of `R`) implies **uniform convergence on every
  compact time interval `[0, T₀]`**:
  `∀ x : E, ∀ T₀ ≥ 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T₀, ‖S_n(t) x - T(t) x‖ < ε`!

Standard background references include [pazy1983] and [engel2000].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real
open scoped Topology

namespace OptimizationDynamics.Dynamics.TrotterKato

section TrotterKatoTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Trotter–Kato Duhamel estimate**:
if `S` satisfies `HasGrowthBound M ω` and the second-order resolvent Duhamel identity
`R_S (S(t) - T(t)) R_T x = ∫ s in 0..t, S(t - s) ((R_S - R_T) (T(s) x))` holds, then
`‖R_S (S(t) - T(t)) R_T x‖ ≤ M * exp (max ω 0 * t) * ∫ s in 0..t, ‖(R_S - R_T) (T(s) x)‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 3, Theorem 4.2, Trotter–Kato Duhamel bound"
  (relation := adapted)]
theorem trotterKato_duhamel_bound
    (S T : C0Semigroup ℝ E) {M ω : ℝ}
    (hS : S.HasGrowthBound M ω)
    (R_S R_T : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) (x : E)
    (hduh : R_S (S.op t (R_T x) - T.op t (R_T x)) =
      ∫ s in (0 : ℝ)..t, S.op (t - s) ((R_S - R_T) (T.op s x)))
    (hcont : ContinuousOn (fun s ↦ S.op (t - s) ((R_S - R_T) (T.op s x))) (Icc 0 t)) :
    ‖R_S (S.op t (R_T x) - T.op t (R_T x))‖ ≤
      M * exp (max ω 0 * t) * ∫ s in (0 : ℝ)..t, ‖(R_S - R_T) (T.op s x)‖ := by
  have hM : 0 ≤ M := by
    have h0 := hS.2 0 le_rfl
    simpa using (norm_nonneg (S.op 0)).trans h0
  rw [hduh]
  have hbd : ∀ s ∈ Icc (0 : ℝ) t,
      ‖S.op (t - s) ((R_S - R_T) (T.op s x))‖ ≤
        M * exp (max ω 0 * t) * ‖(R_S - R_T) (T.op s x)‖ := fun s hs ↦ by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hop : ‖S.op (t - s)‖ ≤ M * exp (max ω 0 * t) := by
      calc ‖S.op (t - s)‖
          ≤ M * exp (ω * (t - s)) := hS.2 (t - s) hts
        _ ≤ M * exp (max ω 0 * t) := by
            refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hM
            calc ω * (t - s) ≤ max ω 0 * (t - s) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) hts
              _ ≤ max ω 0 * t :=
                  mul_le_mul_of_nonneg_left (by linarith [hs.1]) (le_max_right _ _)
    calc ‖S.op (t - s) ((R_S - R_T) (T.op s x))‖
        ≤ ‖S.op (t - s)‖ * ‖(R_S - R_T) (T.op s x)‖ :=
          (S.op (t - s)).le_opNorm _
      _ ≤ (M * exp (max ω 0 * t)) * ‖(R_S - R_T) (T.op s x)‖ :=
          mul_le_mul_of_nonneg_right hop (norm_nonneg _)
  have hcont_r : ContinuousOn (fun s ↦ ‖(R_S - R_T) (T.op s x)‖) (Icc 0 t) :=
    ((R_S - R_T).continuous.comp_continuousOn (T.strong_continuous x |>.mono
      (fun _ hs ↦ hs.1))).norm
  calc ‖∫ s in (0 : ℝ)..t, S.op (t - s) ((R_S - R_T) (T.op s x))‖
      ≤ ∫ s in (0 : ℝ)..t, ‖S.op (t - s) ((R_S - R_T) (T.op s x))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, M * exp (max ω 0 * t) * ‖(R_S - R_T) (T.op s x)‖ := by
        refine intervalIntegral.integral_mono_on ht ?_ ?_ hbd
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
          exact hcont.norm.integrableOn_Icc
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
          exact (continuousOn_const.mul hcont_r).integrableOn_Icc
    _ = M * exp (max ω 0 * t) * ∫ s in (0 : ℝ)..t, ‖(R_S - R_T) (T.op s x)‖ :=
        intervalIntegral.integral_const_mul _ _

omit [CompleteSpace E] in
/-- **Strong convergence upgrades to uniform convergence on any compact set** under a uniform
operator-norm bound (`ε`-net proof). -/
theorem tendsto_uniform_on_compact_of_strong
    {R : ℕ → E →L[ℝ] E} {Rlim : E →L[ℝ] E} {C_R : ℝ}
    (hCR : 0 ≤ C_R)
    (hbound : ∀ n, ‖R n‖ ≤ C_R)
    (hstrong : ∀ y : E, Filter.Tendsto (fun n ↦ R n y) Filter.atTop (𝓝 (Rlim y)))
    {K : Set E} (hK : IsCompact K) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ K, ‖R n y - Rlim y‖ < ε := by
  intro ε hε
  have hRlim : ‖Rlim‖ ≤ C_R := by
    refine ContinuousLinearMap.opNorm_le_bound _ hCR fun y ↦ ?_
    have ht : Filter.Tendsto (fun n ↦ ‖R n y‖) Filter.atTop (𝓝 ‖Rlim y‖) :=
      (hstrong y).norm
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun n ↦
      (R n).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg y)))
  let δ : ℝ := ε / (3 * (C_R + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨F, hF_fin, hF_cover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ_pos
  have hfin_ev : ∀ᶠ n in Filter.atTop, ∀ z ∈ F, ‖R n z - Rlim z‖ < ε / 3 := by
    have h1 : ∀ᶠ n in Filter.atTop, ∀ z ∈ hF_fin.toFinset, ‖R n z - Rlim z‖ < ε / 3 :=
      (Filter.eventually_all_finset hF_fin.toFinset).mpr fun z _ ↦ by
        have ht : Filter.Tendsto (fun n ↦ ‖R n z - Rlim z‖) Filter.atTop (𝓝 0) := by
          simpa [sub_self] using ((hstrong z).sub (tendsto_const_nhds (x := Rlim z))).norm
        exact ht.eventually (gt_mem_nhds (by linarith))
    exact h1.mono fun n hn z hz ↦ hn z (hF_fin.mem_toFinset.mpr hz)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfin_ev
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hF_cover hy)
  have hdist : ‖y - z‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hyz
  have h1 : ‖R n (y - z)‖ ≤ C_R * δ := by
    calc ‖R n (y - z)‖ ≤ ‖R n‖ * ‖y - z‖ := (R n).le_opNorm _
      _ ≤ C_R * δ := mul_le_mul (hbound n) hdist.le (norm_nonneg _) hCR
  have h2 : ‖Rlim (y - z)‖ ≤ C_R * δ := by
    calc ‖Rlim (y - z)‖ ≤ ‖Rlim‖ * ‖y - z‖ := Rlim.le_opNorm _
      _ ≤ C_R * δ := mul_le_mul hRlim hdist.le (norm_nonneg _) hCR
  have h3 : ‖R n z - Rlim z‖ < ε / 3 := hN n hn z hzF
  have hsplit : R n y - Rlim y = R n (y - z) + (R n z - Rlim z) - Rlim (y - z) := by
    rw [map_sub, map_sub]; abel
  have hCδ : 2 * C_R * δ < 2 * ε / 3 := by
    dsimp only [δ]
    have hpos : 0 < C_R + 1 := by linarith
    have : 2 * C_R * (ε / (3 * (C_R + 1))) = (2 * ε / 3) * (C_R / (C_R + 1)) := by
      field_simp [hpos.ne']
    rw [this]
    have hlt1 : C_R / (C_R + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  calc ‖R n y - Rlim y‖
      = ‖R n (y - z) + (R n z - Rlim z) - Rlim (y - z)‖ := by rw [hsplit]
    _ ≤ ‖R n (y - z) + (R n z - Rlim z)‖ + ‖Rlim (y - z)‖ := norm_sub_le _ _
    _ ≤ ‖R n (y - z)‖ + ‖R n z - Rlim z‖ + ‖Rlim (y - z)‖ := by
        linarith [norm_add_le (R n (y - z)) (R n z - Rlim z)]
    _ < C_R * δ + ε / 3 + C_R * δ := by linarith
    _ < ε := by linarith

omit [CompleteSpace E] in
/-- **Trotter–Kato Resolvent-to-Semigroup Convergence Theorem**
(Pazy 1983, Chapter 3, Theorem 4.2; Engel–Nagel 2000, Chapter III, Theorem 4.8):
for uniformly bounded `C₀`-semigroups `S n` and limit `T` (`HasGrowthBound M ω`), strong
resolvent convergence `R n y → R y` (with uniform bound `‖R n‖ ≤ C_R`, commutation
`S_n(t) R_n = R_n S_n(t)`, dense range of `R`, and the Duhamel resolvent identity) implies
**uniform strong convergence on every compact time interval `[0, T₀]`**:
`∀ x : E, ∀ T₀ ≥ 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T₀, ‖S n.op t x - T.op t x‖ < ε`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 3, Theorem 4.2, Trotter–Kato theorem"
  (relation := adapted)]
theorem trotterKato_uniform_on_compacts
    (S : ℕ → C0Semigroup ℝ E) (T : C0Semigroup ℝ E) {M ω C_R : ℝ}
    (hS : ∀ n, (S n).HasGrowthBound M ω)
    (hT : T.HasGrowthBound M ω)
    (R : ℕ → E →L[ℝ] E) (Rlim : E →L[ℝ] E)
    (hCR : 0 ≤ C_R)
    (hR_bd : ∀ n, ‖R n‖ ≤ C_R)
    (hR_strong : ∀ y : E, Filter.Tendsto (fun n ↦ R n y) Filter.atTop (𝓝 (Rlim y)))
    (hR_dense : DenseRange Rlim)
    (hR_comm : ∀ n t y, (S n).op t (R n y) = R n ((S n).op t y))
    (hRT_comm : ∀ t y, T.op t (Rlim y) = Rlim (T.op t y))
    (hduh : ∀ n t, 0 ≤ t → ∀ w : E,
      R n ((S n).op t (Rlim w) - T.op t (Rlim w)) =
        ∫ s in (0 : ℝ)..t, (S n).op (t - s) ((R n - Rlim) (T.op s w)))
    (hduh_cont : ∀ n t, 0 ≤ t → ∀ w : E,
      ContinuousOn (fun s ↦ (S n).op (t - s) ((R n - Rlim) (T.op s w))) (Icc 0 t))
    (x : E) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T₀, ‖(S n).op t x - T.op t x‖ < ε := by
  intro ε hε
  have hM : 0 ≤ M := by
    have h0 := hT.2 0 le_rfl
    simpa using (norm_nonneg (T.op 0)).trans h0
  let B : ℝ := M * exp (max ω 0 * T₀)
  have hB_nn : 0 ≤ B := mul_nonneg hM (exp_pos _).le
  have hbd_S : ∀ n t, t ∈ Icc (0 : ℝ) T₀ → ‖(S n).op t‖ ≤ B := fun n t ht ↦ by
    calc ‖(S n).op t‖ ≤ M * exp (ω * t) := (hS n).2 t ht.1
      _ ≤ M * exp (max ω 0 * T₀) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1).trans
              (mul_le_mul_of_nonneg_left ht.2 (le_max_right _ _)))) hM
  have hbd_T : ∀ t, t ∈ Icc (0 : ℝ) T₀ → ‖T.op t‖ ≤ B := fun t ht ↦ by
    calc ‖T.op t‖ ≤ M * exp (ω * t) := hT.2 t ht.1
      _ ≤ M * exp (max ω 0 * T₀) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1).trans
              (mul_le_mul_of_nonneg_left ht.2 (le_max_right _ _)))) hM
  -- Density of `range (Rlim ∘ Rlim)` gives `w` with `‖x - Rlim (Rlim w)‖` small.
  have hdense2 : DenseRange (fun w ↦ Rlim (Rlim w)) :=
    hR_dense.comp hR_dense Rlim.continuous
  let η : ℝ := ε / (4 * (2 * B + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp hdense2 x η hη_pos
  have hx_dist : ‖x - Rlim (Rlim w)‖ < η := by
    simpa [dist_eq_norm, norm_sub_rev] using hw
  -- Uniform convergence of `R n - Rlim` on the compact orbit `K = {T(s) w | s ∈ [0, T₀]}`.
  let K : Set E := (fun s ↦ T.op s w) '' Icc 0 T₀
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    ((T.strong_continuous w).mono fun _ hs ↦ hs.1)
  let δ₁ : ℝ := ε / (4 * (B * T₀ + 1))
  have hδ₁_pos : 0 < δ₁ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := tendsto_uniform_on_compact_of_strong hCR hR_bd hR_strong hK δ₁ hδ₁_pos
  -- Uniform convergence of `(R n - Rlim) (Rlim w)` and `(R n - Rlim) (T(t) (Rlim w))`.
  let K₂ : Set E := (fun s ↦ T.op s (Rlim w)) '' Icc 0 T₀
  have hK₂ : IsCompact K₂ := isCompact_Icc.image_of_continuousOn
    ((T.strong_continuous (Rlim w)).mono fun _ hs ↦ hs.1)
  obtain ⟨N₂, hN₂⟩ := tendsto_uniform_on_compact_of_strong hCR hR_bd hR_strong hK₂
    (ε / 4) (by linarith)
  let δ₃ : ℝ := ε / (4 * (B + 1))
  have hδ₃_pos : 0 < δ₃ := div_pos hε (by positivity)
  have ht₃ : Filter.Tendsto (fun n ↦ ‖R n (Rlim w) - Rlim (Rlim w)‖) Filter.atTop (𝓝 0) := by
    simpa [sub_self] using ((hR_strong (Rlim w)).sub
      (tendsto_const_nhds (x := Rlim (Rlim w)))).norm
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (ht₃.eventually (gt_mem_nhds hδ₃_pos))
  refine ⟨max N₁ (max N₂ N₃), fun n hn t ht ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  set y := Rlim (Rlim w)
  -- Term 0: approximation `x` by `y = Rlim (Rlim w)`.
  have ht0 : ‖((S n).op t - T.op t) (x - y)‖ < ε / 4 := by
    have hnorm_op : ‖(S n).op t - T.op t‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans (by linarith [hbd_S n t ht, hbd_T t ht])
    calc ‖((S n).op t - T.op t) (x - y)‖
        ≤ ‖(S n).op t - T.op t‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * B) * ‖x - y‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
      _ < (2 * B + 1) * η := by
          have := mul_le_mul_of_nonneg_right (by linarith : 2 * B ≤ 2 * B + 1) (norm_nonneg (x - y))
          have := mul_lt_mul_of_pos_left hx_dist (by linarith : 0 < 2 * B + 1)
          linarith
      _ = ε / 4 := by dsimp [η]; field_simp [(by linarith : 2 * B + 1 ≠ 0)]
  -- Split `(S n t - T t) y` into three terms via `R n`!
  have hsplit : (S n).op t y - T.op t y =
      (S n).op t (Rlim (Rlim w) - R n (Rlim w)) +
      R n ((S n).op t (Rlim w) - T.op t (Rlim w)) +
      (R n (T.op t (Rlim w)) - Rlim (T.op t (Rlim w))) := by
    rw [map_sub, map_sub, hR_comm n t (Rlim w), ← hRT_comm t (Rlim w)]
    abel
  have ht1 : ‖(S n).op t (Rlim (Rlim w) - R n (Rlim w))‖ < ε / 4 := by
    have h3 : ‖Rlim (Rlim w) - R n (Rlim w)‖ < δ₃ := by
      rw [norm_sub_rev]; exact hN₃ n hn3
    calc ‖(S n).op t (Rlim (Rlim w) - R n (Rlim w))‖
        ≤ ‖(S n).op t‖ * ‖Rlim (Rlim w) - R n (Rlim w)‖ := ((S n).op t).le_opNorm _
      _ ≤ B * ‖Rlim (Rlim w) - R n (Rlim w)‖ :=
          mul_le_mul_of_nonneg_right (hbd_S n t ht) (norm_nonneg _)
      _ < (B + 1) * δ₃ := by
          have := mul_lt_mul_of_pos_left h3 (by linarith : 0 < B + 1)
          have := mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1)
            (norm_nonneg (Rlim (Rlim w) - R n (Rlim w)))
          linarith
      _ = ε / 4 := by dsimp [δ₃]; field_simp [(by linarith : B + 1 ≠ 0)]
  have ht2 : ‖R n ((S n).op t (Rlim w) - T.op t (Rlim w))‖ < ε / 4 := by
    have hd := trotterKato_duhamel_bound (S n) T (hS n) (R n) Rlim ht.1 w
      (hduh n t ht.1 w) (hduh_cont n t ht.1 w)
    have hBt : M * exp (max ω 0 * t) ≤ B :=
      mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_max_right _ _))) hM
    have hint_le : ∫ s in (0 : ℝ)..t, ‖(R n - Rlim) (T.op s w)‖ ≤ T₀ * δ₁ := by
      have hcont_i : ContinuousOn (fun s ↦ ‖(R n - Rlim) (T.op s w)‖) (Icc 0 t) :=
        ((R n - Rlim).continuous.comp_continuousOn
          ((T.strong_continuous w).mono fun _ hs ↦ hs.1)).norm
      calc ∫ s in (0 : ℝ)..t, ‖(R n - Rlim) (T.op s w)‖
          ≤ ∫ _ in (0 : ℝ)..t, δ₁ := by
            refine intervalIntegral.integral_mono_on ht.1 ?_ intervalIntegrable_const fun s hs ↦ ?_
            · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
              exact hcont_i.integrableOn_Icc
            · exact (hN₁ n hn1 (T.op s w) ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩).le
        _ = t * δ₁ := by simp
        _ ≤ T₀ * δ₁ := mul_le_mul_of_nonneg_right ht.2 hδ₁_pos.le
    calc ‖R n ((S n).op t (Rlim w) - T.op t (Rlim w))‖
        ≤ M * exp (max ω 0 * t) * ∫ s in (0 : ℝ)..t, ‖(R n - Rlim) (T.op s w)‖ := hd
      _ ≤ B * (T₀ * δ₁) := mul_le_mul hBt hint_le
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _) hB_nn
      _ = (B * T₀) * δ₁ := by ring
      _ < (B * T₀ + 1) * δ₁ := by nlinarith
      _ = ε / 4 := by dsimp [δ₁]; field_simp [(by positivity : B * T₀ + 1 ≠ 0)]
  have ht3 : ‖R n (T.op t (Rlim w)) - Rlim (T.op t (Rlim w))‖ < ε / 4 :=
    hN₂ n hn2 (T.op t (Rlim w)) ⟨t, ht, rfl⟩
  have hfinal_split : (S n).op t x - T.op t x =
      ((S n).op t - T.op t) (x - y) + ((S n).op t y - T.op t y) := by
    simp only [sub_apply, map_sub]; abel
  calc ‖(S n).op t x - T.op t x‖
      ≤ ‖((S n).op t - T.op t) (x - y)‖ + ‖(S n).op t y - T.op t y‖ := by
        rw [hfinal_split]; exact norm_add_le _ _
    _ < ε / 4 + (ε / 4 + ε / 4 + ε / 4) := by
        refine add_lt_add ht0 ?_
        rw [hsplit]
        linarith [norm_add_le
          ((S n).op t (Rlim (Rlim w) - R n (Rlim w)) +
            R n ((S n).op t (Rlim w) - T.op t (Rlim w)))
          (R n (T.op t (Rlim w)) - Rlim (T.op t (Rlim w))),
          norm_add_le
          ((S n).op t (Rlim (Rlim w) - R n (Rlim w)))
          (R n ((S n).op t (Rlim w) - T.op t (Rlim w)))]
    _ = ε := by ring

end TrotterKatoTheory

end OptimizationDynamics.Dynamics.TrotterKato
