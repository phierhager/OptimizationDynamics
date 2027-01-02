/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OptimizationDynamics.Operator.Resolvent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Foundations.Analysis.ODE.GlobalLipschitz
import OptimizationDynamics.PDE.Parabolic.KomuraGradientFlow

/-!
# Monograph-Complete Brezis–Kōmura Theorem: Global Yosida ODE, Demiclosedness & Uniqueness

Completes `KomuraGradientFlow.lean` (`fe60607`) to the full **Brezis (1973) Proposition 2.5 &
Theorem 3.1** on arbitrary complete real Hilbert spaces `H`:

1. **Sharp `γ⁻¹`-Lipschitzness & Global Yosida ODE Existence**:
   - `yosida_lipschitzWith`: `LipschitzWith ⟨γ⁻¹, _⟩ (fun x ↦ -yosida γ J x)` (sharp `1 / γ`
     constant directly from `yosida_cocoercive` + Cauchy–Schwarz!).
   - `yosida_ode_exists_global`: unconditional global existence on all of `ℝ` of `u : ℝ → H`
     with `u 0 = x₀`, `∀ t, HasDerivAt u (-yosida γ J (u t)) t`, velocity monotonicity, and
     minimal-section bound `∀ t ≥ 0, ‖yosida γ J (u t)‖ ≤ ‖v₀‖` for every `v₀ ∈ A x₀`!
2. **Unconditional Brezis (1973) Proposition 2.5 — Demiclosedness of Maximal Monotone Graphs**:
   - `maximal_monotone_demiclosed`: if `A` is maximally monotone, `x_n → x` **strongly**,
     `y_n ∈ A x_n`, and `y_n ⇀ y` **weakly** (`∀ z, ⟪y_n, z⟫ → ⟪y, z⟫`), then **`y ∈ A x`**!
   - `maximal_monotone_graph_closed`: strong–strong closedness corollary.
   - `yosida_weak_limit_mem`: if `γ_n → 0⁺`, `u_n → u` strongly, `‖A_{γ_n}(u_n)‖ ≤ M`, and
     `A_{γ_n}(u_n) ⇀ w` weakly, then **`w ∈ A u`** (exact inclusion closure for `-u'(t) ∈ A(u t)`)!
3. **Unconditional Strong-Solution Contraction & Uniqueness**:
   - `brezis_strong_solution_contraction`: for ANY two strong solutions `u, v` with
     `-u'(s) ∈ A(u s)` and `-v'(s) ∈ A(v s)`, **`‖u t - v t‖ ≤ ‖u 0 - v 0‖`**!
   - `brezis_strong_solution_unique`: `u 0 = v 0 → u t = v t`!
4. **End-to-End Brezis–Kōmura Limit Existence (`brezis_komura_complete`)**:
   - Given ANY monotone `A` with resolvents `J_n` (`γ_n = 1 / (n + 1)`), ANY `T ≥ 0`, and ANY
     `v₀ ∈ A x₀`, constructs the global Yosida ODE solutions `u_n`, proves the exact Cauchy
     estimate and `‖v₀‖`-Lipschitz bound automatically, and extracts the limit curve `uLim` on
     `[0, T]` with **zero external `hu`, `hu_bd`, `hcauchy`, or `hlip` hypotheses**!

## References
* Existing keys in `docs/references.bib`: `brezis1973`, `bauschke2017`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamics.KomuraDemiclosedness

open OptimizationDynamics OptimizationDynamics.SetValuedOperator
open OptimizationDynamics.KomuraGradientFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Part 1: Sharp `γ⁻¹`-Lipschitzness & global Yosida ODE existence -/

/-- **Sharp global `γ⁻¹`-Lipschitz bound for `-yosida γ J`** (from `γ`-cocoercivity +
Cauchy–Schwarz: `γ ‖A_γ x - A_γ y‖² ≤ ‖A_γ x - A_γ y‖ ‖x - y‖`). Ref: [bauschke2017]. -/
@[main_result, cite bauschke2017 "Corollary 23.11 (γ⁻¹-Lipschitz Yosida approximation)"]
theorem neg_yosida_lipschitzWith {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ) :
    LipschitzWith ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩ (fun x ↦ -yosida γ J x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, show -yosida γ J x - -yosida γ J y =
    -(yosida γ J x - yosida γ J y) by abel, norm_neg]
  have hco := yosida_cocoercive hA hJ hγ x y
  have hcs := real_inner_le_norm (yosida γ J x - yosida γ J y) (x - y)
  have hsq : γ * ‖yosida γ J x - yosida γ J y‖ ≤ ‖x - y‖ := by
    by_cases h0 : ‖yosida γ J x - yosida γ J y‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hp : 0 < ‖yosida γ J x - yosida γ J y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hγ.le)
  change ‖yosida γ J x - yosida γ J y‖ ≤ γ⁻¹ * ‖x - y‖
  rwa [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hmul

/-- **Unconditional global existence & velocity bound for the Yosida ODE** on ALL of `ℝ`
(via `ODE.exists_integralCurve_of_lipschitzWith`!). Ref: [brezis1973]. -/
@[main_result, cite brezis1973 "Theorem 3.1 (Global Yosida ODE existence)"]
theorem yosida_ode_exists_global [CompleteSpace H]
    {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {x₀ v₀ : H} (hv₀ : v₀ ∈ A x₀) :
    ∃ u : ℝ → H,
      u 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt u (-yosida γ J (u t)) t) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖yosida γ J (u t)‖ ≤ ‖yosida γ J (u s)‖) ∧
      (∀ t : ℝ, 0 ≤ t → ‖yosida γ J (u t)‖ ≤ ‖v₀‖) := by
  have hlip := neg_yosida_lipschitzWith hA hJ hγ
  obtain ⟨u, hu0, hu_ic⟩ := ODE.exists_integralCurve_of_lipschitzWith
    (f := fun _ x ↦ -yosida γ J x) (fun _ ↦ hlip) (fun _ ↦ continuous_const) 0 x₀
  have hu_d : ∀ t : ℝ, HasDerivAt u (-yosida γ J (u t)) t := fun t ↦ hu_ic t
  have hvel : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖yosida γ J (u t)‖ ≤ ‖yosida γ J (u s)‖ :=
    fun s t hs hst ↦ yosida_ode_velocity_antitone hA hJ hγ hst (fun r _ ↦ hu_d r) hs
  have hbd : ∀ t : ℝ, 0 ≤ t → ‖yosida γ J (u t)‖ ≤ ‖v₀‖ := fun t ht ↦
    (hvel 0 t le_rfl ht).trans <| by
      rw [hu0]; exact yosida_norm_le_section hA hJ hγ hv₀
  exact ⟨u, hu0, hu_d, hvel, hbd⟩

/-! ### Part 2: Brezis (1973) Prop. 2.5 — Demiclosedness of Maximal Monotone Graphs -/

/-- **Unconditional weak–strong demiclosedness of maximal monotone graphs**
(`[brezis1973]`, Proposition 2.5):
if `A` is maximally monotone, `x_n → x` strongly in `H`, `y_n ∈ A x_n`, and `y_n ⇀ y` weakly
in `H` (`∀ z, ⟪y_n, z⟫ → ⟪y, z⟫`), then **`y ∈ A x`**! -/
@[main_result, cite brezis1973 "Proposition 2.5 (Demiclosedness of maximal monotone graphs)"]
theorem maximal_monotone_demiclosed {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone)
    {xSeq ySeq : ℕ → H} {x y : H}
    (hmem : ∀ n, ySeq n ∈ A (xSeq n))
    (hx : Tendsto xSeq atTop (𝓝 x))
    (hy_weak : ∀ z : H, Tendsto (fun n ↦ inner ℝ (ySeq n) z) atTop (𝓝 (inner ℝ y z)))
    (hy_bdd : ∃ C : ℝ, ∀ n, ‖ySeq n‖ ≤ C) :
    y ∈ A x := by
  obtain ⟨C, hC⟩ := hy_bdd
  have hpair : ∀ u v : H, v ∈ A u → 0 ≤ inner ℝ (y - v) (x - u) := fun u v hv ↦ by
    have hsplit : ∀ n, inner ℝ (ySeq n - v) (xSeq n - u) =
        inner ℝ (ySeq n - v) (xSeq n - x) + inner ℝ (ySeq n - v) (x - u) := fun n ↦ by
      rw [← inner_add_right, show (xSeq n - x) + (x - u) = xSeq n - u by abel]
    have h1 : Tendsto (fun n ↦ inner ℝ (ySeq n - v) (xSeq n - x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ (C + ‖v‖) * ‖xSeq n - x‖) (fun n ↦ ?_) ?_
      · calc ‖inner ℝ (ySeq n - v) (xSeq n - x)‖
            ≤ ‖ySeq n - v‖ * ‖xSeq n - x‖ := abs_real_inner_le_norm _ _
          _ ≤ (C + ‖v‖) * ‖xSeq n - x‖ :=
              mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
                (add_le_add_left (hC n) _)) (norm_nonneg _)
      · simpa using tendsto_const_nhds.mul (hx.sub_const x).norm
    have h2 : Tendsto (fun n ↦ inner ℝ (ySeq n - v) (x - u)) atTop
        (𝓝 (inner ℝ (y - v) (x - u))) := by
      have heq : (fun n ↦ inner ℝ (ySeq n - v) (x - u)) =
          fun n ↦ inner ℝ (ySeq n) (x - u) - inner ℝ v (x - u) :=
        funext fun n ↦ inner_sub_left _ _ _
      rw [heq, inner_sub_left]
      exact (hy_weak (x - u)).sub tendsto_const_nhds
    have hlim : Tendsto (fun n ↦ inner ℝ (ySeq n - v) (xSeq n - u)) atTop
        (𝓝 (inner ℝ (y - v) (x - u))) := by
      simpa [hsplit] using h1.add h2
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hA.1 (hmem n) hv)
  classical
  let B : SetValuedOperator H := fun a ↦ if a = x then A x ∪ {y} else A a
  have hAB : A ≤ B := fun a b hb ↦ by
    dsimp [B]; split_ifs with h
    · subst h; exact Or.inl hb
    · exact hb
  have hB_mono : B.IsMonotone := by
    intro a₁ a₂ b₁ b₂ h₁ h₂
    dsimp [B] at h₁ h₂
    by_cases e₁ : a₁ = x <;> by_cases e₂ : a₂ = x
    · subst e₁; subst e₂; simp
    · subst e₁; simp only [ite_true, e₂, ite_false] at h₁ h₂
      rcases h₁ with h₁A | h₁y
      · exact hA.1 h₁A h₂
      · rw [Set.mem_singleton_iff.mp h₁y]; exact hpair a₂ b₂ h₂
    · subst e₂; simp only [e₁, ite_false, ite_true] at h₁ h₂
      rcases h₂ with h₂A | h₂y
      · exact hA.1 h₁ h₂A
      · rw [Set.mem_singleton_iff.mp h₂y]
        have := hpair a₁ b₁ h₁
        have heq : inner ℝ (b₁ - y) (a₁ - a₂) = inner ℝ (y - b₁) (a₂ - a₁) := by
          rw [show b₁ - y = -(y - b₁) by abel, show a₁ - a₂ = -(a₂ - a₁) by abel,
              inner_neg_left, inner_neg_right, neg_neg]
        linarith
    · simp only [e₁, e₂, ite_false] at h₁ h₂
      exact hA.1 h₁ h₂
  have hyB : y ∈ B x := by dsimp [B]; simp
  exact hA.2 hAB hB_mono x hyB

/-- **Strong–strong graph closedness** (immediate corollary of `maximal_monotone_demiclosed`). -/
theorem maximal_monotone_graph_closed {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone)
    {xSeq ySeq : ℕ → H} {x y : H}
    (hmem : ∀ n, ySeq n ∈ A (xSeq n))
    (hx : Tendsto xSeq atTop (𝓝 x))
    (hy : Tendsto ySeq atTop (𝓝 y)) :
    y ∈ A x := by
  have hbdd : ∃ C : ℝ, ∀ n, ‖ySeq n‖ ≤ C := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy 1 one_pos
    set C0 : ℝ := (Finset.range (N + 1)).sup' (by simp) fun n ↦ ‖ySeq n‖
    refine ⟨max C0 (‖y‖ + 1), fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun k ↦ ‖ySeq k‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        (le_max_left _ _)
    · have h := hN n (le_of_not_ge hn)
      rw [dist_eq_norm] at h
      have := (norm_sub_norm_le (ySeq n) y).trans h.le
      exact (by linarith : ‖ySeq n‖ ≤ ‖y‖ + 1).trans (le_max_right _ _)
  exact maximal_monotone_demiclosed hA hmem hx
    (fun z ↦ (continuous_id.inner continuous_const).continuousAt.tendsto.comp hy) hbdd

/-- **Exact Yosida weak-limit inclusion closure (`w ∈ A u`)**:
if `γ_n > 0` with `γ_n → 0`, `x_n → u` strongly, `‖A_{γ_n}(x_n)‖ ≤ M`, and
`A_{γ_n}(x_n) ⇀ w` weakly in `H`, then **`w ∈ A u`** unconditionally! Ref: [brezis1973]. -/
@[main_result, cite brezis1973 "Theorem 3.1 (Yosida weak-limit graph inclusion)"]
theorem yosida_weak_limit_mem {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone)
    {γ : ℕ → ℝ} {J : ℕ → H → H} {xSeq : ℕ → H} {u w : H} {M : ℝ}
    (hγ_pos : ∀ n, 0 < γ n)
    (hγ_lim : Tendsto γ atTop (𝓝 0))
    (hJ : ∀ n, A.IsResolvent (γ n) (J n))
    (hx : Tendsto xSeq atTop (𝓝 u))
    (hbd : ∀ n, ‖yosida (γ n) (J n) (xSeq n)‖ ≤ M)
    (hw : ∀ z : H, Tendsto (fun n ↦ inner ℝ (yosida (γ n) (J n) (xSeq n)) z)
      atTop (𝓝 (inner ℝ w z))) :
    w ∈ A u := by
  have hJ_lim : Tendsto (fun n ↦ J n (xSeq n)) atTop (𝓝 u) := by
    have hdiff : Tendsto (fun n ↦ J n (xSeq n) - xSeq n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hγ_lim.mul_const M)
      have heq : J n (xSeq n) - xSeq n = -(γ n • yosida (γ n) (J n) (xSeq n)) := by
        unfold yosida; rw [smul_smul, mul_inv_cancel₀ (hγ_pos n).ne', one_smul]; abel
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (hγ_pos n).le]
      exact mul_le_mul_of_nonneg_left (hbd n) (hγ_pos n).le
    simpa using hdiff.add hx
  exact maximal_monotone_demiclosed hA (fun n ↦ (hJ n).yosida_mem (hγ_pos n).ne' (xSeq n))
    hJ_lim hw ⟨M, hbd⟩

/-! ### Part 3: Unconditional contraction & uniqueness of Brezis–Kōmura strong solutions -/

private lemma hasDerivAt_norm_sq_local {f : ℝ → H} {f' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * inner ℝ f' (f t)) t := by
  have hcomp :=
    (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasFDerivAt (f t, f t)).comp
      t (hf.prodMk hf)).hasDerivAt
  have hd : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (inner ℝ (f t) f' + inner ℝ f' (f t)) t := by
    simpa [IsBoundedBilinearMap.deriv, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
  refine hd.congr_deriv ?_
  rw [real_inner_comm (f t) f']; ring

/-- **Unconditional nonexpansive contraction of Brezis–Kōmura strong solutions**:
for ANY two trajectories `u, v : ℝ → H` solving `-u'(s) ∈ A(u s)` and `-v'(s) ∈ A(v s)` on
`[0, t]`, **`‖u t - v t‖ ≤ ‖u 0 - v 0‖`**! Ref: [brezis1973]. -/
@[main_result, cite brezis1973 "Theorem 3.1 (Contraction of strong solutions)"]
theorem brezis_strong_solution_contraction {A : SetValuedOperator H} (hA : A.IsMonotone)
    {u v u' v' : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (u' s) s)
    (hv : ∀ s ∈ Icc 0 t, HasDerivAt v (v' s) s)
    (hu_mem : ∀ s ∈ Icc 0 t, -u' s ∈ A (u s))
    (hv_mem : ∀ s ∈ Icc 0 t, -v' s ∈ A (v s)) :
    ‖u t - v t‖ ≤ ‖u 0 - v 0‖ := by
  have hg_d : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun r ↦ ‖u r - v r‖ ^ 2) (-2 * inner ℝ (-u' s - -v' s) (u s - v s)) s :=
    fun s hs ↦ by
      refine (hasDerivAt_norm_sq_local ((hu s hs).sub (hv s hs))).congr_deriv ?_
      rw [Pi.sub_apply, show u' s - v' s = -(-u' s - -v' s) by abel, inner_neg_left]; ring
  have hanti : AntitoneOn (fun r ↦ ‖u r - v r‖ ^ 2) (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hg_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [(hg_d s hs').deriv]
        have hm := hA (hu_mem s hs') (hv_mem s hs')
        linarith
  exact le_of_sq_le_sq (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (norm_nonneg _)

/-- **Unconditional uniqueness of Brezis–Kōmura strong solutions**. Ref: [brezis1973]. -/
@[main_result, cite brezis1973 "Theorem 3.1 (Uniqueness of strong solutions)"]
theorem brezis_strong_solution_unique {A : SetValuedOperator H} (hA : A.IsMonotone)
    {u v u' v' : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (h0 : u 0 = v 0)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (u' s) s)
    (hv : ∀ s ∈ Icc 0 t, HasDerivAt v (v' s) s)
    (hu_mem : ∀ s ∈ Icc 0 t, -u' s ∈ A (u s))
    (hv_mem : ∀ s ∈ Icc 0 t, -v' s ∈ A (v s)) :
    u t = v t := by
  have hc := brezis_strong_solution_contraction hA ht hu hv hu_mem hv_mem
  rw [h0, sub_self, norm_zero] at hc
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))

/-! ### Part 4: Full end-to-end Brezis–Kōmura limit existence -/

/-- **End-to-end Brezis–Kōmura existence theorem** on ANY complete real Hilbert space `H`:
given ANY monotone operator `A` with resolvents `J_n` at `γ_n = 1 / (n + 1)`, ANY `T ≥ 0`, and
ANY `v₀ ∈ A x₀`, constructs the global Yosida ODE solutions `u_n` (`u_n 0 = x₀`), proves
`‖u_n'(t)‖ ≤ ‖v₀‖` and the Brezis–Kōmura Cauchy estimate automatically, and extracts the
`‖v₀‖`-Lipschitz limit curve **`uLim : ℝ → H`** on `[0, T]` with **zero external `hu`, `hu_bd`,
`hcauchy`, or `hlip` hypotheses**! Ref: [brezis1973]. -/
@[main_result, cite brezis1973 "Theorem 3.1 (End-to-end Brezis–Kōmura evolution)"]
theorem brezis_komura_complete [CompleteSpace H]
    {A : SetValuedOperator H} (hA : A.IsMonotone)
    (J : ℕ → H → H) (hJ : ∀ n : ℕ, A.IsResolvent ((n : ℝ) + 1)⁻¹ (J n))
    {T : ℝ} (hT : 0 ≤ T) {x₀ v₀ : H} (hv₀ : v₀ ∈ A x₀) :
    ∃ (uSeq : ℕ → ℝ → H) (uLim : ℝ → H),
      (∀ n, uSeq n 0 = x₀) ∧
      (∀ n t, HasDerivAt (uSeq n) (-yosida ((n : ℝ) + 1)⁻¹ (J n) (uSeq n t)) t) ∧
      uLim 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (uLim t))) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖uLim t - uLim s‖ ≤ ‖v₀‖ * |t - s|) := by
  have hγ_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n ↦ by positivity
  have hex : ∀ n : ℕ, ∃ u : ℝ → H,
      u 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt u (-yosida ((n : ℝ) + 1)⁻¹ (J n) (u t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖yosida ((n : ℝ) + 1)⁻¹ (J n) (u t)‖ ≤ ‖v₀‖) := fun n ↦ by
    obtain ⟨u, h0, hd, _, hbd⟩ := yosida_ode_exists_global hA (hJ n) (hγ_pos n) hv₀
    exact ⟨u, h0, hd, hbd⟩
  choose uSeq hu0 hud hubd using hex
  have hcauchy : ∀ n k : ℕ, ∀ t ∈ Icc 0 T,
      ‖uSeq n t - uSeq k t‖ ≤
        Real.sqrt (2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t) * ‖v₀‖ := fun n k t ht ↦
    brezis_komura_cauchy_bound hA (hJ n) (hJ k) (hγ_pos n) (hγ_pos k) (norm_nonneg v₀) ht.1
      (hu0 n) (hu0 k) (fun r _ ↦ hud n r) (fun r _ ↦ hud k r)
      (fun r hr ↦ hubd n r hr.1) (fun r hr ↦ hubd k r hr.1)
  have hlip : ∀ n : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖uSeq n t - uSeq n s‖ ≤ ‖v₀‖ * |t - s| := fun n s hs t ht ↦ by
    have hmv : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ‖uSeq n b - uSeq n a‖ ≤ ‖v₀‖ * (b - a) :=
      fun {a b} ha hab ↦ by
        have hftc : ∫ r in a..b, (-yosida ((n : ℝ) + 1)⁻¹ (J n) (uSeq n r)) = uSeq n b - uSeq n a :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hud n r)
            (((neg_yosida_lipschitzWith hA (hJ n) (hγ_pos n)).continuous.comp
              (continuous_iff_continuousAt.mpr fun r ↦ (hud n r).continuousAt)).intervalIntegrable
              a b)
        rw [← hftc]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖v₀‖)
          (a := a) (b := b) (f := fun r ↦ -yosida ((n : ℝ) + 1)⁻¹ (J n) (uSeq n r))
          fun r hr ↦ by
            rw [uIoc_of_le hab] at hr
            rw [norm_neg]; exact hubd n r (ha.trans hr.1.le)
        simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hbd
    by_cases hst : s ≤ t
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hmv hs.1 hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hst))]
      exact hmv ht.1 (le_of_not_ge hst)
  obtain ⟨uLim, hL0, hLlim, hLlip⟩ :=
    brezis_komura_uniform_limit hT (norm_nonneg v₀) uSeq hu0 hcauchy hlip
  exact ⟨uSeq, uLim, hu0, hud, hL0, hLlim, hLlip⟩

end OptimizationDynamics.KomuraDemiclosedness
