/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.Semilinear
public import OptimizationDynamics.OptimalControl.Hyperbolic
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev

/-!
# Concrete spatial Sobolev parabolic, semilinear heat, and hyperbolic wave PDE control

Connects the `(n + 1)`-dimensional bounded-box Sobolev spaces `BoxH1Zero a b` and
`BoxH1 a b` (`OptimizationDynamics.PDE.Elliptic.BoxSobolev`) to the variational
parabolic, semilinear parabolic, and hyperbolic wave optimal-control frameworks:

1. **Density & injectivity of Sobolev embeddings on boxes**: Using smooth
   `Real.smoothTransition` box cutoffs and smooth approximation
   (`UniformContinuous.exists_contDiff_dist_le`), we prove `DenseRange (h1ZeroVal a b)`,
   `DenseRange (h1Val a b)`, and (via `boxH1_green_identity`) injectivity of both
   `h1ZeroVal a b` and `h1Val a b`.
2. **Concrete spatial Dirichlet & Robin heat PDE optimal control** (`24.04`):
   weak parabolic state existence, backward parabolic adjoint, existence/uniqueness,
   and first-order variational-inequality optimality over arbitrary closed convex `K ⊆ U`.
3. **Semilinear parabolic heat PDE well-posedness & differentiable control** (`24.04`):
   multidimensional Lipschitz-Nemytskii semilinear heat equation on `BoxH1Zero a b`
   (existence, uniqueness, global stability) plus `C¹` semilinear parabolic tracking
   objective Fréchet derivative and backward-adjoint optimality VI.
4. **Concrete spatial Dirichlet & Robin wave PDE optimal control** (`24.05`):
   weak damped/conservative wave energy-space solutions, backward wave adjoints,
   existence/uniqueness, and optimality VIs on arbitrary closed convex `K ⊆ U`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic
open OptimizationDynamics.PDE.Hyperbolic
open scoped InnerProductSpace BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.SobolevEvolution

section BoxDensityAndInjectivity

variable {n : ℕ} (a b : Fin (n + 1) → ℝ)

private def smoothCut1D (l₁ l₂ r₁ r₂ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - l₁) / (l₂ - l₁)) *
    Real.smoothTransition ((r₂ - t) / (r₂ - r₁))

private lemma smoothCut1D_nonneg (l₁ l₂ r₁ r₂ t : ℝ) :
    0 ≤ smoothCut1D l₁ l₂ r₁ r₂ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma smoothCut1D_le_one (l₁ l₂ r₁ r₂ t : ℝ) :
    smoothCut1D l₁ l₂ r₁ r₂ t ≤ 1 := by
  dsimp [smoothCut1D]
  nlinarith [Real.smoothTransition.nonneg ((t - l₁) / (l₂ - l₁)),
    Real.smoothTransition.le_one ((t - l₁) / (l₂ - l₁)),
    Real.smoothTransition.nonneg ((r₂ - t) / (r₂ - r₁)),
    Real.smoothTransition.le_one ((r₂ - t) / (r₂ - r₁))]

private lemma smoothCut1D_eq_one {l₁ l₂ r₁ r₂ t : ℝ} (hl : l₁ < l₂) (hr : r₁ < r₂)
    (ht : t ∈ Icc l₂ r₁) : smoothCut1D l₁ l₂ r₁ r₂ t = 1 := by
  dsimp [smoothCut1D]
  have h1 : 1 ≤ (t - l₁) / (l₂ - l₁) :=
    (one_le_div (sub_pos.mpr hl)).mpr (by linarith [ht.1])
  have h2 : 1 ≤ (r₂ - t) / (r₂ - r₁) :=
    (one_le_div (sub_pos.mpr hr)).mpr (by linarith [ht.2])
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma smoothCut1D_eq_zero_of_not_Ioo {l₁ l₂ r₁ r₂ t : ℝ} (hl : l₁ < l₂) (hr : r₁ < r₂)
    (ht : t ∉ Ioo l₁ r₂) : smoothCut1D l₁ l₂ r₁ r₂ t = 0 := by
  dsimp [smoothCut1D]
  by_cases h1 : t ≤ l₁
  · have hn : (t - l₁) / (l₂ - l₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hl).le
    rw [Real.smoothTransition.zero_of_nonpos hn, zero_mul]
  · have h2 : r₂ ≤ t := by
      by_contra hlt; push Not at h1 hlt; exact ht ⟨h1, hlt⟩
    have hn : (r₂ - t) / (r₂ - r₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hr).le
    rw [Real.smoothTransition.zero_of_nonpos hn, mul_zero]

private lemma contDiff_smoothCut1D (l₁ l₂ r₁ r₂ : ℝ) :
    ContDiff ℝ (1 : ℕ∞) (smoothCut1D l₁ l₂ r₁ r₂) := by
  dsimp [smoothCut1D]
  refine (Real.smoothTransition.contDiff.comp ?_).mul
    (Real.smoothTransition.contDiff.comp ?_)
  · exact (contDiff_id.sub contDiff_const).div_const (l₂ - l₁)
  · exact (contDiff_const.sub contDiff_id).div_const (r₂ - r₁)

private def smoothBoxCut (δ : ℝ) (x : BoxSpace n) : ℝ :=
  ∏ j : Fin (n + 1), smoothCut1D (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j)

private lemma smoothBoxCut_mem_Icc (δ : ℝ) (x : BoxSpace n) :
    0 ≤ smoothBoxCut a b δ x ∧ smoothBoxCut a b δ x ≤ 1 := by
  have hprod : ∀ s : Finset (Fin (n + 1)),
      0 ≤ ∏ j ∈ s, smoothCut1D (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j) ∧
      ∏ j ∈ s, smoothCut1D (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j) ≤ 1 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => norm_num
    | cons j s hj ih =>
      rw [Finset.prod_cons]
      have h0 := smoothCut1D_nonneg (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j)
      have h1 := smoothCut1D_le_one (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j)
      exact ⟨mul_nonneg h0 ih.1, by nlinarith [ih.1, ih.2]⟩
  exact hprod Finset.univ

private lemma smoothBoxCut_eq_one {δ : ℝ} (hδ : 0 < δ) {x : BoxSpace n}
    (hx : ∀ j, x j ∈ Ioo (a j + δ) (b j - δ)) : smoothBoxCut a b δ x = 1 :=
  Finset.prod_eq_one fun j _ ↦ smoothCut1D_eq_one (by linarith) (by linarith)
    ⟨(hx j).1.le, (hx j).2.le⟩

private lemma contDiff_smoothBoxCut (δ : ℝ) : ContDiff ℝ (1 : ℕ∞) (smoothBoxCut a b δ) := by
  have hprod : ∀ s : Finset (Fin (n + 1)), ContDiff ℝ (1 : ℕ∞) fun x : BoxSpace n ↦
      ∏ j ∈ s, smoothCut1D (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using contDiff_const (c := (1 : ℝ))
    | cons j s hj ih =>
      have heq : (fun x : BoxSpace n ↦ ∏ k ∈ Finset.cons j s hj,
          smoothCut1D (a k + δ / 2) (a k + δ) (b k - δ) (b k - δ / 2) (x k)) =
          fun x ↦ smoothCut1D (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j) *
            ∏ k ∈ s, smoothCut1D (a k + δ / 2) (a k + δ) (b k - δ) (b k - δ / 2) (x k) :=
        funext fun x ↦ Finset.prod_cons hj
      rw [heq]
      exact ((contDiff_smoothCut1D _ _ _ _).comp (EuclideanSpace.proj j).contDiff).mul ih
  exact hprod Finset.univ

private lemma tsupport_smoothBoxCut_subset {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ j, 4 * δ ≤ b j - a j) :
    tsupport (smoothBoxCut a b δ) ⊆ boxDomain a b := by
  have hsub : Function.support (smoothBoxCut a b δ) ⊆
      {x : BoxSpace n | ∀ j, x j ∈ Icc (a j + δ / 2) (b j - δ / 2)} := by
    intro x hx j
    by_contra hnot
    have hnotIoo : x j ∉ Ioo (a j + δ / 2) (b j - δ / 2) := fun hm ↦
      hnot ⟨hm.1.le, hm.2.le⟩
    have h0 : smoothCut1D (a j + δ / 2) (a j + δ) (b j - δ) (b j - δ / 2) (x j) = 0 :=
      smoothCut1D_eq_zero_of_not_Ioo (by linarith) (by linarith) hnotIoo
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  have hcl : IsClosed {x : BoxSpace n | ∀ j, x j ∈ Icc (a j + δ / 2) (b j - δ / 2)} := by
    have heq : {x : BoxSpace n | ∀ j, x j ∈ Icc (a j + δ / 2) (b j - δ / 2)} =
        ⋂ j : Fin (n + 1), (fun x : BoxSpace n ↦ x j) ⁻¹' Icc (a j + δ / 2) (b j - δ / 2) := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous
  refine (closure_minimal hsub hcl).trans fun x hx j ↦ ?_
  have hj := hx j
  have hs := hsmall j
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

private lemma box_inner_measure_sub_norm_lt (hab : ∀ j, a j < b j)
    (g : Lp ℝ 2 (boxMeasure a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (∀ j, 4 * δ ≤ b j - a j) ∧
      let innerBox := {x : BoxSpace n | ∀ j, x j ∈ Ioo (a j + δ) (b j - δ)}
      let gInd : BoxSpace n → ℝ := (boxDomain a b).indicator (g : BoxSpace n → ℝ)
      ∫ x, ((boxDomain a b \ innerBox).indicator (fun z ↦ gInd z ^ 2) x) < ε ^ 2 := by
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let minLen : ℝ := Finset.univ.inf' hne (fun j ↦ b j - a j)
  have hminLen : 0 < minLen := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ sub_pos.mpr (hab j)
  let δ : ℕ → ℝ := fun k ↦ minLen / (4 * ((k : ℝ) + 2))
  let innerBox : ℕ → Set (BoxSpace n) :=
    fun k ↦ {x : BoxSpace n | ∀ j, x j ∈ Ioo (a j + δ k) (b j - δ k)}
  let gInd : BoxSpace n → ℝ := (boxDomain a b).indicator (g : BoxSpace n → ℝ)
  have hmem_ind : MemLp gInd 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_boxDomain a b)).mpr (Lp.memLp g)
  have hint_sq : Integrable (fun x ↦ gInd x ^ 2) volume := hmem_ind.integrable_sq
  let F : ℕ → BoxSpace n → ℝ := fun k x ↦
    (boxDomain a b \ innerBox k).indicator (fun z ↦ gInd z ^ 2) x
  have hmeas_in : ∀ k, MeasurableSet (innerBox k) := fun k ↦ by
    have heq : innerBox k = ⋂ j : Fin (n + 1),
        (fun x : BoxSpace n ↦ x j) ⁻¹' Ioo (a j + δ k) (b j - δ k) := by ext x; simp [innerBox]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Ioo.preimage (EuclideanSpace.proj j).continuous.measurable
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) volume := fun k ↦
    hint_sq.aestronglyMeasurable.indicator ((measurableSet_boxDomain a b).diff (hmeas_in k))
  have hF_bnd : ∀ k, ∀ᵐ x ∂volume, ‖F k x‖ ≤ gInd x ^ 2 := fun k ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; dsimp [F]
      by_cases hx : x ∈ boxDomain a b \ innerBox k
      · rw [indicator_of_mem hx, abs_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hx, abs_zero]; exact sq_nonneg _
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ F k x) atTop (𝓝 0) := by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ boxDomain a b
    · let margin : ℝ := Finset.univ.inf' hne (fun j ↦ min (x j - a j) (b j - x j))
      have hmargin : 0 < margin := (Finset.lt_inf'_iff hne).mpr fun j _ ↦
        lt_min (sub_pos.mpr (hx j).1) (sub_pos.mpr (hx j).2)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hmargin hminLen)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hδk : δ k < margin := by
        dsimp [δ]
        have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by have hle : (N : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith)
        have h2 : minLen * (1 / ((k : ℝ) + 2)) < margin := by
          rw [← lt_div_iff₀' hminLen]; exact h1.trans_lt hN
        have h3 : minLen / (4 * ((k : ℝ) + 2)) ≤ minLen * (1 / ((k : ℝ) + 2)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left hminLen.le (by positivity) (by linarith)
        exact h3.trans_lt h2
      have hin : x ∈ innerBox k := fun j ↦ by
        have hm : margin ≤ min (x j - a j) (b j - x j) := Finset.inf'_le _ (Finset.mem_univ j)
        exact ⟨by linarith [hδk.trans_le (hm.trans (min_le_left _ _))],
          by linarith [hδk.trans_le (hm.trans (min_le_right _ _))]⟩
      simp [F, hin]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      simp [F, hx]
  have hF_tend : Tendsto (fun k ↦ ∫ x, F k x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ gInd x ^ 2)
      hF_meas hint_sq hF_bnd hF_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_tend (ε ^ 2) (sq_pos_of_pos hε)
  have hFN : ∫ x, F N x < ε ^ 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ by
      dsimp [F]; by_cases hx : x ∈ boxDomain a b \ innerBox N <;> simp [hx, sq_nonneg])] at h
    exact h
  refine ⟨δ N, div_pos hminLen (by positivity), fun j ↦ ?_, hFN⟩
  have hmj : minLen ≤ b j - a j := Finset.inf'_le _ (Finset.mem_univ j)
  have hge : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h4 : 4 * δ N ≤ minLen := by
    dsimp [δ]
    have hne0 : (N : ℝ) + 2 ≠ 0 := by positivity
    calc 4 * (minLen / (4 * ((N : ℝ) + 2))) = minLen / ((N : ℝ) + 2) := by field_simp
      _ ≤ minLen / 1 := div_le_div_of_nonneg_left hminLen.le zero_lt_one hge
      _ = minLen := div_one _
  exact h4.trans hmj

private lemma l2_norm_sq_eq_integral_sq {f : BoxSpace n → ℝ} (hf : MemLp f 2 (boxMeasure a b)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (boxDomain a b).indicator (fun z ↦ f z ^ 2) x := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (fun x ↦ ⟪(hf.toLp f : BoxSpace n → ℝ) x, (hf.toLp f : BoxSpace n → ℝ) x⟫_ℝ) =ᵐ[
      boxMeasure a b] fun x ↦ f x ^ 2 := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  rw [integral_congr_ae hcongr]
  exact (integral_indicator (measurableSet_boxDomain a b)).symm

/-- **Density of `H¹₀(Ω)` in `L²(Ω)`** on any bounded `(n + 1)`-dimensional open box. -/
@[main_result, folklore]
theorem denseRange_h1ZeroVal (hab : ∀ j, a j < b j) : DenseRange (h1ZeroVal a b) := by
  intro g
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsmall, htail⟩ :=
    box_inner_measure_sub_norm_lt a b hab g (by positivity : 0 < ε / 3)
  let innerBox : Set (BoxSpace n) := {x : BoxSpace n | ∀ j, x j ∈ Ioo (a j + δ) (b j - δ)}
  let gInd : BoxSpace n → ℝ := (boxDomain a b).indicator (g : BoxSpace n → ℝ)
  have hmem_ind : MemLp gInd 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_boxDomain a b)).mpr (Lp.memLp g)
  have hmeas_in : MeasurableSet innerBox := by
    have heq : innerBox = ⋂ j : Fin (n + 1),
        (fun x : BoxSpace n ↦ x j) ⁻¹' Ioo (a j + δ) (b j - δ) := by ext x; simp [innerBox]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Ioo.preimage (EuclideanSpace.proj j).continuous.measurable
  let gSub : BoxSpace n → ℝ := innerBox.indicator gInd
  have hgSub_mem : MemLp gSub 2 volume := hmem_ind.indicator hmeas_in
  obtain ⟨h₀, hh₀_supp, hh₀_eLp, hh₀_cont, hh₀_mem⟩ :=
    hgSub_mem.exists_hasCompactSupport_eLpNorm_sub_le (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top
      (ε := ENNReal.ofReal (ε / 3)) ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hvol_pos : 0 < (boxMeasure a b univ).toReal := by
    have hlt : boxMeasure a b univ < ⊤ := by
      have : boxMeasure a b univ = volume (boxDomain a b) := by simp [boxMeasure]
      rw [this]
      exact (isCompact_boxClosure a b).measure_lt_top.trans_le'
        (measure_mono (boxDomain_subset_boxClosure a b))
    have hpos : 0 < volume (boxDomain a b) :=
      (isOpen_boxDomain a b).measure_pos volume ⟨WithLp.toLp 2 (fun j ↦ (a j + b j) / 2),
        fun j ↦ ⟨by linarith [hab j], by linarith [hab j]⟩⟩
    exact ENNReal.toReal_pos (by simpa [boxMeasure] using hpos.ne') hlt.ne
  let η : ℝ := (ε / 3) / Real.sqrt (boxMeasure a b univ).toReal
  have hη : 0 < η := div_pos (by positivity) (Real.sqrt_pos.mpr hvol_pos)
  obtain ⟨h₁, hh₁_cd, hh₁_dist⟩ :=
    (hh₀_supp.uniformContinuous_of_continuous hh₀_cont).exists_contDiff_dist_le hη
  let φ_fun : BoxSpace n → ℝ := fun x ↦ smoothBoxCut a b δ x * h₁ x
  have hφ_cd : ContDiff ℝ (1 : ℕ∞) φ_fun :=
    (contDiff_smoothBoxCut a b δ).mul (hh₁_cd.of_le (by exact_mod_cast le_top))
  have hφ_supp : tsupport φ_fun ⊆ boxDomain a b := by
    have hsub : Function.support φ_fun ⊆ Function.support (smoothBoxCut a b δ) :=
      fun x hx h0 ↦ hx (by simp [φ_fun, h0])
    exact (closure_mono hsub).trans (tsupport_smoothBoxCut_subset a b hδ hsmall)
  let φ : c1cSubmodule a b := ⟨φ_fun, hφ_cd, hφ_supp⟩
  refine ⟨embedC1cH1Zero a b φ, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hcut_gSub : ∀ x : BoxSpace n, smoothBoxCut a b δ x * gSub x = gSub x := fun x ↦ by
    by_cases hx : x ∈ innerBox
    · rw [smoothBoxCut_eq_one a b hδ hx, one_mul]
    · simp [gSub, hx]
  have hφ_Lp := memLp_box_of_continuous a b hφ_cd.continuous
  have hgSub_box : MemLp gSub 2 (boxMeasure a b) := hgSub_mem.restrict _
  have hcut_h0_box : MemLp (fun x ↦ smoothBoxCut a b δ x * h₀ x) 2 (boxMeasure a b) :=
    memLp_box_of_continuous a b ((contDiff_smoothBoxCut a b δ).continuous.mul hh₀_cont)
  have htri : ‖h1ZeroVal a b (embedC1cH1Zero a b φ) - g‖ ≤
      ‖hφ_Lp.toLp φ_fun - hcut_h0_box.toLp (fun x ↦ smoothBoxCut a b δ x * h₀ x)‖ +
      ‖hcut_h0_box.toLp (fun x ↦ smoothBoxCut a b δ x * h₀ x) - hgSub_box.toLp gSub‖ +
      ‖hgSub_box.toLp gSub - g‖ := by
    rw [h1ZeroVal_embedC1cH1Zero]
    calc ‖hφ_Lp.toLp φ_fun - g‖
        = ‖(hφ_Lp.toLp φ_fun - hcut_h0_box.toLp _) +
            (hcut_h0_box.toLp _ - hgSub_box.toLp gSub) +
            (hgSub_box.toLp gSub - g)‖ := by congr 1; abel
      _ ≤ ‖(hφ_Lp.toLp φ_fun - hcut_h0_box.toLp _) +
            (hcut_h0_box.toLp _ - hgSub_box.toLp gSub)‖ +
            ‖hgSub_box.toLp gSub - g‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
  have hb1 : ‖hφ_Lp.toLp φ_fun - hcut_h0_box.toLp (fun x ↦ smoothBoxCut a b δ x * h₀ x)‖ <
      ε / 3 := by
    have hsq : ‖hφ_Lp.toLp φ_fun - hcut_h0_box.toLp (fun x ↦ smoothBoxCut a b δ x * h₀ x)‖ ^ 2 <
        (ε / 3) ^ 2 := by
      have heq_sub : hφ_Lp.toLp φ_fun - hcut_h0_box.toLp (fun x ↦ smoothBoxCut a b δ x * h₀ x) =
          (hφ_Lp.sub hcut_h0_box).toLp (φ_fun - fun x ↦ smoothBoxCut a b δ x * h₀ x) :=
        (MemLp.toLp_sub hφ_Lp hcut_h0_box).symm
      rw [heq_sub, l2_norm_sq_eq_integral_sq a b (hφ_Lp.sub hcut_h0_box)]
      have hfin : IsFiniteMeasure (boxMeasure a b) := by
        constructor
        have : boxMeasure a b univ = volume (boxDomain a b) := by simp [boxMeasure]
        rw [this]
        exact (isCompact_boxClosure a b).measure_lt_top.trans_le'
          (measure_mono (boxDomain_subset_boxClosure a b))
      have hint_eq : ∫ x, (boxDomain a b).indicator
          (fun z ↦ ((φ_fun - fun y ↦ smoothBoxCut a b δ y * h₀ y) z) ^ 2) x =
          ∫ x in boxDomain a b, (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2 :=
        integral_indicator (measurableSet_boxDomain a b)
      change ∫ x, (boxDomain a b).indicator
          (fun z ↦ ((φ_fun - fun y ↦ smoothBoxCut a b δ y * h₀ y) z) ^ 2) x < _
      rw [hint_eq]
      have hint_lt : ∫ x in boxDomain a b, (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2 <
          ∫ _ in boxDomain a b, η ^ 2 := by
        have hpos_diff : 0 < ∫ x in boxDomain a b,
            (η ^ 2 - (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2) := by
          have hsub_int : IntegrableOn
              (fun x ↦ η ^ 2 - (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2)
              (boxDomain a b) volume := by
            have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := hfin
            exact (integrable_const (η ^ 2)).sub ((hφ_Lp.sub hcut_h0_box).integrable_sq)
          have hpt_pos : ∀ x ∈ boxDomain a b,
              0 < η ^ 2 - (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2 := fun x _ ↦ by
            have hc := smoothBoxCut_mem_Icc a b δ x
            have hd : |h₁ x - h₀ x| < η := by simpa [Real.dist_eq] using hh₁_dist x
            have habs : |φ_fun x - smoothBoxCut a b δ x * h₀ x| < η := by
              rw [show φ_fun x - smoothBoxCut a b δ x * h₀ x =
                smoothBoxCut a b δ x * (h₁ x - h₀ x) by dsimp [φ_fun]; ring,
                abs_mul, abs_of_nonneg hc.1]
              exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans_lt hd
            have hlt_sq : (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2 < η ^ 2 := by
              nlinarith [abs_lt.mp habs, hη]
            linarith
          refine setIntegral_pos_iff_support_of_nonneg_ae
            (ae_restrict_of_forall_mem (measurableSet_boxDomain a b) fun x hx ↦
              (hpt_pos x hx).le) hsub_int |>.mpr ?_
          have hsub_supp : boxDomain a b ⊆
              Function.support (fun x ↦ η ^ 2 - (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2) :=
            fun x hx ↦ (hpt_pos x hx).ne'
          have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := hfin
          exact (show 0 < volume (boxDomain a b) by
            simpa [boxMeasure] using (ENNReal.toReal_pos_iff.mp hvol_pos).1).trans_le
            (measure_mono (Set.subset_inter hsub_supp (Subset.refl _)))
        have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := hfin
        have hsub_eq : ∫ x in boxDomain a b,
            (η ^ 2 - (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2) =
            (∫ _ in boxDomain a b, η ^ 2) -
            (∫ x in boxDomain a b, (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2) :=
          integral_sub (integrable_const (η ^ 2)) (hφ_Lp.sub hcut_h0_box).integrable_sq
        linarith
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hint_lt
      calc ∫ x in boxDomain a b, (φ_fun x - smoothBoxCut a b δ x * h₀ x) ^ 2
          < (boxMeasure a b univ).toReal * η ^ 2 := by simpa [boxMeasure] using hint_lt
        _ = (ε / 3) ^ 2 := by
            dsimp [η]; rw [div_pow, Real.sq_sqrt hvol_pos.le]; field_simp
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hb2 : ‖hcut_h0_box.toLp (fun x ↦ smoothBoxCut a b δ x * h₀ x) - hgSub_box.toLp gSub‖ ≤
      ε / 3 := by
    have hsq : ‖hcut_h0_box.toLp (fun x ↦ smoothBoxCut a b δ x * h₀ x) - hgSub_box.toLp gSub‖ ≤
        ‖(hh₀_mem.sub hgSub_mem).toLp (h₀ - gSub)‖ := by
      have h1 := (MemLp.toLp_sub hcut_h0_box hgSub_box).symm
      rw [h1]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      have hl_int : ∫ x, ⟪((hcut_h0_box.sub hgSub_box).toLp
            ((fun x ↦ smoothBoxCut a b δ x * h₀ x) - gSub) : BoxSpace n → ℝ) x,
          ((hcut_h0_box.sub hgSub_box).toLp
            ((fun x ↦ smoothBoxCut a b δ x * h₀ x) - gSub) : BoxSpace n → ℝ) x⟫_ℝ ∂boxMeasure a b =
          ∫ x in boxDomain a b, (smoothBoxCut a b δ x * h₀ x - gSub x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [(hcut_h0_box.sub hgSub_box).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, Pi.sub_apply, sq]
      have hr_int : ∫ x, ⟪((hh₀_mem.sub hgSub_mem).toLp (h₀ - gSub) : BoxSpace n → ℝ) x,
          ((hh₀_mem.sub hgSub_mem).toLp (h₀ - gSub) : BoxSpace n → ℝ) x⟫_ℝ =
          ∫ x, (h₀ x - gSub x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [(hh₀_mem.sub hgSub_mem).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, Pi.sub_apply, sq]
      rw [hl_int, hr_int]
      have hle_pt : ∫ x in boxDomain a b, (smoothBoxCut a b δ x * h₀ x - gSub x) ^ 2 ≤
          ∫ x in boxDomain a b, (h₀ x - gSub x) ^ 2 := by
        refine setIntegral_mono_on (hcut_h0_box.sub hgSub_box).integrable_sq
          ((hh₀_mem.sub hgSub_mem).restrict _).integrable_sq (measurableSet_boxDomain a b) ?_
        intro x _
        have hc := smoothBoxCut_mem_Icc a b δ x
        have heq : smoothBoxCut a b δ x * h₀ x - gSub x =
            smoothBoxCut a b δ x * (h₀ x - gSub x) := by
          rw [mul_sub, hcut_gSub]
        rw [heq, mul_pow]
        have hcsq : smoothBoxCut a b δ x ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
        nlinarith [sq_nonneg (h₀ x - gSub x)]
      exact hle_pt.trans (setIntegral_le_integral (hh₀_mem.sub hgSub_mem).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _))
    have hvol_le : ‖(hh₀_mem.sub hgSub_mem).toLp (h₀ - gSub)‖ ≤ ε / 3 := by
      have hn : ‖(hh₀_mem.sub hgSub_mem).toLp (h₀ - gSub)‖ =
          (eLpNorm (h₀ - gSub) 2 volume).toReal := by
        rw [Lp.norm_toLp]
      rw [hn]
      have hneg : eLpNorm (h₀ - gSub) 2 volume = eLpNorm (gSub - h₀) 2 volume := by
        rw [show h₀ - gSub = -(gSub - h₀) by ext x; simp, eLpNorm_neg]
      have hle : (eLpNorm (h₀ - gSub) 2 volume).toReal ≤ (ENNReal.ofReal (ε / 3)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (by rwa [hneg])
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 3)] using hle
    exact hsq.trans hvol_le
  have hb3 : ‖hgSub_box.toLp gSub - g‖ < ε / 3 := by
    have hsq : ‖hgSub_box.toLp gSub - g‖ ^ 2 < (ε / 3) ^ 2 := by
      have hdiff_eq : ∀ᵐ x ∂boxMeasure a b,
          ((hgSub_box.toLp gSub - g : Lp ℝ 2 (boxMeasure a b)) : BoxSpace n → ℝ) x =
            gSub x - (g : BoxSpace n → ℝ) x := by
        filter_upwards [Lp.coeFn_sub (hgSub_box.toLp gSub) g, hgSub_box.coeFn_toLp] with x h1 h2
        calc ((hgSub_box.toLp gSub - g : Lp ℝ 2 (boxMeasure a b)) : BoxSpace n → ℝ) x
            = (hgSub_box.toLp gSub : BoxSpace n → ℝ) x - (g : BoxSpace n → ℝ) x := h1
          _ = gSub x - (g : BoxSpace n → ℝ) x := by rw [h2]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun x ↦ ⟪((hgSub_box.toLp gSub - g : Lp ℝ 2 (boxMeasure a b)) :
            BoxSpace n → ℝ) x,
          ((hgSub_box.toLp gSub - g : Lp ℝ 2 (boxMeasure a b)) : BoxSpace n → ℝ) x⟫_ℝ)
          =ᵐ[boxMeasure a b]
          fun x ↦ (boxDomain a b \ innerBox).indicator (fun z ↦ gInd z ^ 2) x := by
        filter_upwards [hdiff_eq, ae_restrict_mem (measurableSet_boxDomain a b)] with x hx hxd
        rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
        by_cases hxi : x ∈ innerBox
        · simp [gSub, gInd, hxd, hxi]
        · have hmem : x ∈ boxDomain a b \ innerBox := ⟨hxd, hxi⟩
          simp [gSub, gInd, hxd, hxi, hmem]
      rw [integral_congr_ae hcongr]
      have hle : ∫ x in boxDomain a b,
            (boxDomain a b \ innerBox).indicator (fun z ↦ gInd z ^ 2) x ≤
          ∫ x, (boxDomain a b \ innerBox).indicator (fun z ↦ gInd z ^ 2) x :=
        setIntegral_le_integral
          ((hmem_ind.integrable_sq).indicator ((measurableSet_boxDomain a b).diff hmeas_in))
          (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ boxDomain a b \ innerBox <;> simp [hx, sq_nonneg])
      exact hle.trans_lt htail
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  linarith

/-- **Density of `H¹(Ω)` in `L²(Ω)`** on any bounded `(n + 1)`-dimensional open box. -/
theorem denseRange_h1Val (hab : ∀ j, a j < b j) : DenseRange (h1Val a b) := by
  have hcomp : h1ZeroVal a b = (h1Val a b).comp (boxH1ZeroToH1 a b) := rfl
  intro g
  refine closure_mono (fun x hx ↦ ?_) (denseRange_h1ZeroVal a b hab g)
  rcases hx with ⟨u, rfl⟩
  exact ⟨boxH1ZeroToH1 a b u, rfl⟩

/-- **Injectivity of `H¹(Ω) → L²(Ω)`** on any bounded `(n + 1)`-dimensional open box,
proved via `boxH1_green_identity` and `denseRange_h1ZeroVal`. -/
@[main_result, folklore]
theorem h1Val_injective (hab : ∀ j, a j < b j) : Function.Injective (h1Val a b) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hgrad_zero : ∀ i : Fin (n + 1), h1Grad a b i u = 0 := fun i ↦ by
    have horth : ∀ w : Lp ℝ 2 (boxMeasure a b), ⟪h1Grad a b i u, w⟫_ℝ = 0 := fun w ↦ by
      have hcl : IsClosed {z : Lp ℝ 2 (boxMeasure a b) | ⟪h1Grad a b i u, z⟫_ℝ = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      refine (denseRange_h1ZeroVal a b hab).induction_on w hcl fun v ↦ ?_
      have hgreen := boxH1_green_identity a b hab i u (boxH1ZeroToH1 a b v)
      have htr := trace_boxH1Zero_eq_zero a b hab i v
      rw [htr.1, htr.2, inner_zero_right, inner_zero_right, sub_self, hu, inner_zero_left,
        add_zero] at hgreen
      exact hgreen
    have hself := horth (h1Grad a b i u)
    exact inner_self_eq_zero.mp hself
  have hn : ‖u‖ ^ 2 = 0 := by
    rw [boxH1_norm_sq, hu, norm_zero]
    simp [hgrad_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- **Injectivity of `H¹₀(Ω) → L²(Ω)`** on any bounded `(n + 1)`-dimensional open box. -/
theorem h1ZeroVal_injective (hab : ∀ j, a j < b j) : Function.Injective (h1ZeroVal a b) := by
  intro u v huv
  have h := h1Val_injective a b hab (show h1Val a b (boxH1ZeroToH1 a b u) =
    h1Val a b (boxH1ZeroToH1 a b v) from huv)
  exact Subtype.ext (congrArg (fun z : BoxH1 a b ↦ z.1) h)

/-- Symmetry of the Robin elliptic bilinear form `ellipticRobinForm` on `BoxH1 a b`. -/
lemma ellipticRobinForm_symm
    (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ) (βL βR : ℝ)
    (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
    (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
    {κ_max c_max : ℝ} (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
    (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
    (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max) (u v : BoxH1 a b) :
    ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd u v =
      ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd v u := by
  simp only [ellipticRobinForm_apply]
  have hsum : ∑ i : Fin (n + 1),
      ⟪lpMulOp (boxMeasure a b) (κ i) (hκ_meas i) hκ_max (hκ_bnd i) (h1Grad a b i u),
        h1Grad a b i v⟫_ℝ =
      ∑ i : Fin (n + 1),
      ⟪lpMulOp (boxMeasure a b) (κ i) (hκ_meas i) hκ_max (hκ_bnd i) (h1Grad a b i v),
        h1Grad a b i u⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_lpMulOp_eq_integral, inner_lpMulOp_eq_integral]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h0 : ⟪lpMulOp (boxMeasure a b) c₀ hc_meas hc_max hc_bnd (h1Val a b u), h1Val a b v⟫_ℝ =
      ⟪lpMulOp (boxMeasure a b) c₀ hc_meas hc_max hc_bnd (h1Val a b v), h1Val a b u⟫_ℝ := by
    rw [inner_lpMulOp_eq_integral, inner_lpMulOp_eq_integral]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsum, h0, real_inner_comm (traceLeft a b 0 u), real_inner_comm (traceRight a b 0 u)]

end BoxDensityAndInjectivity

section BoxDirichletEvolutionControl

variable {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ j, a j < b j)
  (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ)
  (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
  (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
  {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
  (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
  (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
  (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
  (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
  {T : ℝ} (hT : 0 ≤ T)
  {U Yd YT : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Yd] [InnerProductSpace ℝ Yd] [CompleteSpace Yd]
  [NormedAddCommGroup YT] [InnerProductSpace ℝ YT] [CompleteSpace YT]
  (B : U →L[ℝ] Lp (Lp ℝ 2 (boxMeasure a b)) 2 (volume.restrict (Icc 0 T)))
  (f : Lp (Lp ℝ 2 (boxMeasure a b)) 2 (volume.restrict (Icc 0 T)))
  (y₀ : Lp ℝ 2 (boxMeasure a b))
  (C : Lp (Lp ℝ 2 (boxMeasure a b)) 2 (volume.restrict (Icc 0 T)) →L[ℝ] Yd)
  (yd : Yd)
  (CT : Lp ℝ 2 (boxMeasure a b) →L[ℝ] YT) (yT : YT)

/-- **Concrete `(n + 1)`-dimensional Dirichlet heat PDE optimal control**: existence and
uniqueness of the optimal control on any nonempty closed convex `K ⊆ U` for `α > 0`, with
weak parabolic Dirichlet state `IsWeakParabolicSolution` and backward parabolic adjoint. -/
@[main_result, folklore]
theorem existsUnique_boxDirichletHeat_optimal_control (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn
      (OptimizationDynamics.OptimalControl.Parabolic.reducedObjective
        (h1ZeroVal a b)
        (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
        (denseRange_h1ZeroVal a b hab)
        (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
          hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
        hT B f y₀ C yd CT yT α) K u :=
  OptimizationDynamics.OptimalControl.Parabolic.existsUnique_parabolic_optimal_control
    (h1ZeroVal a b)
    (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (denseRange_h1ZeroVal a b hab)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
      hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
    hT B f y₀ C yd CT yT α hconv hclosed hne hα

/-- **First-order backward-adjoint VI for `(n + 1)`-dimensional Dirichlet heat control.** -/
@[main_result, folklore]
theorem isMinOn_boxDirichletHeat_iff (α : ℝ) {K : Set U} (hK : Convex ℝ K) (hα : 0 ≤ α)
    {u : U} (hu : u ∈ K) :
    IsMinOn
      (OptimizationDynamics.OptimalControl.Parabolic.reducedObjective
        (h1ZeroVal a b)
        (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
        (denseRange_h1ZeroVal a b hab)
        (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
          hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
        hT B f y₀ C yd CT yT α) K u ↔
      ∀ v ∈ K, 0 ≤ ⟪B.adjoint
        (OptimizationDynamics.OptimalControl.Parabolic.adjointStateL2
          (h1ZeroVal a b)
          (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
          (denseRange_h1ZeroVal a b hab)
          (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
            hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
          hT B f y₀ C yd CT yT u) + α • u, v - u⟫_ℝ :=
  OptimizationDynamics.OptimalControl.Parabolic.isMinOn_reducedObjective_iff
    (h1ZeroVal a b)
    (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (denseRange_h1ZeroVal a b hab)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
      hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
    hT B f y₀ C yd CT yT α hK hα hu

open OptimizationDynamics.PDE.Hyperbolic in
/-- **Concrete `(n + 1)`-dimensional Dirichlet wave PDE optimal control** (with damping
`γ ≥ 0`): existence and uniqueness on any nonempty closed convex `K ⊆ U` for `α > 0`. -/
@[main_result, folklore]
theorem existsUnique_boxDirichletWave_optimal_control (γ : ℝ) (hγ : 0 ≤ γ)
    {YdW YTW : Type*}
    [NormedAddCommGroup YdW] [InnerProductSpace ℝ YdW] [CompleteSpace YdW]
    [NormedAddCommGroup YTW] [InnerProductSpace ℝ YTW] [CompleteSpace YTW]
    {aF : BoxH1Zero a b →L[ℝ] BoxH1Zero a b →L[ℝ] ℝ}
    (_ha_eq : aF = ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ha_symm : IsSymmetric aF) (ha : IsCoercive aF)
    (x₀ : EnergySpace (Lp ℝ 2 (boxMeasure a b)) ha_symm ha)
    (CW : Lp (EnergySpace (Lp ℝ 2 (boxMeasure a b)) ha_symm ha) 2
      (volume.restrict (Icc 0 T)) →L[ℝ] YdW)
    (ydW : YdW)
    (CTW : EnergySpace (Lp ℝ 2 (boxMeasure a b)) ha_symm ha →L[ℝ] YTW)
    (yTW : YTW) (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn
      (OptimizationDynamics.OptimalControl.Hyperbolic.reducedObjective
        (h1ZeroVal a b) (h1ZeroVal_injective a b hab) (denseRange_h1ZeroVal a b hab)
        ha_symm ha γ hγ hT B f x₀ CW ydW CTW yTW α) K u :=
  OptimizationDynamics.OptimalControl.Hyperbolic.existsUnique_hyperbolic_optimal_control
    (h1ZeroVal a b) (h1ZeroVal_injective a b hab) (denseRange_h1ZeroVal a b hab)
    ha_symm ha γ hγ hT B f x₀ CW ydW CTW yTW α hconv hclosed hne hα

lemma boxNemytskii_memLp (φ : ℝ → ℝ) {L : ℝ≥0} (hφ_lip : LipschitzWith L φ)
    (u : Lp ℝ 2 (boxMeasure a b)) :
    MemLp (fun x ↦ φ ((u : BoxSpace n → ℝ) x)) 2 (boxMeasure a b) := by
  have hfin : IsFiniteMeasure (boxMeasure a b) := by
    constructor
    have : boxMeasure a b univ = volume (boxDomain a b) := by simp [boxMeasure]
    rw [this]
    exact (isCompact_boxClosure a b).measure_lt_top.trans_le'
      (measure_mono (boxDomain_subset_boxClosure a b))
  have hmeas : AEStronglyMeasurable (fun x ↦ φ ((u : BoxSpace n → ℝ) x)) (boxMeasure a b) :=
    hφ_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  refine MemLp.mono' ((memLp_const |φ 0|).add ((Lp.memLp u).norm.const_mul (L : ℝ)))
    hmeas (Eventually.of_forall fun x ↦ ?_)
  have hlip := hφ_lip.dist_le_mul ((u : BoxSpace n → ℝ) x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hlip
  have htri : |φ ((u : BoxSpace n → ℝ) x)| ≤ |φ 0| + (L : ℝ) * |(u : BoxSpace n → ℝ) x| := by
    linarith [abs_sub_abs_le_abs_sub (φ ((u : BoxSpace n → ℝ) x)) (φ 0)]
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg L.2 (abs_nonneg _)))] using htri

/-- Pointwise Lipschitz Nemytskii operator on `L²(boxMeasure a b)`. -/
def boxNemytskii (φ : ℝ → ℝ) {L : ℝ≥0} (hφ_lip : LipschitzWith L φ)
    (u : Lp ℝ 2 (boxMeasure a b)) : Lp ℝ 2 (boxMeasure a b) :=
  (boxNemytskii_memLp a b φ hφ_lip u).toLp _

lemma boxNemytskii_lipschitz (φ : ℝ → ℝ) {L : ℝ≥0} (hφ_lip : LipschitzWith L φ) :
    LipschitzWith L (boxNemytskii a b φ hφ_lip) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow,
      ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    have hfin : IsFiniteMeasure (boxMeasure a b) := by
      constructor
      have : boxMeasure a b univ = volume (boxDomain a b) := by simp [boxMeasure]
      rw [this]
      exact (isCompact_boxClosure a b).measure_lt_top.trans_le'
        (measure_mono (boxDomain_subset_boxClosure a b))
    refine integral_mono_ae
      (((Lp.memLp (boxNemytskii a b φ hφ_lip u - boxNemytskii a b φ hφ_lip v)).integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [sq]))
      ((((Lp.memLp (u - v)).integrable_sq).const_mul ((L : ℝ) ^ 2)).congr
        (Eventually.of_forall fun _ ↦ by simp [sq])) ?_
    filter_upwards [Lp.coeFn_sub (boxNemytskii a b φ hφ_lip u) (boxNemytskii a b φ hφ_lip v),
      Lp.coeFn_sub u v,
      (boxNemytskii_memLp a b φ hφ_lip u).coeFn_toLp,
      (boxNemytskii_memLp a b φ hφ_lip v).coeFn_toLp] with x h1 h2 h3 h4
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply,
      show (boxNemytskii a b φ hφ_lip u : BoxSpace n → ℝ) x = φ (u x) from h3,
      show (boxNemytskii a b φ hφ_lip v : BoxSpace n → ℝ) x = φ (v x) from h4]
    have hlip := hφ_lip.dist_le_mul (u x) (v x)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg L.2 (abs_nonneg _))).mpr hlip
    simpa [mul_pow, sq_abs] using hsq

/-- **Concrete `(n + 1)`-dimensional semilinear monotone Dirichlet heat PDE well-posedness**:
for any globally Lipschitz reaction `φ : ℝ → ℝ` and `g ∈ L¹(0, T; L²(Ω))`, the mild solution
satisfies `IsWeakParabolicSolution` with forcing `g - φ(y)`. -/
@[main_result, folklore]
theorem boxSemilinearDirichletHeat_isWeakParabolicSolution
    (φ : ℝ → ℝ) {L : ℝ≥0} (hφ_lip : LipschitzWith L φ)
    (y₀H : Lp ℝ 2 (boxMeasure a b))
    {g : ℝ → Lp ℝ 2 (boxMeasure a b)} (hg : IntegrableOn g (Icc 0 T)) :
    IsWeakParabolicSolution
      (h1ZeroVal a b)
      (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
      T y₀H
      (fun s ↦ g s - boxNemytskii a b φ hφ_lip (semilinearMildSolution
        (h1ZeroVal a b)
        (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
        (denseRange_h1ZeroVal a b hab)
        (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
          hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
        hT y₀H hg (boxNemytskii_lipschitz a b φ hφ_lip) s))
      (semilinearMildSolution
        (h1ZeroVal a b)
        (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
        (denseRange_h1ZeroVal a b hab)
        (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
          hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
        hT y₀H hg (boxNemytskii_lipschitz a b φ hφ_lip)) :=
  semilinearMildSolution_isWeakParabolicSolution
    (h1ZeroVal a b)
    (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (denseRange_h1ZeroVal a b hab)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
      hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
    hT y₀H hg (boxNemytskii_lipschitz a b φ hφ_lip)

end BoxDirichletEvolutionControl

section BoxRobinEvolutionControl

variable {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ j, a j < b j)
  (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ) {βL βR : ℝ}
  (hβL : 0 < βL) (hβR : 0 ≤ βR)
  (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
  (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
  {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
  (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
  (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
  (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
  (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
  {T : ℝ} (hT : 0 ≤ T)
  {U Yd YT : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Yd] [InnerProductSpace ℝ Yd] [CompleteSpace Yd]
  [NormedAddCommGroup YT] [InnerProductSpace ℝ YT] [CompleteSpace YT]
  (B : U →L[ℝ] Lp (Lp ℝ 2 (boxMeasure a b)) 2 (volume.restrict (Icc 0 T)))
  (f : Lp (Lp ℝ 2 (boxMeasure a b)) 2 (volume.restrict (Icc 0 T)))
  (y₀ : Lp ℝ 2 (boxMeasure a b))
  (C : Lp (Lp ℝ 2 (boxMeasure a b)) 2 (volume.restrict (Icc 0 T)) →L[ℝ] Yd)
  (yd : Yd)
  (CT : Lp ℝ 2 (boxMeasure a b) →L[ℝ] YT) (yT : YT)

/-- **Concrete `(n + 1)`-dimensional Robin heat PDE optimal control**: existence and
uniqueness on any nonempty closed convex `K ⊆ U` for `α > 0`. -/
@[main_result, folklore]
theorem existsUnique_boxRobinHeat_optimal_control (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn
      (OptimizationDynamics.OptimalControl.Parabolic.reducedObjective
        (h1Val a b)
        (ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
        (denseRange_h1Val a b hab)
        (ellipticRobinForm_isCoercive a b hab κ c₀ hβL hβR hκ_meas hc_meas
          hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
        hT B f y₀ C yd CT yT α) K u :=
  OptimizationDynamics.OptimalControl.Parabolic.existsUnique_parabolic_optimal_control
    (h1Val a b)
    (ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (denseRange_h1Val a b hab)
    (ellipticRobinForm_isCoercive a b hab κ c₀ hβL hβR hκ_meas hc_meas
      hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd)
    hT B f y₀ C yd CT yT α hconv hclosed hne hα

open OptimizationDynamics.PDE.Hyperbolic in
/-- **Concrete `(n + 1)`-dimensional Robin wave PDE optimal control**: existence and
uniqueness on any nonempty closed convex `K ⊆ U` for `α > 0` and damping `γ ≥ 0`. -/
@[main_result, folklore]
theorem existsUnique_boxRobinWave_optimal_control (γ : ℝ) (hγ : 0 ≤ γ)
    {YdW YTW : Type*}
    [NormedAddCommGroup YdW] [InnerProductSpace ℝ YdW] [CompleteSpace YdW]
    [NormedAddCommGroup YTW] [InnerProductSpace ℝ YTW] [CompleteSpace YTW]
    {aF : BoxH1 a b →L[ℝ] BoxH1 a b →L[ℝ] ℝ}
    (_ha_eq : aF = ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ha_symm : IsSymmetric aF) (ha : IsCoercive aF)
    (x₀ : EnergySpace (Lp ℝ 2 (boxMeasure a b)) ha_symm ha)
    (CW : Lp (EnergySpace (Lp ℝ 2 (boxMeasure a b)) ha_symm ha) 2
      (volume.restrict (Icc 0 T)) →L[ℝ] YdW)
    (ydW : YdW)
    (CTW : EnergySpace (Lp ℝ 2 (boxMeasure a b)) ha_symm ha →L[ℝ] YTW)
    (yTW : YTW) (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn
      (OptimizationDynamics.OptimalControl.Hyperbolic.reducedObjective
        (h1Val a b) (h1Val_injective a b hab) (denseRange_h1Val a b hab)
        ha_symm ha γ hγ hT B f x₀ CW ydW CTW yTW α) K u :=
  OptimizationDynamics.OptimalControl.Hyperbolic.existsUnique_hyperbolic_optimal_control
    (h1Val a b) (h1Val_injective a b hab) (denseRange_h1Val a b hab)
    ha_symm ha γ hγ hT B f x₀ CW ydW CTW yTW α hconv hclosed hne hα

end BoxRobinEvolutionControl

end OptimizationDynamics.OptimalControl.SobolevEvolution
