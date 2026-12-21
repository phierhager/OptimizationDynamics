/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.BoxSobolev1D
public import OptimizationDynamics.PDE.Elliptic.Galerkin
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# 1D P1 Finite Element Subspaces and Optimal `H¹` / `L²` Error Rates

This module constructs concrete continuous piecewise-linear (`P1`) Dirichlet finite element
spaces `p1Space α₀ β₀ hαβ N ⊂ BoxH1Zero1D α₀ β₀` on uniform grids of
`(α₀, β₀)`, proves dyadic nestedness
`p1Space ... (2^(k+1) - 1) ≤ p1Space ... (2^(k+2) - 1)`,
and
optimal nodal interpolation, `O(h)` `H¹` Galerkin, and `O(h²)` Aubin–Nitsche `L²` error
bounds using the `H²` regularity theorem `dirichlet1D_h2_regularity`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset
open scoped InnerProductSpace
open OptimizationDynamics.PDE.Elliptic

namespace OptimizationDynamics.PDE.Elliptic

section P1Basis

/-- Uniform mesh size `h = (β₀ - α₀) / (N + 1)` on `(α₀, β₀)` with `N` interior
nodes. -/
def p1MeshSize (α₀ β₀ : ℝ) (N : ℕ) : ℝ := (β₀ - α₀) / ((N : ℝ) + 1)

/-- Grid node `x_k = α₀ + k h` for `0 ≤ k ≤ N + 1`. -/
def p1Node (α₀ β₀ : ℝ) (N k : ℕ) : ℝ := α₀ + (k : ℝ) * p1MeshSize α₀ β₀ N

lemma p1MeshSize_pos {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) :
    0 < p1MeshSize α₀ β₀ N :=
  div_pos (sub_pos.mpr hαβ) (by positivity)

lemma p1MeshSize_le {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) :
    p1MeshSize α₀ β₀ N ≤ β₀ - α₀ := by
  rw [p1MeshSize]
  exact div_le_self (sub_pos.mpr hαβ).le (by linarith [Nat.cast_nonneg (α := ℝ) N])

lemma p1Node_zero (α₀ β₀ : ℝ) (N : ℕ) : p1Node α₀ β₀ N 0 = α₀ := by
  simp [p1Node]

lemma p1Node_last {α₀ β₀ : ℝ} (N : ℕ) : p1Node α₀ β₀ N (N + 1) = β₀ := by
  simp only [p1Node, p1MeshSize, Nat.cast_add, Nat.cast_one]
  have hne : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

lemma p1Node_step (α₀ β₀ : ℝ) (N k : ℕ) :
    p1Node α₀ β₀ N (k + 1) - p1Node α₀ β₀ N k = p1MeshSize α₀ β₀ N := by
  simp only [p1Node, Nat.cast_add, Nat.cast_one]; ring

lemma p1Node_mono {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) {i j : ℕ}
    (hij : i ≤ j) : p1Node α₀ β₀ N i ≤ p1Node α₀ β₀ N j := by
  have hm := p1MeshSize_pos hαβ N
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  dsimp only [p1Node]
  nlinarith

lemma p1Node_strictMono {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) {i j : ℕ}
    (hij : i < j) : p1Node α₀ β₀ N i < p1Node α₀ β₀ N j := by
  have hm := p1MeshSize_pos hαβ N
  have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
  dsimp only [p1Node]
  nlinarith

lemma p1Node_mem_Icc {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N k : ℕ) (hk : k ≤ N + 1) :
    p1Node α₀ β₀ N k ∈ Icc α₀ β₀ :=
  ⟨(p1Node_zero α₀ β₀ N).symm.trans_le (p1Node_mono hαβ N (Nat.zero_le k)),
    (p1Node_mono hαβ N hk).trans_eq (p1Node_last N)⟩

/-- Continuous piecewise-linear hat function centered at interior node `j.1 + 1`. -/
def p1HatFun (α₀ β₀ : ℝ) (N : ℕ) (j : Fin N) (t : ℝ) : ℝ :=
  max 0 (1 - |t - p1Node α₀ β₀ N (j.1 + 1)| / p1MeshSize α₀ β₀ N)

/-- Piecewise-constant derivative of `p1HatFun α₀ β₀ N j`. -/
def p1HatDerivFun (α₀ β₀ : ℝ) (N : ℕ) (j : Fin N) (t : ℝ) : ℝ :=
  let h := p1MeshSize α₀ β₀ N
  if p1Node α₀ β₀ N j.1 < t ∧ t < p1Node α₀ β₀ N (j.1 + 1) then h⁻¹
  else if p1Node α₀ β₀ N (j.1 + 1) < t ∧ t < p1Node α₀ β₀ N (j.1 + 2) then -h⁻¹
  else 0

lemma p1HatFun_continuous (α₀ β₀ : ℝ) (N : ℕ) (j : Fin N) :
    Continuous (p1HatFun α₀ β₀ N j) := by
  unfold p1HatFun
  fun_prop

lemma p1HatFun_nonneg (α₀ β₀ : ℝ) (N : ℕ) (j : Fin N) (t : ℝ) :
    0 ≤ p1HatFun α₀ β₀ N j t := le_max_left _ _

lemma p1HatFun_node {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) (j : Fin N) (k : ℕ) :
    p1HatFun α₀ β₀ N j (p1Node α₀ β₀ N k) = if k = j.1 + 1 then 1 else 0 := by
  have hm := p1MeshSize_pos hαβ N
  unfold p1HatFun
  have hdiff :
      |p1Node α₀ β₀ N k - p1Node α₀ β₀ N (j.1 + 1)| / p1MeshSize α₀ β₀ N =
        |(k : ℝ) - ((j.1 : ℝ) + 1)| := by
    have heq : p1Node α₀ β₀ N k - p1Node α₀ β₀ N (j.1 + 1) =
        ((k : ℝ) - ((j.1 : ℝ) + 1)) * p1MeshSize α₀ β₀ N := by
      simp only [p1Node, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, abs_mul, abs_of_pos hm, mul_div_cancel_right₀ _ hm.ne']
  rw [hdiff]
  by_cases hk : k = j.1 + 1
  · subst hk; simp
  · have hge : (1 : ℝ) ≤ |(k : ℝ) - ((j.1 : ℝ) + 1)| := by
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have h1 : k + 1 ≤ j.1 + 1 := hlt
        have h1' : (k : ℝ) + 1 ≤ (j.1 : ℝ) + 1 := by exact_mod_cast h1
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : j.1 + 2 ≤ k := hgt
        have h1' : (j.1 : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h1
        rw [abs_of_nonneg (by linarith)]; linarith
    simp [hk, hge]

private lemma p1HatDerivFun_eq_indicators (α₀ β₀ : ℝ) (N : ℕ) (j : Fin N) :
    p1HatDerivFun α₀ β₀ N j = fun t ↦
      (Ioo (p1Node α₀ β₀ N j.1) (p1Node α₀ β₀ N (j.1 + 1))).indicator
        (fun _ ↦ (p1MeshSize α₀ β₀ N)⁻¹) t +
      (Ioo (p1Node α₀ β₀ N (j.1 + 1)) (p1Node α₀ β₀ N (j.1 + 2))).indicator
        (fun _ ↦ -(p1MeshSize α₀ β₀ N)⁻¹) t := by
  ext t
  by_cases h1 : p1Node α₀ β₀ N j.1 < t ∧ t < p1Node α₀ β₀ N (j.1 + 1)
  · have h2 : ¬ (p1Node α₀ β₀ N (j.1 + 1) < t ∧ t < p1Node α₀ β₀ N (j.1 + 2)) :=
      fun h ↦ absurd (h1.2.trans h.1) (lt_irrefl _)
    simp [p1HatDerivFun, h1, h2]
  · by_cases h2 : p1Node α₀ β₀ N (j.1 + 1) < t ∧ t < p1Node α₀ β₀ N (j.1 + 2)
    · simp [p1HatDerivFun, h1, h2]
    · simp [p1HatDerivFun, h1, h2]

private lemma p1HatDerivFun_memLp {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    (j : Fin N) :
    MemLp (p1HatDerivFun α₀ β₀ N j) 2 (intervalMeasure α₀ β₀) := by
  have hm := p1MeshSize_pos hαβ N
  have hmeas :
      AEStronglyMeasurable (p1HatDerivFun α₀ β₀ N j) (intervalMeasure α₀ β₀) := by
    rw [p1HatDerivFun_eq_indicators]
    refine StronglyMeasurable.aestronglyMeasurable ?_
    exact (stronglyMeasurable_const.indicator measurableSet_Ioo).add
      (stronglyMeasurable_const.indicator measurableSet_Ioo)
  have : IsFiniteMeasure (intervalMeasure α₀ β₀) := by
    rw [intervalMeasure]; infer_instance
  refine MemLp.of_bound hmeas (p1MeshSize α₀ β₀ N)⁻¹ (Eventually.of_forall fun t ↦ ?_)
  unfold p1HatDerivFun
  split_ifs
  · simp [Real.norm_eq_abs, abs_of_pos hm]
  · simp [Real.norm_eq_abs, abs_of_pos hm]
  · simp [inv_nonneg.mpr hm.le]

private lemma indicator_const_intervalIntegral {α t a b c : ℝ} (hαt : α ≤ t) :
    ∫ s in α..t, (Ioo a b).indicator (fun _ ↦ c) s =
      c * max 0 (min t b - max α a) := by
  have hint : IntegrableOn (fun _ : ℝ ↦ c) (Ioo a b) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  rw [intervalIntegral.integral_of_le hαt, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Ioo_inter_Ioo]
  rcases le_or_gt (max α a) (min t b) with h | h
  · rw [Real.volume_real_Ioo_of_le h, max_eq_right (sub_nonneg.mpr h)]; ring
  · rw [Ioo_eq_empty (not_lt.mpr h.le), measureReal_empty,
      max_eq_left (sub_nonpos.mpr h.le)]; ring

private lemma p1HatDerivFun_integral_to {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    (j : Fin N) {t : ℝ} (ht : t ∈ Icc α₀ β₀) :
    ∫ s in α₀..t, p1HatDerivFun α₀ β₀ N j s = p1HatFun α₀ β₀ N j t := by
  have hm := p1MeshSize_pos hαβ N
  let a := p1Node α₀ β₀ N j.1
  let c := p1Node α₀ β₀ N (j.1 + 1)
  let b := p1Node α₀ β₀ N (j.1 + 2)
  have hac : a < c := p1Node_strictMono hαβ N (Nat.lt_succ_self _)
  have hcb : c < b := p1Node_strictMono hαβ N (Nat.lt_succ_self _)
  have ha0 : α₀ ≤ a :=
    (p1Node_zero α₀ β₀ N).symm.trans_le (p1Node_mono hαβ N (Nat.zero_le _))
  have hc_sub : c - a = p1MeshSize α₀ β₀ N := p1Node_step α₀ β₀ N j.1
  have hb_sub : b - c = p1MeshSize α₀ β₀ N := p1Node_step α₀ β₀ N (j.1 + 1)
  have hi1 : IntervalIntegrable
      (fun s ↦ (Ioo a c).indicator (fun _ ↦ (p1MeshSize α₀ β₀ N)⁻¹) s)
      volume α₀ t :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
      measurableSet_Ioo).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun s ↦ (Ioo c b).indicator (fun _ ↦ -(p1MeshSize α₀ β₀ N)⁻¹) s)
      volume α₀ t :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
      measurableSet_Ioo).intervalIntegrable
  rw [p1HatDerivFun_eq_indicators, intervalIntegral.integral_add hi1 hi2,
    indicator_const_intervalIntegral ht.1, indicator_const_intervalIntegral ht.1]
  have ha_m : max α₀ a = a := max_eq_right ha0
  have hc_m : max α₀ c = c := max_eq_right (ha0.trans hac.le)
  rw [ha_m, hc_m]
  unfold p1HatFun
  change (p1MeshSize α₀ β₀ N)⁻¹ * max 0 (min t c - a) +
      -(p1MeshSize α₀ β₀ N)⁻¹ * max 0 (min t b - c) =
    max 0 (1 - |t - c| / p1MeshSize α₀ β₀ N)
  rcases le_or_gt t a with hta | hta
  · have htc : t ≤ c := hta.trans hac.le
    have htb : t ≤ b := htc.trans hcb.le
    rw [min_eq_left htc, min_eq_left htb, max_eq_left (sub_nonpos.mpr hta),
      max_eq_left (sub_nonpos.mpr htc)]
    have hle : 1 - |t - c| / p1MeshSize α₀ β₀ N ≤ 0 := by
      rw [abs_of_nonpos (by linarith), sub_nonpos, le_div_iff₀ hm]; nlinarith
    rw [max_eq_left hle]; ring
  · rcases le_or_gt t c with htc | htc
    · have htb : t ≤ b := htc.trans hcb.le
      rw [min_eq_left htc, min_eq_left htb, max_eq_right (sub_nonneg.mpr hta.le),
        max_eq_left (sub_nonpos.mpr htc)]
      have hnn : 0 ≤ 1 - |t - c| / p1MeshSize α₀ β₀ N := by
        rw [abs_of_nonpos (by linarith), sub_nonneg, div_le_one hm]; linarith
      rw [max_eq_right hnn, abs_of_nonpos (by linarith)]
      field_simp [hm.ne']; linarith
    · rcases le_or_gt t b with htb | htb
      · rw [min_eq_right htc.le, min_eq_left htb, max_eq_right (sub_nonneg.mpr hac.le),
          max_eq_right (sub_nonneg.mpr htc.le)]
        have hnn : 0 ≤ 1 - |t - c| / p1MeshSize α₀ β₀ N := by
          rw [abs_of_pos (by linarith), sub_nonneg, div_le_one hm]; linarith
        rw [max_eq_right hnn, abs_of_pos (by linarith)]
        field_simp [hm.ne']; linarith
      · rw [min_eq_right (hcb.le.trans htb.le), min_eq_right htb.le,
          max_eq_right (sub_nonneg.mpr hac.le), max_eq_right (sub_nonneg.mpr hcb.le)]
        have hle : 1 - |t - c| / p1MeshSize α₀ β₀ N ≤ 0 := by
          rw [abs_of_pos (by linarith), sub_nonpos, le_div_iff₀ hm]; nlinarith
        rw [max_eq_left hle, hc_sub, hb_sub]; ring

private lemma p1HatDerivFun_integral_zero {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    (j : Fin N) :
    ∫ s in α₀..β₀, p1HatDerivFun α₀ β₀ N j s = 0 := by
  rw [p1HatDerivFun_integral_to hαβ N j ⟨hαβ.le, le_rfl⟩]
  have h0 := p1HatFun_node hαβ N j (N + 1)
  rw [p1Node_last] at h0
  rw [h0, ite_eq_right]
  intro h; omega

lemma p1Hat_exists {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) (j : Fin N) :
    ∃ u : BoxH1Zero1D α₀ β₀,
      (h1ZeroVal1D α₀ β₀ u : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀]
        p1HatFun α₀ β₀ N j ∧
      (h1ZeroDeriv1D α₀ β₀ u : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀]
        p1HatDerivFun α₀ β₀ N j :=
  mem_boxH1Zero1D_of_piecewiseAntideriv α₀ β₀ hαβ (p1HatFun α₀ β₀ N j)
    (p1HatDerivFun α₀ β₀ N j) (p1HatDerivFun_memLp hαβ N j)
    (p1HatDerivFun_integral_zero hαβ N j) fun _ ht ↦
      (p1HatDerivFun_integral_to hαβ N j (Ioo_subset_Icc_self ht)).symm

/-- Concrete P1 hat basis element in `BoxH1Zero1D α₀ β₀` at node `j.1 + 1`. -/
def p1Hat (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (N : ℕ) (j : Fin N) :
    BoxH1Zero1D α₀ β₀ :=
  (p1Hat_exists hαβ N j).choose

lemma p1Hat_val_ae {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) (j : Fin N) :
    (h1ZeroVal1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) : ℝ → ℝ)
      =ᵐ[intervalMeasure α₀ β₀] p1HatFun α₀ β₀ N j :=
  (p1Hat_exists hαβ N j).choose_spec.1

lemma p1Hat_deriv_ae {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) (j : Fin N) :
    (h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) : ℝ → ℝ)
      =ᵐ[intervalMeasure α₀ β₀] p1HatDerivFun α₀ β₀ N j :=
  (p1Hat_exists hαβ N j).choose_spec.2

lemma p1Hat_contRep {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) (j : Fin N) {t : ℝ}
    (ht : t ∈ Icc α₀ β₀) :
    contRep1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) t = p1HatFun α₀ β₀ N j t := by
  have hae := p1Hat_deriv_ae hαβ N j
  have hind : (Ioo α₀ β₀).indicator
      (h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) : ℝ → ℝ) =ᵐ[volume]
      (Ioo α₀ β₀).indicator (p1HatDerivFun α₀ β₀ N j) := by
    have hae' : ∀ᵐ s ∂volume, s ∈ Ioo α₀ β₀ →
        (h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) : ℝ → ℝ) s =
          p1HatDerivFun α₀ β₀ N j s :=
      (ae_restrict_iff' measurableSet_Ioo).mp hae
    filter_upwards [hae'] with s hs
    by_cases hsm : s ∈ Ioo α₀ β₀
    · rw [indicator_of_mem hsm, indicator_of_mem hsm]; exact hs hsm
    · simp [hsm]
  calc contRep1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) t
      = ∫ s in α₀..t, (Ioo α₀ β₀).indicator
          (h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) : ℝ → ℝ) s := rfl
    _ = ∫ s in α₀..t, (Ioo α₀ β₀).indicator (p1HatDerivFun α₀ β₀ N j) s :=
        intervalIntegral.integral_congr_ae (by filter_upwards [hind] with s hs _; exact hs)
    _ = ∫ s in α₀..t, p1HatDerivFun α₀ β₀ N j s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          indicator_of_mem (s := Ioo α₀ β₀) ⟨hs.1, hs.2.trans_le ht.2⟩
            (p1HatDerivFun α₀ β₀ N j)
    _ = p1HatFun α₀ β₀ N j t := p1HatDerivFun_integral_to hαβ N j ht

end P1Basis

section P1Space

/-- Concrete P1 Dirichlet finite element space `V_h ⊂ BoxH1Zero1D α₀ β₀` on a
uniform grid with `N` interior nodes (`h = (β₀ - α₀) / (N + 1)`). -/
def p1Space (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (N : ℕ) :
    Submodule ℝ (BoxH1Zero1D α₀ β₀) :=
  Submodule.span ℝ (Set.range (p1Hat α₀ β₀ hαβ N))

instance p1Space_finiteDimensional (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (N : ℕ) :
    FiniteDimensional ℝ (p1Space α₀ β₀ hαβ N) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance p1Space_completeSpace (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (N : ℕ) :
    CompleteSpace (p1Space α₀ β₀ hαβ N) :=
  FiniteDimensional.complete ℝ (p1Space α₀ β₀ hαβ N)

private lemma boxH1Zero1D_eq_of_deriv_ae {α₀ β₀ : ℝ} (hαβ : α₀ < β₀)
    {u v : BoxH1Zero1D α₀ β₀}
    (h_ae : (h1ZeroDeriv1D α₀ β₀ u : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀]
      (h1ZeroDeriv1D α₀ β₀ v : ℝ → ℝ)) : u = v := by
  have hdrv : h1ZeroDeriv1D α₀ β₀ (u - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact Lp.ext h_ae
  have hp := poincare_boxH1Zero (const1 α₀) (const1 β₀) (fun _ ↦ hαβ) 0 (u - v)
  rw [← h1ZeroVal1D_norm, ← h1ZeroDeriv1D_norm, hdrv, norm_zero, mul_zero] at hp
  have hval0 : h1ZeroVal1D α₀ β₀ (u - v) = 0 :=
    norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
  have hnorm := boxH1Zero_norm_sq (a := const1 α₀) (b := const1 β₀) (u - v)
  rw [Fin.sum_univ_one, ← h1ZeroVal1D_norm, ← h1ZeroDeriv1D_norm, hval0, hdrv,
    norm_zero] at hnorm
  norm_num at hnorm
  exact Subtype.ext (sub_eq_zero.mp hnorm)

private lemma p1MeshSize_dyadic (α₀ β₀ : ℝ) (k : ℕ) :
    p1MeshSize α₀ β₀ (2 ^ (k + 1) - 1) =
      2 * p1MeshSize α₀ β₀ (2 ^ (k + 2) - 1) := by
  have h1 : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (k + 1) := by
    have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1))
  have h2 : ((2 ^ (k + 2) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (k + 2) := by
    have hge : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : 2 ^ (k + 2) - 1 + 1 = 2 ^ (k + 2))
  have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
  rw [p1MeshSize, p1MeshSize, h1, h2, hpow]
  ring

private lemma p1Node_dyadic (α₀ β₀ : ℝ) (k r : ℕ) :
    p1Node α₀ β₀ (2 ^ (k + 1) - 1) r =
      p1Node α₀ β₀ (2 ^ (k + 2) - 1) (2 * r) := by
  rw [p1Node, p1Node, p1MeshSize_dyadic, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma hatDerivReal_dyadic {x0 x1 x2 x3 x4 ih t : ℝ}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (ht0 : t ≠ x0) (ht1 : t ≠ x1) (ht2 : t ≠ x2) (ht3 : t ≠ x3) (ht4 : t ≠ x4) :
    (if x0 < t ∧ t < x2 then 1 / 2 * ih
      else if x2 < t ∧ t < x4 then -(1 / 2 * ih) else 0) =
    1 / 2 * (if x0 < t ∧ t < x1 then ih else if x1 < t ∧ t < x2 then -ih else 0) +
    (if x1 < t ∧ t < x2 then ih else if x2 < t ∧ t < x3 then -ih else 0) +
    1 / 2 * (if x2 < t ∧ t < x3 then ih else if x3 < t ∧ t < x4 then -ih else 0) := by
  have noL (a b : ℝ) (ha : t ≤ a) : (a < t ∧ t < b) = False :=
    eq_false fun h ↦ ha.not_gt h.1
  have noR (a b : ℝ) (hb : b ≤ t) : (a < t ∧ t < b) = False :=
    eq_false fun h ↦ hb.not_gt h.2
  have yes (a b : ℝ) (ha : a < t) (hb : t < b) : (a < t ∧ t < b) = True :=
    eq_true ⟨ha, hb⟩
  rcases lt_or_gt_of_ne ht0 with h0 | h0
  · simp only [noL x0 x2 h0.le, noL x2 x4 (by linarith), noL x0 x1 h0.le,
      noL x1 x2 (by linarith), noL x2 x3 (by linarith), noL x3 x4 (by linarith), ↓reduceIte]
    ring
  · rcases lt_or_gt_of_ne ht1 with h1 | h1
    · simp only [yes x0 x2 h0 (by linarith), yes x0 x1 h0 h1,
        noL x1 x2 (by linarith), noL x2 x3 (by linarith), noL x3 x4 (by linarith), ↓reduceIte]
      ring
    · rcases lt_or_gt_of_ne ht2 with h2 | h2
      · simp only [yes x0 x2 h0 h2, noR x0 x1 h1.le, yes x1 x2 h1 h2,
          noL x2 x3 h2.le, noL x3 x4 (by linarith), ↓reduceIte]
        ring
      · rcases lt_or_gt_of_ne ht3 with h3 | h3
        · simp only [noR x0 x2 (by linarith), yes x2 x4 h2 (by linarith),
            noR x0 x1 (by linarith), noR x1 x2 h2.le, yes x2 x3 h2 h3, ↓reduceIte]
          ring
        · rcases lt_or_gt_of_ne ht4 with h4 | h4
          · simp only [noR x0 x2 (by linarith), yes x2 x4 h2 h4, noR x0 x1 (by linarith),
              noR x1 x2 h2.le, noR x2 x3 h3.le, yes x3 x4 h3 h4, ↓reduceIte]
            ring
          · simp only [noR x0 x2 (by linarith), noR x2 x4 h4.le, noR x0 x1 (by linarith),
              noR x1 x2 h2.le, noR x2 x3 (by linarith), noR x3 x4 h4.le, ↓reduceIte]
            ring

/-- **Dyadic nestedness of 1D P1 FE spaces**: halving the mesh size on `(α₀, β₀)`
yields `V_{h_k} ⊆ V_{h_{k+1}}` (`N_k = 2^(k+1) - 1`). -/
@[main_result, folklore]
theorem p1Space_dyadic_nested {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (k : ℕ) :
    p1Space α₀ β₀ hαβ (2 ^ (k + 1) - 1) ≤
      p1Space α₀ β₀ hαβ (2 ^ (k + 2) - 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  let N₀ := 2 ^ (k + 1) - 1
  let N₁ := 2 ^ (k + 2) - 1
  have hm_lt : 2 * m.1 + 2 < N₁ := by
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by norm_num)
    dsimp [N₁]; omega
  let j0 : Fin N₁ := ⟨2 * m.1, by omega⟩
  let j1 : Fin N₁ := ⟨2 * m.1 + 1, by omega⟩
  let j2 : Fin N₁ := ⟨2 * m.1 + 2, hm_lt⟩
  let comb : BoxH1Zero1D α₀ β₀ :=
    (1 / 2 : ℝ) • p1Hat α₀ β₀ hαβ N₁ j0 + p1Hat α₀ β₀ hαβ N₁ j1 +
      (1 / 2 : ℝ) • p1Hat α₀ β₀ hαβ N₁ j2
  have hcomb_mem : comb ∈ p1Space α₀ β₀ hαβ N₁ := by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j0, rfl⟩)
    · exact Submodule.subset_span ⟨j1, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j2, rfl⟩)
  have h_eq : p1Hat α₀ β₀ hαβ N₀ m = comb := by
    refine boxH1Zero1D_eq_of_deriv_ae hαβ ?_
    have hd_m := p1Hat_deriv_ae hαβ N₀ m
    have hd_0 := p1Hat_deriv_ae hαβ N₁ j0
    have hd_1 := p1Hat_deriv_ae hαβ N₁ j1
    have hd_2 := p1Hat_deriv_ae hαβ N₁ j2
    let d0 := h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N₁ j0)
    let d1 := h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N₁ j1)
    let d2 := h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N₁ j2)
    have hcoe_comb :
        (h1ZeroDeriv1D α₀ β₀ comb : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀] fun t ↦
          (1 / 2 : ℝ) * (d0 : ℝ → ℝ) t + (d1 : ℝ → ℝ) t +
            (1 / 2 : ℝ) * (d2 : ℝ → ℝ) t := by
      dsimp only [comb]
      rw [map_add, map_add, map_smul, map_smul]
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • d0 + d1) ((1 / 2 : ℝ) • d2),
        Lp.coeFn_add ((1 / 2 : ℝ) • d0) d1,
        Lp.coeFn_smul (1 / 2 : ℝ) d0, Lp.coeFn_smul (1 / 2 : ℝ) d2]
        with t hadd1 hadd2 hsm1 hsm2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd1 hadd2 hsm1 hsm2 ⊢
      rw [hadd1, hadd2, hsm1, hsm2]
    let x := fun r : ℕ ↦ p1Node α₀ β₀ N₁ r
    have hx_ne :
        ∀ r : ℕ, ({x r} : Set ℝ)ᶜ ∈ ae (intervalMeasure α₀ β₀) := fun r ↦ by
      rw [mem_ae_iff, compl_compl, intervalMeasure]
      have hle : (volume.restrict (Ioo α₀ β₀)) {x r} ≤ volume {x r} :=
        Measure.le_iff.mp Measure.restrict_le_self {x r} (MeasurableSet.singleton _)
      exact le_zero_iff.mp (hle.trans_eq (measure_singleton (x r)))
    filter_upwards [hd_m, hd_0, hd_1, hd_2, hcoe_comb,
      hx_ne (2 * m.1), hx_ne (2 * m.1 + 1), hx_ne (2 * m.1 + 2),
      hx_ne (2 * m.1 + 3), hx_ne (2 * m.1 + 4)]
      with t htm ht0 ht1 ht2 htc hn0 hn1 hn2 hn3 hn4
    rw [htm, htc, ht0, ht1, ht2]
    have hstep0 : p1Node α₀ β₀ N₀ m.1 = x (2 * m.1) := p1Node_dyadic α₀ β₀ k m.1
    have hstep1 : p1Node α₀ β₀ N₀ (m.1 + 1) = x (2 * m.1 + 2) := by
      simpa [Nat.mul_add] using p1Node_dyadic α₀ β₀ k (m.1 + 1)
    have hstep2 : p1Node α₀ β₀ N₀ (m.1 + 2) = x (2 * m.1 + 4) := by
      simpa [Nat.mul_add] using p1Node_dyadic α₀ β₀ k (m.1 + 2)
    have hm_mesh : (p1MeshSize α₀ β₀ N₀)⁻¹ =
        (1 / 2 : ℝ) * (p1MeshSize α₀ β₀ N₁)⁻¹ := by
      dsimp only [N₀, N₁]; rw [p1MeshSize_dyadic α₀ β₀ k]; field_simp
    have hord : x (2 * m.1) < x (2 * m.1 + 1) ∧
        x (2 * m.1 + 1) < x (2 * m.1 + 2) ∧
        x (2 * m.1 + 2) < x (2 * m.1 + 3) ∧
        x (2 * m.1 + 3) < x (2 * m.1 + 4) :=
      ⟨p1Node_strictMono hαβ N₁ (by omega), p1Node_strictMono hαβ N₁ (by omega),
       p1Node_strictMono hαβ N₁ (by omega), p1Node_strictMono hαβ N₁ (by omega)⟩
    have hn0' : t ≠ x (2 * m.1) := by simpa using hn0
    have hn1' : t ≠ x (2 * m.1 + 1) := by simpa using hn1
    have hn2' : t ≠ x (2 * m.1 + 2) := by simpa using hn2
    have hn3' : t ≠ x (2 * m.1 + 3) := by simpa using hn3
    have hn4' : t ≠ x (2 * m.1 + 4) := by simpa using hn4
    unfold p1HatDerivFun
    dsimp only [j0, j1, j2, x, N₀, N₁] at *
    have h2m2 : 2 * m.1 + 1 + 1 = 2 * m.1 + 2 := rfl
    have h2m3 : 2 * m.1 + 1 + 2 = 2 * m.1 + 3 := rfl
    have h2m4 : 2 * m.1 + 2 + 2 = 2 * m.1 + 4 := rfl
    simp only [hstep0, hstep1, hstep2, h2m2, h2m3, h2m4, hm_mesh]
    exact hatDerivReal_dyadic hord.1 hord.2.1 hord.2.2.1 hord.2.2.2
      hn0' hn1' hn2' hn3' hn4'
  exact h_eq ▸ hcomb_mem

/-- Continuous piecewise-linear nodal interpolant `I_h u ∈ V_h` of
`u : BoxH1Zero1D α₀ β₀`. -/
def p1Interpolant (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (N : ℕ)
    (u : BoxH1Zero1D α₀ β₀) : p1Space α₀ β₀ hαβ N :=
  ⟨∑ j : Fin N, contRep1D α₀ β₀ u (p1Node α₀ β₀ N (j.1 + 1)) •
      p1Hat α₀ β₀ hαβ N j,
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩

private lemma contRep1D_sum {α β : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → BoxH1Zero1D α β) (t : ℝ) :
    contRep1D α β (∑ i ∈ s, f i) t = ∑ i ∈ s, contRep1D α β (f i) t := by
  classical
  induction s using Finset.induction with
  | empty =>
      have h0 : (0 : BoxH1Zero1D α β) = (0 : ℝ) • (0 : BoxH1Zero1D α β) :=
        (zero_smul ℝ (0 : BoxH1Zero1D α β)).symm
      rw [Finset.sum_empty, h0, contRep1D_smul, Finset.sum_empty]; simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, contRep1D_add, Finset.sum_insert ha, ih]

private lemma contRep1D_sub {α β : ℝ} (u v : BoxH1Zero1D α β) (t : ℝ) :
    contRep1D α β (u - v) t = contRep1D α β u t - contRep1D α β v t := by
  rw [sub_eq_add_neg, contRep1D_add, ← neg_one_smul ℝ v, contRep1D_smul]
  ring

lemma p1Interpolant_node {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    (u : BoxH1Zero1D α₀ β₀) {k : ℕ} (hk : k ≤ N + 1) :
    contRep1D α₀ β₀ (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀)
        (p1Node α₀ β₀ N k) =
      contRep1D α₀ β₀ u (p1Node α₀ β₀ N k) := by
  change contRep1D α₀ β₀
    (∑ j : Fin N, contRep1D α₀ β₀ u (p1Node α₀ β₀ N (j.1 + 1)) •
      p1Hat α₀ β₀ hαβ N j) (p1Node α₀ β₀ N k) = _
  rw [contRep1D_sum]
  have hterm : ∀ j : Fin N,
      contRep1D α₀ β₀ (contRep1D α₀ β₀ u (p1Node α₀ β₀ N (j.1 + 1)) •
        p1Hat α₀ β₀ hαβ N j) (p1Node α₀ β₀ N k) =
      if k = j.1 + 1 then contRep1D α₀ β₀ u (p1Node α₀ β₀ N (j.1 + 1)) else 0 :=
    fun j ↦ by
      rw [contRep1D_smul, p1Hat_contRep hαβ N j (p1Node_mem_Icc hαβ N k hk),
        p1HatFun_node hαβ N j k]
      split_ifs <;> ring
  simp_rw [hterm]
  by_cases hk0 : k = 0
  · subst hk0
    rw [p1Node_zero, (contRep1D_boundary α₀ β₀ hαβ u).1]
    exact Finset.sum_eq_zero fun j _ ↦ by
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  · by_cases hkN : k = N + 1
    · subst hkN
      rw [p1Node_last, (contRep1D_boundary α₀ β₀ hαβ u).2]
      exact Finset.sum_eq_zero fun j _ ↦ by
        exact ite_eq_right_iff.mpr fun h ↦ by omega
    · have hk_lt : k - 1 < N := by omega
      let j₀ : Fin N := ⟨k - 1, hk_lt⟩
      rw [Finset.sum_eq_single j₀]
      · have hk1 : k = j₀.1 + 1 := by simp only [j₀]; omega
        simp [hk1]
      · intro j _ hne
        have hjne : j.1 ≠ j₀.1 := fun h ↦ hne (Fin.ext h)
        have hj0 : j₀.1 = k - 1 := rfl
        split_ifs with h
        · exact absurd (by omega : j.1 = j₀.1) hjne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot

private lemma lp_coeFn_sum {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : ℝ → E) =ᵐ[μ]
      fun t ↦ ∑ i ∈ s, (f i : ℝ → E) t := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero E 2 μ] with t ht
      simpa using ht
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t hadd hsum
      simp only [Finset.sum_insert ha, Pi.add_apply] at hadd ⊢
      rw [hadd, hsum]

private lemma p1Interpolant_deriv_const_ae {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    (u : BoxH1Zero1D α₀ β₀) (k : Fin (N + 1)) :
    (h1ZeroDeriv1D α₀ β₀
        (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (p1Node α₀ β₀ N k.1) (p1Node α₀ β₀ N (k.1 + 1)))]
      fun _ ↦ (contRep1D α₀ β₀ u (p1Node α₀ β₀ N (k.1 + 1)) -
        contRep1D α₀ β₀ u (p1Node α₀ β₀ N k.1)) / p1MeshSize α₀ β₀ N := by
  let x := p1Node α₀ β₀ N
  let h := p1MeshSize α₀ β₀ N
  have hae_sum :
      (h1ZeroDeriv1D α₀ β₀
          (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀) : ℝ → ℝ)
        =ᵐ[intervalMeasure α₀ β₀]
        fun t ↦ ∑ j : Fin N, contRep1D α₀ β₀ u (x (j.1 + 1)) *
          p1HatDerivFun α₀ β₀ N j t := by
    have hdrv : h1ZeroDeriv1D α₀ β₀
          (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀) =
        ∑ j : Fin N, contRep1D α₀ β₀ u (x (j.1 + 1)) •
          h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) := by
      change h1ZeroDeriv1D α₀ β₀ (∑ j : Fin N,
        contRep1D α₀ β₀ u (x (j.1 + 1)) • p1Hat α₀ β₀ hαβ N j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
    rw [hdrv]
    have hsum_ae := lp_coeFn_sum Finset.univ
      (fun j : Fin N ↦ contRep1D α₀ β₀ u (x (j.1 + 1)) •
        h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j))
    have hterm_ae : ∀ j : Fin N,
        ((contRep1D α₀ β₀ u (x (j.1 + 1)) •
          h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) :
            Lp ℝ 2 (intervalMeasure α₀ β₀)) : ℝ → ℝ)
          =ᵐ[intervalMeasure α₀ β₀]
          fun t ↦ contRep1D α₀ β₀ u (x (j.1 + 1)) * p1HatDerivFun α₀ β₀ N j t :=
      fun j ↦ by
        filter_upwards [Lp.coeFn_smul (contRep1D α₀ β₀ u (x (j.1 + 1)))
          (h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j)),
          p1Hat_deriv_ae hαβ N j] with t hsm hdr
        simp only [Pi.smul_apply, smul_eq_mul] at hsm
        rw [hsm, hdr]
    have hall : ∀ᵐ t ∂intervalMeasure α₀ β₀, ∀ j : Fin N,
        ((contRep1D α₀ β₀ u (x (j.1 + 1)) •
          h1ZeroDeriv1D α₀ β₀ (p1Hat α₀ β₀ hαβ N j) :
            Lp ℝ 2 (intervalMeasure α₀ β₀)) : ℝ → ℝ) t =
          contRep1D α₀ β₀ u (x (j.1 + 1)) * p1HatDerivFun α₀ β₀ N j t :=
      ae_all_iff.mpr hterm_ae
    filter_upwards [hsum_ae, hall] with t ht1 ht2
    rw [ht1]
    exact Finset.sum_congr rfl fun j _ ↦ ht2 j
  have hsub : Ioo (x k.1) (x (k.1 + 1)) ⊆ Ioo α₀ β₀ := fun t ht ↦
    ⟨((p1Node_zero α₀ β₀ N).symm.trans_le
        (p1Node_mono hαβ N (Nat.zero_le k.1))).trans_lt ht.1,
      ht.2.trans_le ((p1Node_mono hαβ N k.2).trans_eq (p1Node_last N))⟩
  have hae_cell := ae_restrict_of_ae_restrict_of_subset hsub hae_sum
  filter_upwards [hae_cell, ae_restrict_mem measurableSet_Ioo] with t ht_eq ht_mem
  rw [ht_eq]
  have hterm_val : ∀ j : Fin N,
      contRep1D α₀ β₀ u (x (j.1 + 1)) * p1HatDerivFun α₀ β₀ N j t =
      (if j.1 = k.1 then contRep1D α₀ β₀ u (x (j.1 + 1)) * h⁻¹ else 0) +
      (if j.1 + 1 = k.1 then -(contRep1D α₀ β₀ u (x (j.1 + 1)) * h⁻¹) else 0) :=
    fun j ↦ by
      unfold p1HatDerivFun
      dsimp only [h, x]
      by_cases h1 : j.1 = k.1
      · have hnot : j.1 + 1 ≠ k.1 := by omega
        simp only [eq_true h1, eq_false hnot, ↓reduceIte, add_zero]
        split_ifs with c1 c2
        · ring
        · exfalso; rw [h1] at c2; linarith [ht_mem.2, c2.1]
        · exfalso; rw [h1] at c1; exact c1 ht_mem
      · by_cases h2 : j.1 + 1 = k.1
        · simp only [eq_false h1, eq_true h2, ↓reduceIte, zero_add]
          split_ifs with c1 c2
          · exfalso
            have hle : x (j.1 + 1) ≤ x k.1 := p1Node_mono hαβ N (by omega)
            linarith [c1.2, ht_mem.1]
          · ring
          · exfalso
            have heq : j.1 + 2 = k.1 + 1 := by omega
            exact c2 ⟨h2.symm ▸ ht_mem.1, heq ▸ ht_mem.2⟩
        · simp only [eq_false h1, eq_false h2, ↓reduceIte, add_zero]
          split_ifs with c1 c2
          · exfalso
            rcases lt_or_gt_of_ne h1 with hlt | hgt
            · have : x (j.1 + 1) ≤ x k.1 := p1Node_mono hαβ N (by omega)
              linarith [c1.2, ht_mem.1]
            · have : x (k.1 + 1) ≤ x j.1 := p1Node_mono hαβ N (by omega)
              linarith [c1.1, ht_mem.2]
          · exfalso
            rcases lt_or_gt_of_ne h2 with hlt | hgt
            · have : x (j.1 + 2) ≤ x k.1 := p1Node_mono hαβ N (by omega)
              linarith [c2.2, ht_mem.1]
            · have : x (k.1 + 1) ≤ x (j.1 + 1) := p1Node_mono hαβ N (by omega)
              linarith [c2.1, ht_mem.2]
          · ring
  simp_rw [hterm_val, Finset.sum_add_distrib]
  have hs1 : ∑ j : Fin N,
      (if j.1 = k.1 then contRep1D α₀ β₀ u (x (j.1 + 1)) * h⁻¹ else 0) =
      contRep1D α₀ β₀ u (x (k.1 + 1)) * h⁻¹ := by
    by_cases hkN : k.1 < N
    · let j₀ : Fin N := ⟨k.1, hkN⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hne
        have : j.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · have hk_eq : k.1 = N := by omega
      have hbd : contRep1D α₀ β₀ u (x (k.1 + 1)) = 0 := by
        have hx : x (k.1 + 1) = β₀ := by rw [hk_eq]; exact p1Node_last N
        rw [hx]
        exact (contRep1D_boundary α₀ β₀ hαβ u).2
      rw [hbd, zero_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have : j.1 ≠ k.1 := by omega
        simp [this]
  have hs2 : ∑ j : Fin N,
      (if j.1 + 1 = k.1 then -(contRep1D α₀ β₀ u (x (j.1 + 1)) * h⁻¹) else 0) =
      -(contRep1D α₀ β₀ u (x k.1) * h⁻¹) := by
    by_cases hk0 : 0 < k.1
    · let j₁ : Fin N := ⟨k.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₁]
      · have hj : j₁.1 + 1 = k.1 := by simp only [j₁]; omega
        simp [hj]
      · intro j _ hne
        have hjne : j.1 ≠ k.1 - 1 := fun h ↦ hne (Fin.ext h)
        have hnot : j.1 + 1 ≠ k.1 := fun h ↦ hjne (by omega)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ j₁) hnot
    · have hk_eq : k.1 = 0 := by omega
      have hbd : contRep1D α₀ β₀ u (x k.1) = 0 := by
        have hx : x k.1 = α₀ := by rw [hk_eq]; exact p1Node_zero α₀ β₀ N
        rw [hx]
        exact (contRep1D_boundary α₀ β₀ hαβ u).1
      rw [hbd, zero_mul, neg_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have : j.1 + 1 ≠ k.1 := by omega
        simp [this]
  rw [hs1, hs2]
  ring

end P1Space

section P1InterpolationError

private lemma intervalIntegral_sum_cells {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo α₀ β₀) volume) :
    ∫ t in Ioo α₀ β₀, f t =
      ∑ k : Fin (N + 1),
        ∫ t in Ioo (p1Node α₀ β₀ N k.1) (p1Node α₀ β₀ N (k.1 + 1)), f t := by
  have hint_sub : ∀ m ≤ N + 1, IntervalIntegrable f volume α₀ (p1Node α₀ β₀ N m) :=
    fun m hm ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
        ((p1Node_zero α₀ β₀ N).symm.trans_le (p1Node_mono hαβ N (Nat.zero_le m))),
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hf.mono_set fun t ht ↦
        ⟨ht.1, ht.2.trans_le ((p1Node_mono hαβ N hm).trans_eq (p1Node_last N))⟩
  have hint_cell : ∀ k ≤ N,
      IntervalIntegrable f volume (p1Node α₀ β₀ N k) (p1Node α₀ β₀ N (k + 1)) :=
    fun k hk ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
        (p1Node_mono hαβ N (Nat.le_succ k)),
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hf.mono_set fun t ht ↦
        ⟨((p1Node_zero α₀ β₀ N).symm.trans_le
            (p1Node_mono hαβ N (Nat.zero_le k))).trans_lt ht.1,
          ht.2.trans_le ((p1Node_mono hαβ N (by omega)).trans_eq (p1Node_last N))⟩
  have hrec : ∀ m ≤ N + 1,
      ∫ t in α₀..(p1Node α₀ β₀ N m), f t =
        ∑ k ∈ Finset.range m,
          ∫ t in (p1Node α₀ β₀ N k)..(p1Node α₀ β₀ N (k + 1)), f t := by
    intro m hm
    induction m with
    | zero => simp [p1Node_zero]
    | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_sub m (by omega)) (hint_cell m (by omega))).symm
  have hfull := hrec (N + 1) le_rfl
  rw [p1Node_last] at hfull
  rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo] at hfull
  rw [hfull, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_of_le (p1Node_mono hαβ N (Nat.le_succ k.1)),
    integral_Ioc_eq_integral_Ioo]

private lemma lp_sq_integrableOn {α₀ β₀ : ℝ}
    (g : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    IntegrableOn (fun t ↦ (g : ℝ → ℝ) t ^ 2) (Ioo α₀ β₀) volume := by
  have hmul : Integrable (fun t ↦ (g : ℝ → ℝ) t * (g : ℝ → ℝ) t)
      (intervalMeasure α₀ β₀) :=
    (Lp.memLp g).integrable_mul (Lp.memLp g)
  exact (by simpa only [sq] using hmul :
    Integrable (fun t ↦ (g : ℝ → ℝ) t ^ 2) (intervalMeasure α₀ β₀))

private lemma lp_norm_sq_eq_sum_cells {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    (g : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    ‖g‖ ^ 2 = ∑ k : Fin (N + 1),
      ∫ t in Ioo (p1Node α₀ β₀ N k.1) (p1Node α₀ β₀ N (k.1 + 1)),
        (g : ℝ → ℝ) t ^ 2 := by
  have hg2 : IntegrableOn (fun t ↦ (g : ℝ → ℝ) t ^ 2) (Ioo α₀ β₀) volume :=
    lp_sq_integrableOn g
  calc ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
    _ = ∫ t in Ioo α₀ β₀, (g : ℝ → ℝ) t ^ 2 := by
        rw [L2.inner_def]
        change ∫ t in Ioo α₀ β₀, _ = _
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
    _ = _ := intervalIntegral_sum_cells hαβ N hg2

/-- **1D `H¹` Antiderivative Representation**: every `w : BoxH1OneD α₀ β₀` has a
continuous representative `g` on `[α₀, β₀]` whose increments are given by the
interval integral of `h1Deriv1D α₀ β₀ w`. -/
lemma h1OneD_eq_antideriv {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (w : BoxH1OneD α₀ β₀) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (h1Val1D α₀ β₀ w : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀] g ∧
      ∀ s t : ℝ, α₀ ≤ s → s ≤ t → t ≤ β₀ →
        g t - g s = ∫ r in s..t,
          (Ioo α₀ β₀).indicator (h1Deriv1D α₀ β₀ w : ℝ → ℝ) r := by
  let derivW := h1Deriv1D α₀ β₀ w
  have hg_int : Integrable (derivW : ℝ → ℝ) (intervalMeasure α₀ β₀) :=
    (Lp.memLp derivW).integrable one_le_two
  have hind_int : Integrable ((Ioo α₀ β₀).indicator (derivW : ℝ → ℝ)) volume :=
    IntegrableOn.integrable_indicator hg_int measurableSet_Ioo
  let g0 : ℝ → ℝ := fun t ↦
    ∫ r in α₀..t, (Ioo α₀ β₀).indicator (derivW : ℝ → ℝ) r
  have hg0_cont : Continuous g0 :=
    intervalIntegral.continuous_primitive (fun a b ↦ hind_int.intervalIntegrable) α₀
  have hw_int : IntervalIntegrable (h1Val1D α₀ β₀ w : ℝ → ℝ) volume α₀ β₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (Lp.memLp (h1Val1D α₀ β₀ w)).integrable one_le_two
  let c : ℝ := (β₀ - α₀)⁻¹ *
    ((∫ s in α₀..β₀, (h1Val1D α₀ β₀ w : ℝ → ℝ) s) - ∫ s in α₀..β₀, g0 s)
  obtain ⟨w₀, hw₀_deriv, hw₀_val⟩ := exists_h1_with_deriv α₀ β₀ hαβ c derivW
  let h : Lp ℝ 2 (intervalMeasure α₀ β₀) := h1Val1D α₀ β₀ (w - w₀)
  have hmean : ∫ s in α₀..β₀, (h : ℝ → ℝ) s = 0 := by
    have hae : (h : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀]
        fun s ↦ (h1Val1D α₀ β₀ w : ℝ → ℝ) s - (c + g0 s) := by
      have hsub := Lp.coeFn_sub (h1Val1D α₀ β₀ w) (h1Val1D α₀ β₀ w₀)
      have hmap : h = h1Val1D α₀ β₀ w - h1Val1D α₀ β₀ w₀ := map_sub _ _ _
      rw [hmap]
      filter_upwards [hsub, hw₀_val] with s hs1 hs2
      rw [hs1, Pi.sub_apply, hs2]
    have hc_int : IntervalIntegrable (fun s ↦ c + g0 s) volume α₀ β₀ :=
      (continuous_const.add hg0_cont).intervalIntegrable α₀ β₀
    have heq : ∫ s in α₀..β₀, (h : ℝ → ℝ) s =
        ∫ s in α₀..β₀, ((h1Val1D α₀ β₀ w : ℝ → ℝ) s - (c + g0 s)) := by
      rw [intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_of_le hαβ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp hae)
    rw [heq, intervalIntegral.integral_sub hw_int hc_int,
      intervalIntegral.integral_add intervalIntegrable_const
        (hg0_cont.intervalIntegrable α₀ β₀),
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [c]
    field_simp [(sub_pos.mpr hαβ).ne']; ring
  have horth : ∀ φ : c1cSubmodule (const1 α₀) (const1 β₀),
      ⟪h, h1ZeroDeriv1D α₀ β₀
        (embedC1cH1Zero (const1 α₀) (const1 β₀) φ)⟫_ℝ = 0 := by
    intro φ
    let uφ := embedC1cH1Zero (const1 α₀) (const1 β₀) φ
    have htr := trace_boxH1Zero_eq_zero (const1 α₀) (const1 β₀) (fun _ ↦ hαβ) 0 uφ
    have hgr := boxH1_green_identity (const1 α₀) (const1 β₀) (fun _ ↦ hαβ) 0
      (w - w₀) (boxH1ZeroToH1 (const1 α₀) (const1 β₀) uφ)
    rw [htr.1, htr.2, inner_zero_right, inner_zero_right, sub_zero] at hgr
    have hdrv0 : h1Grad (const1 α₀) (const1 β₀) 0 (w - w₀) = 0 := by
      apply (boxToIntervalL2 α₀ β₀).injective
      change h1Deriv1D α₀ β₀ (w - w₀) = boxToIntervalL2 α₀ β₀ 0
      rw [map_zero, map_sub, hw₀_deriv, sub_self]
    rw [hdrv0, inner_zero_left, zero_add] at hgr
    change ⟪boxToIntervalL2 α₀ β₀ (h1Val (const1 α₀) (const1 β₀) (w - w₀)),
        boxToIntervalL2 α₀ β₀ (h1Grad (const1 α₀) (const1 β₀) 0
          (boxH1ZeroToH1 (const1 α₀) (const1 β₀) uφ))⟫_ℝ = 0
    rw [boxToIntervalL2_inner]
    exact hgr
  have hh0 : h = 0 := du_bois_reymond_1d α₀ β₀ hαβ h hmean horth
  have hval_eq : h1Val1D α₀ β₀ w = h1Val1D α₀ β₀ w₀ := by
    have : h1Val1D α₀ β₀ w - h1Val1D α₀ β₀ w₀ = h := (map_sub _ _ _).symm
    rw [hh0, sub_eq_zero] at this
    exact this
  refine ⟨fun t ↦ c + g0 t, continuous_const.add hg0_cont, ?_, ?_⟩
  · rw [hval_eq]; exact hw₀_val
  · intro s t _ _ _
    have hsub := intervalIntegral.integral_interval_sub_left
      (hind_int.intervalIntegrable (a := α₀) (b := t))
      (hind_int.intervalIntegrable (a := α₀) (b := s))
    dsimp only [g0]
    linarith [hsub]

private lemma cell_deriv_err_bound {α₀ β₀ a b : ℝ}
    (ha0 : α₀ ≤ a) (hab : a < b) (hb1 : b ≤ β₀) {u : BoxH1Zero1D α₀ β₀}
    {w : BoxH1OneD α₀ β₀} (huw : h1ZeroDeriv1D α₀ β₀ u = h1Val1D α₀ β₀ w)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_ae : (h1Val1D α₀ β₀ w : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀] g)
    (hg_int : ∀ s t : ℝ, α₀ ≤ s → s ≤ t → t ≤ β₀ → g t - g s =
      ∫ r in s..t, (Ioo α₀ β₀).indicator (h1Deriv1D α₀ β₀ w : ℝ → ℝ) r) :
    let h := b - a
    let c := (contRep1D α₀ β₀ u b - contRep1D α₀ β₀ u a) / h
    ∀ t ∈ Ioo a b, (g t - c) ^ 2 ≤
      h * ∫ r in Ioo a b, (h1Deriv1D α₀ β₀ w : ℝ → ℝ) r ^ 2 := by
  intro h c t ht
  have hh : 0 < h := sub_pos.mpr hab
  have hu_int : contRep1D α₀ β₀ u b - contRep1D α₀ β₀ u a = ∫ s in a..b, g s := by
    have heq : contRep1D α₀ β₀ u b - contRep1D α₀ β₀ u a = ∫ s in a..b,
        (Ioo α₀ β₀).indicator (h1ZeroDeriv1D α₀ β₀ u : ℝ → ℝ) s := by
      have hind_int : Integrable
          ((Ioo α₀ β₀).indicator (h1ZeroDeriv1D α₀ β₀ u : ℝ → ℝ)) volume :=
        IntegrableOn.integrable_indicator
          ((Lp.memLp (h1ZeroDeriv1D α₀ β₀ u)).integrable one_le_two) measurableSet_Ioo
      have hs := intervalIntegral.integral_interval_sub_left
        (hind_int.intervalIntegrable (a := α₀) (b := b))
        (hind_int.intervalIntegrable (a := α₀) (b := a))
      dsimp only [contRep1D]; exact hs
    rw [heq, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hsub_oo : Ioo a b ⊆ Ioo α₀ β₀ := fun s hs ↦
      ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩
    have hae_u : (h1ZeroDeriv1D α₀ β₀ u : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀] g :=
      huw ▸ hg_ae
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset hsub_oo hae_u)] with s hs_ae hs_m
    rw [indicator_of_mem (hsub_oo hs_m), hs_ae hs_m]
  let D : ℝ := ∫ r in Ioo a b, (h1Deriv1D α₀ β₀ w : ℝ → ℝ) r ^ 2
  have hdrv_int : IntegrableOn
      (fun r ↦ (h1Deriv1D α₀ β₀ w : ℝ → ℝ) r) (Ioo a b) volume :=
    IntegrableOn.mono_set ((Lp.memLp (h1Deriv1D α₀ β₀ w)).integrable one_le_two)
      (fun r hr ↦ ⟨ha0.trans_lt hr.1, hr.2.trans_le hb1⟩)
  have hdrv2_int :
      IntegrableOn (fun r ↦ (h1Deriv1D α₀ β₀ w : ℝ → ℝ) r ^ 2) (Ioo a b) volume :=
    (lp_sq_integrableOn (h1Deriv1D α₀ β₀ w)).mono_set
      (fun r hr ↦ ⟨ha0.trans_lt hr.1, hr.2.trans_le hb1⟩)
  have hi_drv : IntervalIntegrable
      (fun r ↦ |(h1Deriv1D α₀ β₀ w : ℝ → ℝ) r|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hdrv_int.abs
  have hi_drv2 : IntervalIntegrable
      (fun r ↦ |(h1Deriv1D α₀ β₀ w : ℝ → ℝ) r| ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    simpa [sq_abs] using hdrv2_int
  have hcs := intervalIntegral_sq_le hab.le hi_drv hi_drv2
  have hcs' : (∫ r in Ioo a b, |(h1Deriv1D α₀ β₀ w : ℝ → ℝ) r|) ^ 2 ≤ h * D := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hcs
    simpa [sq_abs, h, D] using hcs
  have hdiff_le : ∀ s ∈ Icc a b, |g t - g s| ≤
      ∫ r in Ioo a b, |(h1Deriv1D α₀ β₀ w : ℝ → ℝ) r| := fun s hs ↦ by
    rcases le_or_gt s t with hst | hts
    · have hst' := hg_int s t (ha0.trans hs.1) hst (ht.2.le.trans hb1)
      rw [hst']
      refine (intervalIntegral.abs_integral_le_integral_abs hst).trans ?_
      rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
      refine (setIntegral_congr_fun measurableSet_Ioo
        (g := fun r ↦ |(h1Deriv1D α₀ β₀ w : ℝ → ℝ) r|) fun r hr ↦ by
        have hr_oo : r ∈ Ioo α₀ β₀ :=
          ⟨ha0.trans_lt (hs.1.trans_lt hr.1), (hr.2.trans_le ht.2.le).trans_le hb1⟩
        rw [indicator_of_mem hr_oo]).trans_le ?_
      exact setIntegral_mono_set hdrv_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (LE.le.eventuallySubset fun r hr ↦
          ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2.le⟩)
    · have hts' := hg_int t s (ha0.trans ht.1.le) hts.le (hs.2.trans hb1)
      rw [abs_sub_comm, hts']
      refine (intervalIntegral.abs_integral_le_integral_abs hts.le).trans ?_
      rw [intervalIntegral.integral_of_le hts.le, integral_Ioc_eq_integral_Ioo]
      refine (setIntegral_congr_fun measurableSet_Ioo
        (g := fun r ↦ |(h1Deriv1D α₀ β₀ w : ℝ → ℝ) r|) fun r hr ↦ by
        have hr_oo : r ∈ Ioo α₀ β₀ :=
          ⟨ha0.trans_lt (ht.1.le.trans_lt hr.1), (hr.2.trans_le hs.2).trans_le hb1⟩
        rw [indicator_of_mem hr_oo]).trans_le ?_
      exact setIntegral_mono_set hdrv_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (LE.le.eventuallySubset fun r hr ↦
          ⟨ht.1.le.trans_lt hr.1, hr.2.trans_le hs.2⟩)
  let Iabs : ℝ := ∫ r in Ioo a b, |(h1Deriv1D α₀ β₀ w : ℝ → ℝ) r|
  have havg_eq : h * (g t - c) = ∫ s in a..b, (g t - g s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg_cont.intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, ← hu_int]
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    dsimp only [c, h]
    field_simp [hba_ne]
  have hmul_abs : h * |g t - c| ≤ h * Iabs := by
    have habs_eq : h * |g t - c| = |∫ s in a..b, (g t - g s)| := by
      rw [← havg_eq, abs_mul, abs_of_pos hh]
    rw [habs_eq]
    refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
    have hm : (∫ s in a..b, |g t - g s|) ≤ ∫ _ in a..b, Iabs :=
      intervalIntegral.integral_mono_on hab.le
        ((continuous_const.sub hg_cont).abs.intervalIntegrable a b)
        intervalIntegrable_const fun s hs ↦ hdiff_le s hs
    simpa [intervalIntegral.integral_const, smul_eq_mul, h] using hm
  have hpt_le : |g t - c| ≤ Iabs := le_of_mul_le_mul_left hmul_abs hh
  have hIabs_nn : 0 ≤ Iabs := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  have hsq : (g t - c) ^ 2 ≤ Iabs ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hIabs_nn).mpr hpt_le
  exact hsq.trans hcs'

/-- **Optimal `O(h)` P1 nodal interpolation derivative error (`H¹` seminorm)**:
if `u' = w ∈ H¹(α₀, β₀)`, then `‖(u - I_h u)'‖_{L²} ≤ h ‖w'‖_{L²}`. -/
@[main_result, folklore]
theorem p1Interpolant_deriv_err_le {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    {u : BoxH1Zero1D α₀ β₀} {w : BoxH1OneD α₀ β₀}
    (huw : h1ZeroDeriv1D α₀ β₀ u = h1Val1D α₀ β₀ w) :
    ‖h1ZeroDeriv1D α₀ β₀
        (u - (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀))‖ ≤
      p1MeshSize α₀ β₀ N * ‖h1Deriv1D α₀ β₀ w‖ := by
  let h := p1MeshSize α₀ β₀ N
  have hh : 0 < h := p1MeshSize_pos hαβ N
  obtain ⟨g, hg_cont, hg_ae, hg_int⟩ := h1OneD_eq_antideriv hαβ w
  let e := u - (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hh.le (norm_nonneg _))).mp ?_
  rw [mul_pow, lp_norm_sq_eq_sum_cells hαβ N (h1ZeroDeriv1D α₀ β₀ e),
    lp_norm_sq_eq_sum_cells hαβ N (h1Deriv1D α₀ β₀ w), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let a := p1Node α₀ β₀ N k.1
  let b := p1Node α₀ β₀ N (k.1 + 1)
  let c := (contRep1D α₀ β₀ u b - contRep1D α₀ β₀ u a) / h
  have ha0 : α₀ ≤ a :=
    (p1Node_zero α₀ β₀ N).symm.trans_le (p1Node_mono hαβ N (Nat.zero_le _))
  have hab : a < b := p1Node_strictMono hαβ N (Nat.lt_succ_self _)
  have hb1 : b ≤ β₀ := (p1Node_mono hαβ N k.2).trans_eq (p1Node_last N)
  have hba : b - a = h := p1Node_step α₀ β₀ N k.1
  have hsub_oo : Ioo a b ⊆ Ioo α₀ β₀ := fun s hs ↦
    ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩
  have he_ae : (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ g t - c := by
    have he_sub : (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀]
        fun t ↦ (h1ZeroDeriv1D α₀ β₀ u : ℝ → ℝ) t -
          (h1ZeroDeriv1D α₀ β₀
            (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀) : ℝ → ℝ) t := by
      dsimp only [e]; rw [map_sub]
      exact Lp.coeFn_sub _ _
    have he_sub_c := ae_restrict_of_ae_restrict_of_subset hsub_oo he_sub
    have hu_ae_c := ae_restrict_of_ae_restrict_of_subset hsub_oo (huw ▸ hg_ae)
    have hI_ae_c := p1Interpolant_deriv_const_ae hαβ N u k
    filter_upwards [he_sub_c, hu_ae_c, hI_ae_c] with t h1 h2 h3
    rw [h1, h2, h3]
  have h_pt := cell_deriv_err_bound ha0 hab hb1 huw hg_cont hg_ae hg_int
  rw [hba] at h_pt
  let D : ℝ := ∫ r in Ioo a b, (h1Deriv1D α₀ β₀ w : ℝ → ℝ) r ^ 2
  have he_eq : ∫ t in Ioo a b, (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) t ^ 2 =
      ∫ t in Ioo a b, (g t - c) ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp he_ae] with t ht ht_m
    rw [ht ht_m]
  rw [he_eq]
  have h_le : ∫ t in Ioo a b, (g t - c) ^ 2 ≤ ∫ _ in Ioo a b, h * D := by
    refine setIntegral_mono_on
      (((hg_cont.sub continuous_const).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
      fun t ht ↦ h_pt t ht
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le, hba] at h_le
  exact h_le.trans_eq (by ring)

/-- **Optimal `O(h²)` P1 nodal interpolation `L²` error**: if `u' = w ∈ H¹(α₀, β₀)`,
then `‖u - I_h u‖_{L²} ≤ h² ‖w'‖_{L²}`. -/
@[main_result, folklore]
theorem p1Interpolant_val_err_le {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    {u : BoxH1Zero1D α₀ β₀} {w : BoxH1OneD α₀ β₀}
    (huw : h1ZeroDeriv1D α₀ β₀ u = h1Val1D α₀ β₀ w) :
    ‖h1ZeroVal1D α₀ β₀
        (u - (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀))‖ ≤
      p1MeshSize α₀ β₀ N ^ 2 * ‖h1Deriv1D α₀ β₀ w‖ := by
  let h := p1MeshSize α₀ β₀ N
  have hh : 0 < h := p1MeshSize_pos hαβ N
  let e := u - (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀)
  have hval_le_drv : ‖h1ZeroVal1D α₀ β₀ e‖ ≤ h * ‖h1ZeroDeriv1D α₀ β₀ e‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hh.le (norm_nonneg _))).mp ?_
    rw [mul_pow, lp_norm_sq_eq_sum_cells hαβ N (h1ZeroVal1D α₀ β₀ e),
      lp_norm_sq_eq_sum_cells hαβ N (h1ZeroDeriv1D α₀ β₀ e), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let a := p1Node α₀ β₀ N k.1
    let b := p1Node α₀ β₀ N (k.1 + 1)
    have ha0 : α₀ ≤ a :=
      (p1Node_zero α₀ β₀ N).symm.trans_le (p1Node_mono hαβ N (Nat.zero_le _))
    have hab : a < b := p1Node_strictMono hαβ N (Nat.lt_succ_self _)
    have hb1 : b ≤ β₀ := (p1Node_mono hαβ N k.2).trans_eq (p1Node_last N)
    have hba : b - a = h := p1Node_step α₀ β₀ N k.1
    have hsub_oo : Ioo a b ⊆ Ioo α₀ β₀ := fun s hs ↦
      ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩
    have hea : contRep1D α₀ β₀ e a = 0 := by
      dsimp only [e]
      rw [contRep1D_sub, p1Interpolant_node hαβ N u (by omega), sub_self]
    have hcont_e : Continuous (contRep1D α₀ β₀ e) := by
      have h_eq : contRep1D α₀ β₀ e = fun t ↦ ∫ s in α₀..t,
          (Ioo α₀ β₀).indicator (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s := rfl
      rw [h_eq]
      have hind_int : Integrable
          ((Ioo α₀ β₀).indicator (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ)) volume :=
        IntegrableOn.integrable_indicator
          ((Lp.memLp (h1ZeroDeriv1D α₀ β₀ e)).integrable one_le_two) measurableSet_Ioo
      exact intervalIntegral.continuous_primitive (fun _ _ ↦ hind_int.intervalIntegrable) α₀
    have he_ae : (h1ZeroVal1D α₀ β₀ e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        contRep1D α₀ β₀ e :=
      ae_restrict_of_ae_restrict_of_subset hsub_oo (contRep1D_ae_eq α₀ β₀ hαβ e).symm
    have hdrv_int :
        IntegrableOn (fun s ↦ (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s) (Ioo a b) volume :=
      IntegrableOn.mono_set ((Lp.memLp (h1ZeroDeriv1D α₀ β₀ e)).integrable one_le_two) hsub_oo
    have hdrv2_int : IntegrableOn
        (fun s ↦ (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s ^ 2) (Ioo a b) volume :=
      (lp_sq_integrableOn (h1ZeroDeriv1D α₀ β₀ e)).mono_set hsub_oo
    have hi_drv : IntervalIntegrable
        (fun s ↦ |(h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s|) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hdrv_int.abs
    have hi_drv2 : IntervalIntegrable
        (fun s ↦ |(h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s| ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      simpa [sq_abs] using hdrv2_int
    have hcs := intervalIntegral_sq_le hab.le hi_drv hi_drv2
    let D : ℝ := ∫ s in Ioo a b, (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s ^ 2
    have hcs' :
        (∫ s in Ioo a b, |(h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s|) ^ 2 ≤ h * D := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hcs
      simpa [sq_abs, hba, D] using hcs
    have hpt : ∀ t ∈ Ioo a b, contRep1D α₀ β₀ e t ^ 2 ≤ h * D := fun t ht ↦ by
      have hind_int : Integrable
          ((Ioo α₀ β₀).indicator (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ)) volume :=
        IntegrableOn.integrable_indicator
          ((Lp.memLp (h1ZeroDeriv1D α₀ β₀ e)).integrable one_le_two) measurableSet_Ioo
      have he_t : contRep1D α₀ β₀ e t = ∫ s in a..t,
          (Ioo α₀ β₀).indicator (h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s := by
        have hs := intervalIntegral.integral_interval_sub_left
          (hind_int.intervalIntegrable (a := α₀) (b := t))
          (hind_int.intervalIntegrable (a := α₀) (b := a))
        change contRep1D α₀ β₀ e t - contRep1D α₀ β₀ e a = _ at hs
        rw [hea, sub_zero] at hs
        exact hs
      have habs : |contRep1D α₀ β₀ e t| ≤
          ∫ s in Ioo a b, |(h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s| := by
        rw [he_t]
        refine (intervalIntegral.abs_integral_le_integral_abs ht.1.le).trans ?_
        rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
        refine (setIntegral_congr_fun measurableSet_Ioo
          (g := fun s ↦ |(h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s|) fun s hs ↦ by
          have hs_oo : s ∈ Ioo α₀ β₀ :=
            ⟨ha0.trans_lt hs.1, (hs.2.trans_le ht.2.le).trans_le hb1⟩
          rw [indicator_of_mem hs_oo]).trans_le ?_
        exact setIntegral_mono_set hdrv_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (LE.le.eventuallySubset fun s hs ↦ ⟨hs.1, hs.2.trans_le ht.2.le⟩)
      have hnn : 0 ≤ ∫ s in Ioo a b, |(h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s| :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
      have hsq : contRep1D α₀ β₀ e t ^ 2 ≤
          (∫ s in Ioo a b, |(h1ZeroDeriv1D α₀ β₀ e : ℝ → ℝ) s|) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hnn).mpr habs
      exact hsq.trans hcs'
    have he_eq : ∫ t in Ioo a b, (h1ZeroVal1D α₀ β₀ e : ℝ → ℝ) t ^ 2 =
        ∫ t in Ioo a b, contRep1D α₀ β₀ e t ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp he_ae] with t ht ht_m
      rw [ht ht_m]
    rw [he_eq]
    have h_le : ∫ t in Ioo a b, contRep1D α₀ β₀ e t ^ 2 ≤ ∫ _ in Ioo a b, h * D :=
      setIntegral_mono_on ((hcont_e.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le, hba] at h_le
    exact h_le.trans_eq (by ring)
  calc ‖h1ZeroVal1D α₀ β₀ e‖ ≤ h * ‖h1ZeroDeriv1D α₀ β₀ e‖ := hval_le_drv
    _ ≤ h * (h * ‖h1Deriv1D α₀ β₀ w‖) :=
        mul_le_mul_of_nonneg_left (p1Interpolant_deriv_err_le hαβ N huw) hh.le
    _ = h ^ 2 * ‖h1Deriv1D α₀ β₀ w‖ := by ring

/-- **Optimal `O(h)` P1 nodal interpolation `H¹` norm error**: if `u' = w ∈ H¹(α₀, β₀)`,
then `‖u - I_h u‖_{H¹} ≤ √(1 + (β₀ - α₀)²) h ‖w'‖_{L²}`. -/
@[main_result, folklore]
theorem p1Interpolant_h1_err_le {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ)
    {u : BoxH1Zero1D α₀ β₀} {w : BoxH1OneD α₀ β₀}
    (huw : h1ZeroDeriv1D α₀ β₀ u = h1Val1D α₀ β₀ w) :
    ‖u - (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀)‖ ≤
      √(1 + (β₀ - α₀) ^ 2) * p1MeshSize α₀ β₀ N * ‖h1Deriv1D α₀ β₀ w‖ := by
  let e := u - (p1Interpolant α₀ β₀ hαβ N u : BoxH1Zero1D α₀ β₀)
  let h := p1MeshSize α₀ β₀ N
  have hh : 0 < h := p1MeshSize_pos hαβ N
  have hle : h ≤ β₀ - α₀ := p1MeshSize_le hαβ N
  have hp :
      ‖h1ZeroVal1D α₀ β₀ e‖ ≤ (β₀ - α₀) * ‖h1ZeroDeriv1D α₀ β₀ e‖ := by
    have hraw := poincare_boxH1Zero (const1 α₀) (const1 β₀) (fun _ ↦ hαβ) 0 e
    simpa only [← h1ZeroVal1D_norm, ← h1ZeroDeriv1D_norm, const1] using hraw
  have hdrv := p1Interpolant_deriv_err_le hαβ N huw
  have hnorm_sq :
      ‖e‖ ^ 2 ≤ (1 + (β₀ - α₀) ^ 2) * (h * ‖h1Deriv1D α₀ β₀ w‖) ^ 2 := by
    have hbox := boxH1Zero_norm_sq (a := const1 α₀) (b := const1 β₀) e
    rw [Fin.sum_univ_one, ← h1ZeroVal1D_norm, ← h1ZeroDeriv1D_norm] at hbox
    have hv2 : ‖h1ZeroVal1D α₀ β₀ e‖ ^ 2 ≤
        (β₀ - α₀) ^ 2 * ‖h1ZeroDeriv1D α₀ β₀ e‖ ^ 2 := by
      have hsq := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (sub_pos.mpr hαβ).le (norm_nonneg _))).mpr hp
      rwa [mul_pow] at hsq
    have hd2 : ‖h1ZeroDeriv1D α₀ β₀ e‖ ^ 2 ≤ (h * ‖h1Deriv1D α₀ β₀ w‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hh.le (norm_nonneg _))).mpr hdrv
    calc ‖e‖ ^ 2 =
          ‖h1ZeroVal1D α₀ β₀ e‖ ^ 2 + ‖h1ZeroDeriv1D α₀ β₀ e‖ ^ 2 := hbox
      _ ≤ (1 + (β₀ - α₀) ^ 2) * ‖h1ZeroDeriv1D α₀ β₀ e‖ ^ 2 := by nlinarith
      _ ≤ (1 + (β₀ - α₀) ^ 2) * (h * ‖h1Deriv1D α₀ β₀ w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
  have hfin : ‖e‖ ≤ √(1 + (β₀ - α₀) ^ 2) * (h * ‖h1Deriv1D α₀ β₀ w‖) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (hnorm_sq.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring))
  simpa only [mul_assoc] using hfin

end P1InterpolationError

section P1GalerkinError

/-- Constant-coefficient 1D elliptic Dirichlet bilinear form `-κ_c y'' + c₀ y` on
`BoxH1Zero1D α₀ β₀`. -/
def p1DirichletForm (α₀ β₀ κ_c c₀ : ℝ) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) :
    BoxH1Zero1D α₀ β₀ →L[ℝ] StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
  ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])

theorem p1DirichletForm_isCoercive (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) :
    IsCoercive (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀) :=
  ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])

lemma p1DirichletForm_apply {α₀ β₀ κ_c c₀ : ℝ} (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (u v : BoxH1Zero1D α₀ β₀) :
    p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀ u v =
      κ_c * ⟪h1ZeroDeriv1D α₀ β₀ u, h1ZeroDeriv1D α₀ β₀ v⟫_ℝ +
        c₀ * ⟪h1ZeroVal1D α₀ β₀ u, h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
  dsimp only [p1DirichletForm]
  rw [ellipticDirichletForm_apply, Fin.sum_univ_one]
  have h1 : ⟪lpMulOp (boxMeasure (const1 α₀) (const1 β₀)) (fun _ ↦ κ_c)
      aestronglyMeasurable_const hκ.le (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (h1ZeroGrad (const1 α₀) (const1 β₀) 0 u),
      h1ZeroGrad (const1 α₀) (const1 β₀) 0 v⟫_ℝ =
      κ_c * ⟪h1ZeroDeriv1D α₀ β₀ u, h1ZeroDeriv1D α₀ β₀ v⟫_ℝ := by
    change _ = κ_c * ⟪boxToIntervalL2 α₀ β₀ (h1ZeroGrad (const1 α₀) (const1 β₀) 0 u),
      boxToIntervalL2 α₀ β₀ (h1ZeroGrad (const1 α₀) (const1 β₀) 0 v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def,
      ← integral_const_mul κ_c]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  have h2 : ⟪lpMulOp (boxMeasure (const1 α₀) (const1 β₀)) (fun _ ↦ c₀)
      aestronglyMeasurable_const hc₀
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
      (h1ZeroVal (const1 α₀) (const1 β₀) u),
      h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ =
      c₀ * ⟪h1ZeroVal1D α₀ β₀ u, h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
    change _ = c₀ * ⟪boxToIntervalL2 α₀ β₀ (h1ZeroVal (const1 α₀) (const1 β₀) u),
      boxToIntervalL2 α₀ β₀ (h1ZeroVal (const1 α₀) (const1 β₀) v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def,
      ← integral_const_mul c₀]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  rw [h1, h2]

lemma p1DirichletForm_symm {α₀ β₀ κ_c c₀ : ℝ} (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (u v : BoxH1Zero1D α₀ β₀) :
    p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀ u v =
      p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀ v u := by
  rw [p1DirichletForm_apply, p1DirichletForm_apply, real_inner_comm (h1ZeroDeriv1D α₀ β₀ u),
    real_inner_comm (h1ZeroVal1D α₀ β₀ u)]

lemma p1DirichletForm_coercive_explicit {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) (v : BoxH1Zero1D α₀ β₀) :
    κ_c / (1 + (β₀ - α₀) ^ 2) * ‖v‖ * ‖v‖ ≤
      p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀ v v := by
  rw [p1DirichletForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hp := poincare_boxH1Zero_norm_sq (const1 α₀) (const1 β₀) (fun _ ↦ hαβ) 0 v
  rw [Fin.sum_univ_one, ← h1ZeroDeriv1D_norm] at hp
  have hp' : ‖v‖ ^ 2 ≤ (1 + (β₀ - α₀) ^ 2) * ‖h1ZeroDeriv1D α₀ β₀ v‖ ^ 2 := by
    simpa only [const1] using hp
  have hc_pos : (0 : ℝ) < 1 + (β₀ - α₀) ^ 2 := by positivity
  have h1 : κ_c / (1 + (β₀ - α₀) ^ 2) * ‖v‖ * ‖v‖ ≤
      κ_c * ‖h1ZeroDeriv1D α₀ β₀ v‖ ^ 2 := by
    rw [mul_assoc, ← pow_two, div_mul_eq_mul_div, div_le_iff₀ hc_pos]
    have hmul := mul_le_mul_of_nonneg_left hp' hκ.le
    linarith
  have h2 : 0 ≤ c₀ * ‖h1ZeroVal1D α₀ β₀ v‖ ^ 2 := mul_nonneg hc₀ (sq_nonneg _)
  linarith

lemma p1DirichletForm_abs_le {α₀ β₀ κ_c c₀ : ℝ} (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (u v : BoxH1Zero1D α₀ β₀) :
    |p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀ u v| ≤
      (κ_c + c₀) * ‖u‖ * ‖v‖ := by
  rw [p1DirichletForm_apply]
  have hbox_le : ∀ w : BoxH1Zero1D α₀ β₀,
      ‖h1ZeroDeriv1D α₀ β₀ w‖ ≤ ‖w‖ ∧
        ‖h1ZeroVal1D α₀ β₀ w‖ ≤ ‖w‖ := fun w ↦ by
    have hb := boxH1Zero_norm_sq (a := const1 α₀) (b := const1 β₀) w
    rw [Fin.sum_univ_one, ← h1ZeroVal1D_norm, ← h1ZeroDeriv1D_norm] at hb
    exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by nlinarith [sq_nonneg ‖h1ZeroVal1D α₀ β₀ w‖]),
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by nlinarith [sq_nonneg ‖h1ZeroDeriv1D α₀ β₀ w‖])⟩
  have hd_u : ‖h1ZeroDeriv1D α₀ β₀ u‖ ≤ ‖u‖ := (hbox_le u).1
  have hd_v : ‖h1ZeroDeriv1D α₀ β₀ v‖ ≤ ‖v‖ := (hbox_le v).1
  have hv_u : ‖h1ZeroVal1D α₀ β₀ u‖ ≤ ‖u‖ := (hbox_le u).2
  have hv_v : ‖h1ZeroVal1D α₀ β₀ v‖ ≤ ‖v‖ := (hbox_le v).2
  calc |κ_c * ⟪h1ZeroDeriv1D α₀ β₀ u, h1ZeroDeriv1D α₀ β₀ v⟫_ℝ +
        c₀ * ⟪h1ZeroVal1D α₀ β₀ u, h1ZeroVal1D α₀ β₀ v⟫_ℝ|
      ≤ κ_c * |⟪h1ZeroDeriv1D α₀ β₀ u, h1ZeroDeriv1D α₀ β₀ v⟫_ℝ| +
        c₀ * |⟪h1ZeroVal1D α₀ β₀ u, h1ZeroVal1D α₀ β₀ v⟫_ℝ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg hc₀]
    _ ≤ κ_c * (‖u‖ * ‖v‖) + c₀ * (‖u‖ * ‖v‖) := by
        gcongr
        · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hd_u hd_v (norm_nonneg _)
            (norm_nonneg _))
        · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hv_u hv_v (norm_nonneg _)
            (norm_nonneg _))
    _ = (κ_c + c₀) * ‖u‖ * ‖v‖ := by ring

/-- Explicit `H²` regularity constant `κ⁻¹ + c₀ (β₀ - α₀)² κ⁻²`. -/
def p1RegConst (α₀ β₀ κ_c c₀ : ℝ) : ℝ :=
  κ_c⁻¹ + c₀ * (β₀ - α₀) ^ 2 * κ_c⁻¹ ^ 2

/-- Explicit `H¹` P1 Galerkin error constant. -/
def p1H1ErrorConst (α₀ β₀ κ_c c₀ : ℝ) : ℝ :=
  ((κ_c + c₀) / (κ_c / (1 + (β₀ - α₀) ^ 2))) *
    √(1 + (β₀ - α₀) ^ 2) * p1RegConst α₀ β₀ κ_c c₀

/-- Explicit `L²` Aubin–Nitsche P1 Galerkin error constant. -/
def p1L2ErrorConst (α₀ β₀ κ_c c₀ : ℝ) : ℝ :=
  (κ_c + c₀) * √(1 + (β₀ - α₀) ^ 2) * p1RegConst α₀ β₀ κ_c c₀ *
    p1H1ErrorConst α₀ β₀ κ_c c₀

lemma p1RegConst_nonneg {α₀ β₀ κ_c c₀ : ℝ} (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) :
    0 ≤ p1RegConst α₀ β₀ κ_c c₀ := by
  unfold p1RegConst; positivity

lemma p1H1ErrorConst_nonneg {α₀ β₀ κ_c c₀ : ℝ} (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) :
    0 ≤ p1H1ErrorConst α₀ β₀ κ_c c₀ := by
  unfold p1H1ErrorConst
  have := p1RegConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
  positivity

lemma p1L2ErrorConst_nonneg {α₀ β₀ κ_c c₀ : ℝ} (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) :
    0 ≤ p1L2ErrorConst α₀ β₀ κ_c c₀ := by
  unfold p1L2ErrorConst
  have := p1RegConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
  have := p1H1ErrorConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
  positivity

private lemma p1DirichletSolution_deriv {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    ∃ w : BoxH1OneD α₀ β₀,
      h1ZeroDeriv1D α₀ β₀
        (solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
          (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
          (h1ZeroL2Dual (const1 α₀) (const1 β₀) f)) = h1Val1D α₀ β₀ w ∧
      ‖h1Deriv1D α₀ β₀ w‖ ≤ p1RegConst α₀ β₀ κ_c c₀ * ‖f‖ := by
  obtain ⟨w, hw_val, -, hw_norm⟩ :=
    dirichlet1D_h2_regularity α₀ β₀ κ_c c₀ hαβ hκ hc₀ f
  refine ⟨w, ?_, ?_⟩
  · change h1ZeroDeriv1D α₀ β₀
      (dirichletEllipticSolution (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
        (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ hc₀)
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
        (h1ZeroL2Dual (const1 α₀) (const1 β₀) f)) = _
    change boxToIntervalL2 α₀ β₀ (h1ZeroGrad (const1 α₀) (const1 β₀) 0 _) =
      boxToIntervalL2 α₀ β₀ (h1Val (const1 α₀) (const1 β₀) w)
    exact congrArg (boxToIntervalL2 α₀ β₀) hw_val
  · rw [h1Deriv1D_norm]; exact hw_norm

/-- **Optimal `O(h)` `H¹` Galerkin error for 1D P1 FEM**: for `f ∈ L²(α₀, β₀)`,
the P1 Galerkin approximation `y_h ∈ V_h` to the weak Dirichlet solution
`y ∈ BoxH1Zero1D α₀ β₀` satisfies `‖y - y_h‖_{H¹} ≤ C_{H¹} h ‖f‖_{L²}`. -/
@[main_result, folklore]
theorem p1_galerkin_h1_error_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) (N : ℕ)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    let a := p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀
    let hco := p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀
    let y := solutionOperator a hco (h1ZeroL2Dual (const1 α₀) (const1 β₀) f)
    let yh := galerkinSolutionOperator a hco (p1Space α₀ β₀ hαβ N)
      (h1ZeroL2Dual (const1 α₀) (const1 β₀) f)
    ‖y - (yh : BoxH1Zero1D α₀ β₀)‖ ≤
      p1H1ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N * ‖f‖ := by
  intro a hco y yh
  obtain ⟨w, huw, hw_drv⟩ := p1DirichletSolution_deriv hαβ hκ hc₀ f
  have hinterp := p1Interpolant_h1_err_le hαβ N huw
  let Iy := p1Interpolant α₀ β₀ hαβ N y
  have hcea : ‖y - (yh : BoxH1Zero1D α₀ β₀)‖ ≤
      ((κ_c + c₀) / (κ_c / (1 + (β₀ - α₀) ^ 2))) *
        ‖y - (Iy : BoxH1Zero1D α₀ β₀)‖ := by
    let e := y - (yh : BoxH1Zero1D α₀ β₀)
    let cmin := κ_c / (1 + (β₀ - α₀) ^ 2)
    have hcmin : 0 < cmin := div_pos hκ (by positivity)
    have horth := galerkin_orthogonality a hco (p1Space α₀ β₀ hαβ N)
      (h1ZeroL2Dual (const1 α₀) (const1 β₀) f) (Iy - yh)
    have heq : a e e = a e (y - (Iy : BoxH1Zero1D α₀ β₀)) := by
      have hsub : e = (y - (Iy : BoxH1Zero1D α₀ β₀)) +
          ((Iy - yh : p1Space α₀ β₀ hαβ N) : BoxH1Zero1D α₀ β₀) := by
        simp only [e, Submodule.coe_sub]; abel
      calc a e e = a e ((y - (Iy : BoxH1Zero1D α₀ β₀)) +
              ((Iy - yh : p1Space α₀ β₀ hαβ N) : BoxH1Zero1D α₀ β₀)) :=
            congrArg (a e) hsub
        _ = a e (y - (Iy : BoxH1Zero1D α₀ β₀)) +
              a e ((Iy - yh : p1Space α₀ β₀ hαβ N) : BoxH1Zero1D α₀ β₀) :=
            map_add _ _ _
        _ = a e (y - (Iy : BoxH1Zero1D α₀ β₀)) + 0 := by rw [horth]
        _ = _ := add_zero _
    have hco_e := p1DirichletForm_coercive_explicit hαβ hκ hc₀ e
    have habs_e := p1DirichletForm_abs_le hκ hc₀ e (y - (Iy : BoxH1Zero1D α₀ β₀))
    have hcs : cmin * ‖e‖ * ‖e‖ ≤
        (κ_c + c₀) * ‖e‖ * ‖y - (Iy : BoxH1Zero1D α₀ β₀)‖ :=
      hco_e.trans (heq ▸ (le_abs_self _).trans habs_e)
    by_cases he0 : ‖e‖ = 0
    · rw [he0]; positivity
    · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
      have hmul : cmin * ‖e‖ ≤
          (κ_c + c₀) * ‖y - (Iy : BoxH1Zero1D α₀ β₀)‖ := by nlinarith
      calc ‖e‖ = cmin⁻¹ * (cmin * ‖e‖) := by field_simp [hcmin.ne']
        _ ≤ cmin⁻¹ * ((κ_c + c₀) * ‖y - (Iy : BoxH1Zero1D α₀ β₀)‖) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hcmin.le)
        _ = _ := by ring
  calc ‖y - (yh : BoxH1Zero1D α₀ β₀)‖
      ≤ ((κ_c + c₀) / (κ_c / (1 + (β₀ - α₀) ^ 2))) *
          ‖y - (Iy : BoxH1Zero1D α₀ β₀)‖ := hcea
    _ ≤ ((κ_c + c₀) / (κ_c / (1 + (β₀ - α₀) ^ 2))) *
          (√(1 + (β₀ - α₀) ^ 2) * p1MeshSize α₀ β₀ N *
            ‖h1Deriv1D α₀ β₀ w‖) :=
        mul_le_mul_of_nonneg_left hinterp (by positivity)
    _ ≤ ((κ_c + c₀) / (κ_c / (1 + (β₀ - α₀) ^ 2))) *
          (√(1 + (β₀ - α₀) ^ 2) * p1MeshSize α₀ β₀ N *
            (p1RegConst α₀ β₀ κ_c c₀ * ‖f‖)) := by
        have hreg_nn := p1RegConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
        have hm_nn : 0 ≤ √(1 + (β₀ - α₀) ^ 2) * p1MeshSize α₀ β₀ N :=
          mul_nonneg (Real.sqrt_nonneg _) (p1MeshSize_pos hαβ N).le
        gcongr
    _ = p1H1ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N * ‖f‖ := by
        unfold p1H1ErrorConst; ring

/-- **Optimal `O(h²)` `L²` Galerkin error via Aubin–Nitsche duality**: using the
dual `H²` regularity problem `-κ_c z'' + c₀ z = y - y_h`, the 1D P1 Galerkin
error satisfies `‖y - y_h‖_{L²} ≤ C_{L²} h² ‖f‖_{L²}`. -/
@[main_result, folklore]
theorem p1_galerkin_l2_error_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) (N : ℕ)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    let a := p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀
    let hco := p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀
    let y := solutionOperator a hco (h1ZeroL2Dual (const1 α₀) (const1 β₀) f)
    let yh := galerkinSolutionOperator a hco (p1Space α₀ β₀ hαβ N)
      (h1ZeroL2Dual (const1 α₀) (const1 β₀) f)
    ‖h1ZeroVal1D α₀ β₀ (y - (yh : BoxH1Zero1D α₀ β₀))‖ ≤
      p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 * ‖f‖ := by
  intro a hco y yh
  let e := y - (yh : BoxH1Zero1D α₀ β₀)
  let fe : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)) :=
    h1ZeroVal (const1 α₀) (const1 β₀) e
  let z := solutionOperator a hco (h1ZeroL2Dual (const1 α₀) (const1 β₀) fe)
  have hnorm_fe : ‖fe‖ = ‖h1ZeroVal1D α₀ β₀ e‖ :=
    (h1ZeroVal1D_norm α₀ β₀ e).symm
  obtain ⟨wz, huz, hwz_raw⟩ := p1DirichletSolution_deriv hαβ hκ hc₀ fe
  have hwz_drv : ‖h1Deriv1D α₀ β₀ wz‖ ≤
      p1RegConst α₀ β₀ κ_c c₀ * ‖h1ZeroVal1D α₀ β₀ e‖ := by
    rw [← hnorm_fe]; exact hwz_raw
  let Iz := p1Interpolant α₀ β₀ hαβ N z
  have hinterp_z := p1Interpolant_h1_err_le hαβ N huz
  have h_e2 : ‖h1ZeroVal1D α₀ β₀ e‖ ^ 2 =
      a e (z - (Iz : BoxH1Zero1D α₀ β₀)) := by
    have hz_spec :=
      solutionOperator_spec a hco (h1ZeroL2Dual (const1 α₀) (const1 β₀) fe) e
    rw [h1ZeroL2Dual_apply] at hz_spec
    have hnorm_sq : ‖h1ZeroVal1D α₀ β₀ e‖ ^ 2 = a z e := by
      rw [← hnorm_fe, ← real_inner_self_eq_norm_sq]
      exact hz_spec.symm
    have horth : a e (Iz : BoxH1Zero1D α₀ β₀) = 0 :=
      galerkin_orthogonality a hco (p1Space α₀ β₀ hαβ N)
        (h1ZeroL2Dual (const1 α₀) (const1 β₀) f) Iz
    have heq_sub : a e (z - (Iz : BoxH1Zero1D α₀ β₀)) = a e z := by
      rw [map_sub, horth, sub_zero]
    rw [hnorm_sq, p1DirichletForm_symm hκ hc₀ z e, ← heq_sub]
  have h_e_h1 := p1_galerkin_h1_error_le hαβ hκ hc₀ N f
  dsimp only at h_e_h1
  have hC_reg : 0 ≤ p1RegConst α₀ β₀ κ_c c₀ := p1RegConst_nonneg hκ hc₀
  have hC_h1 : 0 ≤ p1H1ErrorConst α₀ β₀ κ_c c₀ := p1H1ErrorConst_nonneg hκ hc₀
  have hh_nn : 0 ≤ p1MeshSize α₀ β₀ N := (p1MeshSize_pos hαβ N).le
  have h_z_bnd : ‖z - (Iz : BoxH1Zero1D α₀ β₀)‖ ≤
      √(1 + (β₀ - α₀) ^ 2) * p1MeshSize α₀ β₀ N *
        (p1RegConst α₀ β₀ κ_c c₀ * ‖h1ZeroVal1D α₀ β₀ e‖) :=
    hinterp_z.trans (mul_le_mul_of_nonneg_left hwz_drv (by positivity))
  have h_sq_le : ‖h1ZeroVal1D α₀ β₀ e‖ ^ 2 ≤
      (p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 * ‖f‖) *
        ‖h1ZeroVal1D α₀ β₀ e‖ := by
    calc ‖h1ZeroVal1D α₀ β₀ e‖ ^ 2
        = a e (z - (Iz : BoxH1Zero1D α₀ β₀)) := h_e2
      _ ≤ |a e (z - (Iz : BoxH1Zero1D α₀ β₀))| := le_abs_self _
      _ ≤ (κ_c + c₀) * ‖e‖ * ‖z - (Iz : BoxH1Zero1D α₀ β₀)‖ :=
          p1DirichletForm_abs_le hκ hc₀ e (z - (Iz : BoxH1Zero1D α₀ β₀))
      _ ≤ (κ_c + c₀) *
            (p1H1ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N * ‖f‖) *
            (√(1 + (β₀ - α₀) ^ 2) * p1MeshSize α₀ β₀ N *
              (p1RegConst α₀ β₀ κ_c c₀ * ‖h1ZeroVal1D α₀ β₀ e‖)) := by
          have h1 : (κ_c + c₀) * ‖e‖ ≤ (κ_c + c₀) *
              (p1H1ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N * ‖f‖) :=
            mul_le_mul_of_nonneg_left h_e_h1 (by linarith)
          exact mul_le_mul h1 h_z_bnd (norm_nonneg _)
            (mul_nonneg (by linarith)
              (mul_nonneg (mul_nonneg hC_h1 hh_nn) (norm_nonneg f)))
      _ = (p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 * ‖f‖) *
            ‖h1ZeroVal1D α₀ β₀ e‖ := by
          unfold p1L2ErrorConst; ring
  by_cases he0 : ‖h1ZeroVal1D α₀ β₀ e‖ = 0
  · rw [he0]
    exact mul_nonneg (mul_nonneg (p1L2ErrorConst_nonneg hκ hc₀) (sq_nonneg _)) (norm_nonneg f)
  · have he_pos : 0 < ‖h1ZeroVal1D α₀ β₀ e‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
    rw [pow_two] at h_sq_le
    exact le_of_mul_le_mul_right h_sq_le he_pos

end P1GalerkinError

end OptimizationDynamics.PDE.Elliptic
