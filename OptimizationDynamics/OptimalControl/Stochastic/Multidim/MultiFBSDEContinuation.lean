/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiFBSDE
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple

/-! # Peng–Wu Method of Continuation for Multidimensional Coupled FBSDEs (`16.16`)

This module completes the proof of the **Peng–Wu (1999) method of continuation** (`[pengwu1999]`,
Theorem 2.6) for fully coupled `d`-dimensional, `m`-Brownian FBSDEs on an **arbitrary finite
horizon `T : ℝ≥0`** and arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` carrying an
orthogonal Brownian system `W` with `HasMultiMRT hW T`.
## Main results
* `multi_fbsde_monotone_uniqueness`: global uniqueness of strong predictable `L²` solutions under
  `IsPengWuMonotone D μ₁ β₁` on any finite horizon `T : ℝ≥0`.
* `existsUnique_multi_coupled_fbsde_monotone`: global existence and uniqueness on **any** finite
  horizon `T : ℝ≥0` via Banach continuation `α = 0 → α = 1` with step `δ ≤ (8 L' √K + 1)⁻¹`.
* `existsUnique_multi_decoupled_fbsde`: decoupled special case (Lipschitz BSDE driven by a given
  predictable `L²` forward process `X`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

namespace OptimizationDynamics.OptimalControl.Stochastic.Multidim

private lemma completeSpace_withLp2_prod {α β : Type*} [NormedAddCommGroup α]
    [NormedAddCommGroup β] [CompleteSpace α] [CompleteSpace β] :
    CompleteSpace (WithLp 2 (α × β)) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have ha_c : CauchySeq (fun n ↦ (u n).ofLp.1) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun k hk l hl ↦ lt_of_le_of_lt (by
        rw [dist_eq_norm, dist_eq_norm]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)) (hN k hk l hl)⟩
    have hb_c : CauchySeq (fun n ↦ (u n).ofLp.2) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun k hk l hl ↦ lt_of_le_of_lt (by
        rw [dist_eq_norm, dist_eq_norm]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)) (hN k hk l hl)⟩
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete ha_c
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hb_c
    refine ⟨WithLp.toLp 2 (a, b), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
    obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb (ε / 2) (half_pos hε)
    refine ⟨max Na Nb, fun n hn ↦ ?_⟩
    have h1 := hNa n ((le_max_left _ _).trans hn); have h2 := hNb n ((le_max_right _ _).trans hn)
    rw [dist_eq_norm] at h1 h2 ⊢; refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [WithLp.prod_norm_sq_eq_of_L2,
      show (u n - WithLp.toLp 2 (a, b)).fst = (u n).ofLp.1 - a from rfl,
      show (u n - WithLp.toLp 2 (a, b)).snd = (u n).ofLp.2 - b from rfl]
    nlinarith [pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num : 2 ≠ 0),
      pow_lt_pow_left₀ h2 (norm_nonneg _) (by norm_num : 2 ≠ 0)]

private lemma completeSpace_withLp2_fin {n : ℕ} {α : Type*} [NormedAddCommGroup α]
    [CompleteSpace α] : CompleteSpace (WithLp 2 (Fin n → α)) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hc : ∀ i : Fin n, CauchySeq (fun k ↦ (u k).ofLp i) := fun i ↦
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        exact ⟨N, fun k hk l hl ↦ lt_of_le_of_lt (by
          rw [dist_eq_norm, dist_eq_norm]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [PiLp.norm_sq_eq_of_L2]; exact Finset.single_le_sum
            (f := fun j ↦ ‖(u k - u l).ofLp j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
          (hN k hk l hl)⟩
    choose lim hlim using fun i ↦ cauchySeq_tendsto_of_complete (hc i)
    refine ⟨WithLp.toLp 2 lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let δ : ℝ := ε / (Real.sqrt (n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    choose Ni hNi using fun i ↦ Metric.tendsto_atTop.mp (hlim i) δ hδ
    refine ⟨Finset.univ.sup Ni, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin n, ‖(u k - WithLp.toLp 2 lim).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hd := hNi i k ((Finset.le_sup (f := Ni) (Finset.mem_univ i)).trans hk)
          rw [dist_eq_norm] at hd; exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ < (Real.sqrt (n : ℝ) + 1) ^ 2 * δ ^ 2 := by
          have hs0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hlt : (n : ℝ) < (Real.sqrt (n : ℝ) + 1) ^ 2 := by
            nlinarith [Real.sq_sqrt hs0, Real.sqrt_nonneg (n : ℝ)]
          exact mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hδ)
      _ = ε ^ 2 := by dsimp only [δ]; field_simp

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Projection helpers for `MultiFBSDEState` keeping expressions concise. -/
private abbrev fbsdeX {T : ℝ≥0} (u : MultiFBSDEState μ ℱ T d m) : Fin d → PredictableL2 μ ℱ T :=
  u.ofLp.1.ofLp
private abbrev fbsdeY {T : ℝ≥0} (u : MultiFBSDEState μ ℱ T d m) : Fin d → PredictableL2 μ ℱ T :=
  u.ofLp.2.ofLp.1.ofLp
private abbrev fbsdeZ {T : ℝ≥0} (u : MultiFBSDEState μ ℱ T d m) :
    Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ (u.ofLp.2.ofLp.2.ofLp.1.ofLp a).ofLp j
private abbrev fbsdeξ {T : ℝ≥0} (u : MultiFBSDEState μ ℱ T d m) : Lp (MultiState d) 2 μ :=
  u.ofLp.2.ofLp.2.ofLp.2

/-- Pack a tuple `(X, Y, Z, ξ)` of `L²` processes/terminal vector into `MultiFBSDEState`. -/
def mkFBSDEState {T : ℝ≥0}
    (X Y : Fin d → PredictableL2 μ ℱ T)
    (Z : Fin d → Fin m → PredictableL2 μ ℱ T)
    (ξ : Lp (MultiState d) 2 μ) : MultiFBSDEState μ ℱ T d m :=
  WithLp.toLp 2 (WithLp.toLp 2 X,
    WithLp.toLp 2 (WithLp.toLp 2 Y,
      WithLp.toLp 2 (WithLp.toLp 2 (fun a ↦ WithLp.toLp 2 (Z a)), ξ)))

omit [IsProbabilityMeasure μ] in
lemma mkFBSDEState_sub_norm_sq {T : ℝ≥0}
    (X₁ X₂ Y₁ Y₂ : Fin d → PredictableL2 μ ℱ T)
    (Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (ξ₁ ξ₂ : Lp (MultiState d) 2 μ) :
    ‖mkFBSDEState X₁ Y₁ Z₁ ξ₁ - mkFBSDEState X₂ Y₂ Z₂ ξ₂‖ ^ 2 =
      (∑ a : Fin d, ‖X₁ a - X₂ a‖ ^ 2) + (∑ a : Fin d, ‖Y₁ a - Y₂ a‖ ^ 2) +
        (∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) + ‖ξ₁ - ξ₂‖ ^ 2 := by
  have hsub : mkFBSDEState X₁ Y₁ Z₁ ξ₁ - mkFBSDEState X₂ Y₂ Z₂ ξ₂ =
      mkFBSDEState (X₁ - X₂) (Y₁ - Y₂) (Z₁ - Z₂) (ξ₁ - ξ₂) := rfl
  rw [hsub, multiFBSDEState_norm_sq]; rfl

omit [IsProbabilityMeasure μ] in
private lemma L2_norm_sq_eq_integral_sq {T : ℝ≥0} (φ : PredictableL2 μ ℱ T) :
    ‖φ‖ ^ 2 = ∫ p, (⇑φ p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [sq])

omit [IsProbabilityMeasure μ] in
private lemma Lp_multiState_norm_sq_eq (ξ : Lp (MultiState d) 2 μ) :
    ‖ξ‖ ^ 2 = ∫ ω, ‖ξ ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq _)

omit [IsProbabilityMeasure μ] in
/-- Carathéodory `L²` composition of a uniformly Lipschitz predictable coefficient
`h : ℝ≥0 × Ω → MultiState d × MultiState d × (Fin d → Fin m → ℝ) → MultiState d`
with predictable `L²` inputs `(X, Y, Z)`. -/
private lemma caratheodory_multi_stronglyMeasurable {T : ℝ≥0}
    {h : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {L : ℝ≥0}
    (hh_sm : ∀ x y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ h p.1 p.2 x y z))
    (hh_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      ‖h t ω x₁ y₁ z₁ - h t ω x₂ y₂ z₂‖ ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
    (X Y : Fin d → PredictableL2 μ ℱ T) (Z : Fin d → Fin m → PredictableL2 μ ℱ T) (a : Fin d) :
    StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      h p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
        (fun c j ↦ ⇑(Z c j) p) a) := by
  let E := MultiState d × MultiState d ×
    WithLp 2 (Fin d → WithLp 2 (Fin m → ℝ))
  let Φ : ℝ≥0 × Ω → E := fun p ↦
    (multiVecOf fun c ↦ ⇑(X c) p,
     multiVecOf fun c ↦ ⇑(Y c) p,
     WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun j ↦ ⇑(Z c j) p)
  have hΦ_m : Measurable[ℱ.predictable] Φ := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hX_m : Measurable[ℱ.predictable] (fun p ↦ multiVecOf fun c ↦ ⇑(X c) p) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun c ↦ (Lp.stronglyMeasurable (X c)).measurable)
    have hY_m : Measurable[ℱ.predictable] (fun p ↦ multiVecOf fun c ↦ ⇑(Y c) p) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun c ↦ (Lp.stronglyMeasurable (Y c)).measurable)
    have hZ_m : Measurable[ℱ.predictable]
        (fun p ↦ WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun j ↦ ⇑(Z c j) p) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ WithLp 2 (Fin m → ℝ))).measurable.comp
        (Measurable.of_eval fun c ↦
          (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.measurable.comp
            (Measurable.of_eval fun j ↦ (Lp.stronglyMeasurable (Z c j)).measurable))
    exact hX_m.prodMk (hY_m.prodMk hZ_m)
  let hE : ℝ≥0 × Ω → E → MultiState d := fun p q ↦
    h p.1 p.2 q.1 q.2.1 (fun c j ↦ q.2.2 c j)
  have hsm_vec : StronglyMeasurable[ℱ.predictable] (fun p ↦ hE p (Φ p)) :=
    caratheodory_lip_stronglyMeasurable (K := 3 * (L : ℝ)) (by positivity)
      (fun q ↦ hh_sm q.1 q.2.1 (fun c j ↦ q.2.2 c j))
      (fun p q₁ q₂ ↦ by
        have h1 : ‖q₁.1 - q₂.1‖ ≤ dist q₁ q₂ :=
          (dist_eq_norm q₁.1 q₂.1).symm.le.trans (le_max_left _ _)
        have h2 : ‖q₁.2.1 - q₂.2.1‖ ≤ dist q₁ q₂ :=
          (dist_eq_norm q₁.2.1 q₂.2.1).symm.le.trans
            ((le_max_left (dist q₁.2.1 q₂.2.1) (dist q₁.2.2 q₂.2.2)).trans
              (le_max_right (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)))
        have h3 : Real.sqrt (frobNormSq fun c j ↦ q₁.2.2 c j - q₂.2.2 c j) ≤ dist q₁ q₂ := by
          have heq : frobNormSq (fun c j ↦ q₁.2.2 c j - q₂.2.2 c j) = ‖q₁.2.2 - q₂.2.2‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; dsimp [frobNormSq]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [PiLp.norm_sq_eq_of_L2]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp [PiLp.sub_apply, Real.norm_eq_abs, sq]
          rw [heq, Real.sqrt_sq (norm_nonneg _)]
          exact (dist_eq_norm q₁.2.2 q₂.2.2).symm.le.trans
            ((le_max_right (dist q₁.2.1 q₂.2.1) (dist q₁.2.2 q₂.2.2)).trans
              (le_max_right (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)))
        calc ‖hE p q₁ - hE p q₂‖
            ≤ (L : ℝ) * (‖q₁.1 - q₂.1‖ + ‖q₁.2.1 - q₂.2.1‖ +
                Real.sqrt (frobNormSq fun c j ↦ q₁.2.2 c j - q₂.2.2 c j)) :=
              hh_lip p.1 p.2 q₁.1 q₂.1 q₁.2.1 q₂.2.1 _ _
          _ ≤ (L : ℝ) * (dist q₁ q₂ + dist q₁ q₂ + dist q₁ q₂) :=
              mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg
          _ = 3 * (L : ℝ) * dist q₁ q₂ := by ring)
      hΦ_m
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable hsm_vec

omit [IsProbabilityMeasure μ] in
private lemma caratheodory_multi_memLp {T : ℝ≥0}
    {h : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {L : ℝ≥0}
    (hh_sm : ∀ x y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ h p.1 p.2 x y z))
    (hh_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      ‖h t ω x₁ y₁ z₁ - h t ω x₂ y₂ z₂‖ ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
    (hh0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ h p.1 p.2 0 0 0 a) 2
      (trimMeasureT (μ := μ) T ℱ))
    (X Y : Fin d → PredictableL2 μ ℱ T) (Z : Fin d → Fin m → PredictableL2 μ ℱ T) (a : Fin d) :
    MemLp (fun p : ℝ≥0 × Ω ↦
      h p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
        (fun c j ↦ ⇑(Z c j) p) a) 2 (trimMeasureT (μ := μ) T ℱ) := by
  have hsm_a := caratheodory_multi_stronglyMeasurable hh_sm hh_lip X Y Z a
  let hE : ℝ≥0 × Ω → (MultiState d × MultiState d × (Fin d → Fin m → ℝ)) → MultiState d :=
    fun p q ↦ h p.1 p.2 q.1 q.2.1 q.2.2
  let Φ : ℝ≥0 × Ω → (MultiState d × MultiState d × (Fin d → Fin m → ℝ)) := fun p ↦
    (multiVecOf fun c ↦ ⇑(X c) p, multiVecOf fun c ↦ ⇑(Y c) p, fun c j ↦ ⇑(Z c j) p)
  let dom : ℝ≥0 × Ω → ℝ := fun p ↦
    |h p.1 p.2 0 0 0 a| + (L : ℝ) * ((∑ c : Fin d, |⇑(X c) p|) +
      (∑ c : Fin d, |⇑(Y c) p|) + ∑ c : Fin d, ∑ j : Fin m, |⇑(Z c j) p|)
  have hdom_mem : MemLp dom 2 (trimMeasureT (μ := μ) T ℱ) :=
    (hh0 a).abs.add ((((memLp_finsetSum Finset.univ fun c _ ↦ (Lp.memLp (X c)).abs).add
      (memLp_finsetSum Finset.univ fun c _ ↦ (Lp.memLp (Y c)).abs)).add
      (memLp_finsetSum Finset.univ fun c _ ↦
        memLp_finsetSum Finset.univ fun j _ ↦ (Lp.memLp (Z c j)).abs)).const_mul (L : ℝ))
  refine hdom_mem.mono' hsm_a.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have hcoord : |hE p (Φ p) a - h p.1 p.2 0 0 0 a| ≤ ‖hE p (Φ p) - h p.1 p.2 0 0 0‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (hE p (Φ p) - h p.1 p.2 0 0 0) a
  have htri : |hE p (Φ p) a| ≤ |h p.1 p.2 0 0 0 a| + |hE p (Φ p) a - h p.1 p.2 0 0 0 a| := by
    have := abs_add_le (h p.1 p.2 0 0 0 a) (hE p (Φ p) a - h p.1 p.2 0 0 0 a)
    simpa only [add_sub_cancel] using this
  have hsum_le : ∀ {n : ℕ} (v : Fin n → ℝ),
      Real.sqrt (∑ i : Fin n, (v i) ^ 2) ≤ ∑ i : Fin n, |v i| := fun v ↦ by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    have h1 : ∑ i : Fin _, (v i) ^ 2 = ∑ i : Fin _, |v i| ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
    rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  have hX_le : ‖multiVecOf fun c ↦ ⇑(X c) p‖ ≤ ∑ c : Fin d, |⇑(X c) p| := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt ?_).trans (hsum_le fun c ↦ ⇑(X c) p)
    exact (Finset.sum_congr rfl fun c _ ↦ by simp [multiVecOf_apply, Real.norm_eq_abs]).le
  have hY_le : ‖multiVecOf fun c ↦ ⇑(Y c) p‖ ≤ ∑ c : Fin d, |⇑(Y c) p| := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt ?_).trans (hsum_le fun c ↦ ⇑(Y c) p)
    exact (Finset.sum_congr rfl fun c _ ↦ by simp [multiVecOf_apply, Real.norm_eq_abs]).le
  have hZ_le : Real.sqrt (frobNormSq fun c j ↦ ⇑(Z c j) p) ≤
      ∑ c : Fin d, ∑ j : Fin m, |⇑(Z c j) p| := by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    rw [frobNormSq_eq_sum_sq]
    calc ∑ c : Fin d, ∑ j : Fin m, (⇑(Z c j) p) ^ 2
        ≤ ∑ c : Fin d, (∑ j : Fin m, |⇑(Z c j) p|) ^ 2 := Finset.sum_le_sum fun c _ ↦ by
          have h1 : ∑ j : Fin m, (⇑(Z c j) p) ^ 2 = ∑ j : Fin m, |⇑(Z c j) p| ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
          rw [h1]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ ≤ (∑ c : Fin d, ∑ j : Fin m, |⇑(Z c j) p|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlip := hh_lip p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) 0 (multiVecOf fun c ↦ ⇑(Y c) p) 0
    (fun c j ↦ ⇑(Z c j) p) 0
  simp only [sub_zero, Pi.zero_apply] at hlip
  rw [Real.norm_eq_abs]
  have hsum_xyz : ‖multiVecOf fun c ↦ ⇑(X c) p‖ + ‖multiVecOf fun c ↦ ⇑(Y c) p‖ +
        Real.sqrt (frobNormSq fun c j ↦ ⇑(Z c j) p) ≤
      (∑ c : Fin d, |⇑(X c) p|) + (∑ c : Fin d, |⇑(Y c) p|) +
        ∑ c : Fin d, ∑ j : Fin m, |⇑(Z c j) p| := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_xyz L.coe_nonneg
  change |h p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
      (fun c j ↦ ⇑(Z c j) p) a| ≤ |h p.1 p.2 0 0 0 a| + (L : ℝ) *
        ((∑ c : Fin d, |⇑(X c) p|) + (∑ c : Fin d, |⇑(Y c) p|) +
          ∑ c : Fin d, ∑ j : Fin m, |⇑(Z c j) p|)
  have hlip' : ‖h p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
        (fun c j ↦ ⇑(Z c j) p) - h p.1 p.2 0 0 0‖ ≤
      (L : ℝ) * (‖multiVecOf fun c ↦ ⇑(X c) p‖ + ‖multiVecOf fun c ↦ ⇑(Y c) p‖ +
        Real.sqrt (frobNormSq fun c j ↦ ⇑(Z c j) p)) := hlip
  have hcoord' : |h p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
        (fun c j ↦ ⇑(Z c j) p) a - h p.1 p.2 0 0 0 a| ≤
      ‖h p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
        (fun c j ↦ ⇑(Z c j) p) - h p.1 p.2 0 0 0‖ := hcoord
  linarith [htri, hcoord', hlip', hmul]

private lemma caratheodory_sigma_sm_lip
    {σ : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → (Fin d → Fin m → ℝ)}
    {L : ℝ≥0}
    (hσ_sm : ∀ x y z a j, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 x y z a j))
    (hσ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      Real.sqrt (frobNormSq fun a j ↦ σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j) ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
    (a : Fin d) (j : Fin m) :
    let h : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d :=
      fun t ω x y z ↦ multiVecOf fun c ↦ if c = a then σ t ω x y z a j else 0
    (∀ x y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ h p.1 p.2 x y z)) ∧
    (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      ‖h t ω x₁ y₁ z₁ - h t ω x₂ y₂ z₂‖ ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun c k ↦ z₁ c k - z₂ c k))) := by
  intro h
  refine ⟨fun x y z ↦ ?_, fun t ω x₁ x₂ y₁ y₂ z₁ z₂ ↦ ?_⟩
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun c ↦ by
        by_cases hc : c = a
        · simp only [hc, ite_true]; exact (hσ_sm x y z a j).measurable
        · simp only [hc, ite_false]; exact measurable_const)).stronglyMeasurable
  · have hn : ‖h t ω x₁ y₁ z₁ - h t ω x₂ y₂ z₂‖ =
        |σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      have hs : ∑ c : Fin d, (h t ω x₁ y₁ z₁ c - h t ω x₂ y₂ z₂ c) ^ 2 =
          (σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j) ^ 2 := by
        rw [Finset.sum_eq_single a]
        · simp [h]
        · intro c _ hc; simp [h, hc]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      change Real.sqrt (∑ c : Fin d, (h t ω x₁ y₁ z₁ c - h t ω x₂ y₂ z₂ c) ^ 2) = _
      rw [hs, Real.sqrt_sq_eq_abs]
    have hle_frob : |σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j| ≤
        Real.sqrt (frobNormSq fun c k ↦ σ t ω x₁ y₁ z₁ c k - σ t ω x₂ y₂ z₂ c k) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [frobNormSq_eq_sum_sq]
      exact (Finset.single_le_sum (f := fun k ↦ (σ t ω x₁ y₁ z₁ a k - σ t ω x₂ y₂ z₂ a k) ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun c ↦ ∑ k : Fin m, (σ t ω x₁ y₁ z₁ c k - σ t ω x₂ y₂ z₂ c k) ^ 2)
          (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
    rw [hn]; exact hle_frob.trans (hσ_lip t ω x₁ x₂ y₁ y₂ z₁ z₂)

omit [IsProbabilityMeasure μ] in
private lemma caratheodory_sigma_stronglyMeasurable {T : ℝ≥0}
    {σ : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → (Fin d → Fin m → ℝ)}
    {L : ℝ≥0}
    (hσ_sm : ∀ x y z a j, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 x y z a j))
    (hσ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      Real.sqrt (frobNormSq fun a j ↦ σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j) ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
    (X Y : Fin d → PredictableL2 μ ℱ T) (Z : Fin d → Fin m → PredictableL2 μ ℱ T)
    (a : Fin d) (j : Fin m) :
    StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      σ p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
        (fun c k ↦ ⇑(Z c k) p) a j) := by
  obtain ⟨hh_sm, hh_lip⟩ := caratheodory_sigma_sm_lip hσ_sm hσ_lip a j
  simpa using caratheodory_multi_stronglyMeasurable hh_sm hh_lip X Y Z a

omit [IsProbabilityMeasure μ] in
/-- Carathéodory `L²` composition for a matrix-valued Lipschitz predictable coefficient `σ`. -/
private lemma caratheodory_sigma_memLp {T : ℝ≥0}
    {σ : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → (Fin d → Fin m → ℝ)}
    {L : ℝ≥0}
    (hσ_sm : ∀ x y z a j, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 x y z a j))
    (hσ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      Real.sqrt (frobNormSq fun a j ↦ σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j) ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
    (hσ0 : ∀ a j, MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 0 0 0 a j) 2
      (trimMeasureT (μ := μ) T ℱ))
    (X Y : Fin d → PredictableL2 μ ℱ T) (Z : Fin d → Fin m → PredictableL2 μ ℱ T)
    (a : Fin d) (j : Fin m) :
    MemLp (fun p : ℝ≥0 × Ω ↦
      σ p.1 p.2 (multiVecOf fun c ↦ ⇑(X c) p) (multiVecOf fun c ↦ ⇑(Y c) p)
        (fun c k ↦ ⇑(Z c k) p) a j) 2 (trimMeasureT (μ := μ) T ℱ) := by
  obtain ⟨hh_sm, hh_lip⟩ := caratheodory_sigma_sm_lip hσ_sm hσ_lip a j
  have hh0 : ∀ c : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦
      (multiVecOf fun e ↦ if e = a then σ p.1 p.2 0 0 0 a j else 0) c) 2
      (trimMeasureT (μ := μ) T ℱ) := fun c ↦ by
    by_cases hc : c = a
    · simp only [multiVecOf_apply, hc, ite_true]; exact hσ0 a j
    · simp only [multiVecOf_apply, hc, ite_false]; exact MemLp.zero
  simpa using caratheodory_multi_memLp hh_sm hh_lip hh0 X Y Z a

omit [IsProbabilityMeasure μ] in
/-- Carathéodory `L²` composition for terminal coupling `g : Ω → MultiState d → MultiState d`. -/
private lemma caratheodory_g_memLp {T : ℝ≥0}
    {g : Ω → MultiState d → MultiState d} {L : ℝ≥0}
    (hg_sm : ∀ x, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_lip : ∀ ω x₁ x₂, ‖g ω x₁ - g ω x₂‖ ≤ (L : ℝ) * ‖x₁ - x₂‖)
    (hg0 : MemLp (fun ω ↦ g ω 0) 2 μ)
    {ξ : Ω → MultiState d} (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_mem : MemLp ξ 2 μ) :
    StronglyMeasurable[ℱ T] (fun ω ↦ g ω (ξ ω)) ∧ MemLp (fun ω ↦ g ω (ξ ω)) 2 μ := by
  have hsm : StronglyMeasurable[ℱ T] (fun ω ↦ g ω (ξ ω)) :=
    caratheodory_lip_stronglyMeasurable L.coe_nonneg hg_sm
      (fun ω x₁ x₂ ↦ by simpa [dist_eq_norm] using hg_lip ω x₁ x₂) hξ_sm.measurable
  refine ⟨hsm, ?_⟩
  refine (hg0.norm.add (hξ_mem.norm.const_mul (L : ℝ))).mono'
    (hsm.mono (ℱ.le T)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  calc ‖g ω (ξ ω)‖ ≤ ‖g ω 0‖ + ‖g ω (ξ ω) - g ω 0‖ := by
        simpa only [add_sub_cancel] using norm_add_le (g ω 0) (g ω (ξ ω) - g ω 0)
    _ ≤ ‖g ω 0‖ + (L : ℝ) * ‖ξ ω‖ := by
        linarith [show ‖g ω (ξ ω) - g ω 0‖ ≤ (L : ℝ) * ‖ξ ω‖ by simpa using hg_lip ω (ξ ω) 0]

end Helpers

/-! ### 1. Global Uniqueness and Peng–Wu Method of Continuation -/

section Continuation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma ae_trim_of_ae_prod {T : ℝ≥0} {u v : ℝ≥0 × Ω → ℝ}
    (hu : StronglyMeasurable[ℱ.predictable] u) (hv : StronglyMeasurable[ℱ.predictable] v)
    (h : u =ᵐ[(timeMeasureT T).prod μ] v) : u =ᵐ[trimMeasureT (μ := μ) T ℱ] v := by
  have hms : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | u p = v p} := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_eq_fun hu.measurable hv.measurable
  change ((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod {p | u p = v p}ᶜ = 0
  rw [trim_measurableSet_eq ℱ.predictable_le_prod hms.compl]; exact h

omit [IsProbabilityMeasure μ] in
private lemma ae_trim_eq_of_ae_prod {T : ℝ≥0} {u v : PredictableL2 μ ℱ T}
    (h : ⇑u =ᵐ[(timeMeasureT T).prod μ] ⇑v) : u = v :=
  Lp.ext (ae_trim_of_ae_prod (Lp.stronglyMeasurable u) (Lp.stronglyMeasurable v) h)

private lemma shiftAt_one_zero_iff {T : ℝ≥0} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (D : MultiFBSDEData ℱ μ T d m)
    {μ₁ β₁ : ℝ} {x₀ : Ω → MultiState d} {X Y : ℝ≥0 → Ω → MultiState d}
    {Z : Fin d → Fin m → PredictableL2 μ ℱ T} {bP fP : Fin d → PredictableL2 μ ℱ T}
    {σP : Fin d → Fin m → PredictableL2 μ ℱ T} {Y₀ : Ω → MultiState d} :
    IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X Y Z bP fP σP Y₀ ↔
      let (b, σ, f, g) := D.shiftAt μ₁ β₁ 1 0 0 0 0
      IsMultiCoupledFBSDESolution hW T b f σ g x₀ X Y Z bP fP σP Y₀ := by
  have h0t : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), (0 : PredictableL2 μ ℱ T) p = 0 :=
    Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := μ) T ℱ)
  have h0p : ∀ᵐ p ∂((timeMeasureT T).prod μ), (0 : PredictableL2 μ ℱ T) p = 0 :=
    ae_prod_of_ae_trim (Lp.stronglyMeasurable (0 : PredictableL2 μ ℱ T))
      stronglyMeasurable_const h0t
  have h0b : ∀ (x : ℝ) (p : ℝ≥0 × Ω), (0 : PredictableL2 μ ℱ T) p = 0 →
      x + (0 : PredictableL2 μ ℱ T) (p.1, p.2) = x := fun x p hz ↦ by rw [Prod.mk.eta, hz, add_zero]
  constructor
  · intro hS; refine ⟨hS.Y₀_sm, hS.Y₀_mem, hS.X_eq, hS.Y_eq,
      hS.Y_term.mono fun ω h ↦ by simpa [MultiFBSDEData.shiftAt] using h,
      fun a ↦ (hS.b_ae_prod a).and h0p |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, PiLp.add_apply, multiVecOf_apply,
          Pi.zero_apply]; rwa [h0b _ _ hz],
      fun a j ↦ (hS.σ_ae_prod a j).and h0p |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_mul, Pi.zero_apply]; rwa [h0b _ _ hz],
      fun a ↦ (hS.f_ae_prod a).and h0p |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, sub_self, zero_mul, zero_smul, add_zero,
          PiLp.add_apply, multiVecOf_apply, Pi.zero_apply]; rwa [h0b _ _ hz],
      fun a ↦ (hS.b_ae_trim a).and h0t |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, PiLp.add_apply, multiVecOf_apply,
          Pi.zero_apply]; rwa [h0b _ _ hz],
      fun a j ↦ (hS.σ_ae_trim a j).and h0t |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_mul, Pi.zero_apply]; rwa [h0b _ _ hz],
      fun a ↦ (hS.f_ae_trim a).and h0t |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, sub_self, zero_mul, zero_smul, add_zero,
          PiLp.add_apply, multiVecOf_apply, Pi.zero_apply]; rwa [h0b _ _ hz]⟩
  · intro hS; refine ⟨hS.Y₀_sm, hS.Y₀_mem, hS.X_eq, hS.Y_eq,
      hS.Y_term.mono fun ω h ↦ by simpa [MultiFBSDEData.shiftAt] using h,
      fun a ↦ (hS.b_ae_prod a).and h0p |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, PiLp.add_apply, multiVecOf_apply,
          Pi.zero_apply] at h; rwa [h0b _ _ hz] at h,
      fun a j ↦ (hS.σ_ae_prod a j).and h0p |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_mul, Pi.zero_apply] at h; rwa [h0b _ _ hz] at h,
      fun a ↦ (hS.f_ae_prod a).and h0p |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, sub_self, zero_mul, zero_smul, add_zero,
          PiLp.add_apply, multiVecOf_apply, Pi.zero_apply] at h; rwa [h0b _ _ hz] at h,
      fun a ↦ (hS.b_ae_trim a).and h0t |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, PiLp.add_apply, multiVecOf_apply,
          Pi.zero_apply] at h; rwa [h0b _ _ hz] at h,
      fun a j ↦ (hS.σ_ae_trim a j).and h0t |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_mul, Pi.zero_apply] at h; rwa [h0b _ _ hz] at h,
      fun a ↦ (hS.f_ae_trim a).and h0t |>.mono fun p ⟨h, hz⟩ ↦ by
        simp only [one_smul, sub_self, zero_mul, zero_smul, add_zero,
          PiLp.add_apply, multiVecOf_apply, Pi.zero_apply] at h; rwa [h0b _ _ hz] at h⟩

/-- Global uniqueness for Peng–Wu monotone multidimensional coupled FBSDEs on any finite
horizon `T : ℝ≥0` (`16.16`, [pengwu1999]). -/
theorem multi_fbsde_monotone_uniqueness
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_mem : MemLp x₀ 2 μ)
    {X₁ Y₁ X₂ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {b₁P f₁P b₂P f₂P : Fin d → PredictableL2 μ ℱ T}
    {σ₁P σ₂P : Fin d → Fin m → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀)
    (hS₂ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀) :
    (∀ a j, Z₁ a j = Z₂ a j) ∧
      (∀ a, b₁P a = b₂P a) ∧ (∀ a, f₁P a = f₂P a) ∧ (∀ a j, σ₁P a j = σ₂P a j) ∧
      (Y₁₀ =ᵐ[μ] Y₂₀) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  have hS1' := (shiftAt_one_zero_iff (μ₁ := μ₁) (β₁ := β₁) hW D).mp hS₁
  have hS2' := (shiftAt_one_zero_iff (μ₁ := μ₁) (β₁ := β₁) hW D).mp hS₂
  have hap := multi_fbsde_monotone_apriori_le hW D hM zero_le_one le_rfl hx₀_sm hx₀_mem
    MemLp.zero MemLp.zero hS1' hS2'
  simp only [Pi.zero_apply, sub_self, fbsdeShiftNormSq, norm_zero, zero_pow two_ne_zero,
    Finset.sum_const_zero, add_zero, integral_zero, mul_zero] at hap
  have hZ_nn : 0 ≤ ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hX_nn : 0 ≤ ∑ a : Fin d,
      ‖(multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₁P σ₁P a).toLp _ -
      (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₂P σ₂P a).toLp _‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY_nn : 0 ≤ ∑ a : Fin d,
      ‖(multiItoProcess_toPredictableL2 hW T hS₁.Y₀_sm hS₁.Y₀_mem (fun c ↦ -f₁P c) Z₁ a).toLp _ -
       (multiItoProcess_toPredictableL2 hW T hS₂.Y₀_sm hS₂.Y₀_mem
          (fun c ↦ -f₂P c) Z₂ a).toLp _‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hXT_nn : 0 ≤ ∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_zero : ∀ {n : ℕ} {v : Fin n → ℝ}, (∑ i, v i) = 0 → (∀ i, 0 ≤ v i) → ∀ i, v i = 0 :=
    fun h0 hv i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv j).mp h0 i (Finset.mem_univ i)
  have hZ_eq : ∀ a j, Z₁ a j = Z₂ a j := fun a j ↦ by
    have h0 : ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum_zero
      (hsum_zero h0 (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) a) (fun _ ↦ sq_nonneg _) j)))
  have hXP_eq : ∀ a,
      (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₁P σ₁P a).toLp _ =
      (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₂P σ₂P a).toLp _ := fun a ↦ by
    have h0 : ∑ c : Fin d, ‖(multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₁P σ₁P c).toLp _ -
        (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₂P σ₂P c).toLp _‖ ^ 2 = 0 := by
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (hsum_zero h0 (fun _ ↦ sq_nonneg _) a)))
  have hYP_eq : ∀ a,
      (multiItoProcess_toPredictableL2 hW T hS₁.Y₀_sm hS₁.Y₀_mem (fun c ↦ -f₁P c) Z₁ a).toLp _ =
      (multiItoProcess_toPredictableL2 hW T hS₂.Y₀_sm hS₂.Y₀_mem (fun c ↦ -f₂P c) Z₂ a).toLp _ :=
    fun a ↦ by
      have h0 : ∑ c : Fin d,
         ‖(multiItoProcess_toPredictableL2 hW T hS₁.Y₀_sm hS₁.Y₀_mem (fun e ↦ -f₁P e) Z₁ c).toLp _ -
           (multiItoProcess_toPredictableL2 hW T hS₂.Y₀_sm hS₂.Y₀_mem
              (fun e ↦ -f₂P e) Z₂ c).toLp _‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (hsum_zero h0 (fun _ ↦ sq_nonneg _) a)))
  have hX_ae_prod : ∀ a,
      (fun p : ℝ≥0 × Ω ↦ X₁ p.1 p.2 a) =ᵐ[(timeMeasureT T).prod μ]
      fun p : ℝ≥0 × Ω ↦ X₂ p.1 p.2 a := fun a ↦ by
    have h1 := ae_prod_of_ae_trim (Lp.stronglyMeasurable _)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
        (multiItoProcess_isStronglyPredictable hW T hx₀_sm b₁P σ₁P))
      (MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₁P σ₁P a))
    have h2 := ae_prod_of_ae_trim (Lp.stronglyMeasurable _)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
        (multiItoProcess_isStronglyPredictable hW T hx₀_sm b₂P σ₂P))
      (MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₂P σ₂P a))
    rw [hXP_eq a] at h1
    filter_upwards [h1, h2, Measure.quasiMeasurePreserving_snd.ae hS₁.X_eq,
      Measure.quasiMeasurePreserving_snd.ae hS₂.X_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp1 hp2 hx1 hx2 ht
    rw [hx1 p.1 ht.2, hx2 p.1 ht.2]; exact hp1.symm.trans hp2
  have hY_ae_prod : ∀ a,
      (fun p : ℝ≥0 × Ω ↦ Y₁ p.1 p.2 a) =ᵐ[(timeMeasureT T).prod μ]
      fun p : ℝ≥0 × Ω ↦ Y₂ p.1 p.2 a := fun a ↦ by
    have h1 := ae_prod_of_ae_trim (Lp.stronglyMeasurable _)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
        (multiItoProcess_isStronglyPredictable hW T hS₁.Y₀_sm (fun c ↦ -f₁P c) Z₁))
      (MemLp.coeFn_toLp
        (multiItoProcess_toPredictableL2 hW T hS₁.Y₀_sm hS₁.Y₀_mem (fun c ↦ -f₁P c) Z₁ a))
    have h2 := ae_prod_of_ae_trim (Lp.stronglyMeasurable _)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
        (multiItoProcess_isStronglyPredictable hW T hS₂.Y₀_sm (fun c ↦ -f₂P c) Z₂))
      (MemLp.coeFn_toLp
        (multiItoProcess_toPredictableL2 hW T hS₂.Y₀_sm hS₂.Y₀_mem (fun c ↦ -f₂P c) Z₂ a))
    rw [hYP_eq a] at h1
    filter_upwards [h1, h2, Measure.quasiMeasurePreserving_snd.ae hS₁.Y_eq,
      Measure.quasiMeasurePreserving_snd.ae hS₂.Y_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp1 hp2 hy1 hy2 ht
    rw [hy1 p.1 ht.2, hy2 p.1 ht.2]; exact hp1.symm.trans hp2
  have hxyz_eq : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      X₁ p.1 p.2 = X₂ p.1 p.2 ∧ Y₁ p.1 p.2 = Y₂ p.1 p.2 := by
    filter_upwards [ae_all_iff.mpr hX_ae_prod, ae_all_iff.mpr hY_ae_prod] with p hX hY
    exact ⟨by ext c; exact hX c, by ext c; exact hY c⟩
  have hZ_fun : Z₁ = Z₂ := funext fun c ↦ funext fun j ↦ hZ_eq c j
  have hb_eq : ∀ a, b₁P a = b₂P a := fun a ↦ ae_trim_eq_of_ae_prod <| by
    filter_upwards [hS₁.b_ae_prod a, hS₂.b_ae_prod a, hxyz_eq] with p h1 h2 ⟨hX, hY⟩
    rw [h1, h2, hX, hY, hZ_fun]
  have hf_eq : ∀ a, f₁P a = f₂P a := fun a ↦ ae_trim_eq_of_ae_prod <| by
    filter_upwards [hS₁.f_ae_prod a, hS₂.f_ae_prod a, hxyz_eq] with p h1 h2 ⟨hX, hY⟩
    rw [h1, h2, hX, hY, hZ_fun]
  have hσ_eq : ∀ a j, σ₁P a j = σ₂P a j := fun a j ↦ ae_trim_eq_of_ae_prod <| by
    filter_upwards [hS₁.σ_ae_prod a j, hS₂.σ_ae_prod a j, hxyz_eq] with p h1 h2 ⟨hX, hY⟩
    rw [h1, h2, hX, hY, hZ_fun]
  have hX_all : ∀ᵐ ω ∂μ, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
    filter_upwards [hS₁.X_eq, hS₂.X_eq] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht, show b₁P = b₂P from funext hb_eq,
      show σ₁P = σ₂P from funext fun a ↦ funext (hσ_eq a)]
  have hY_term : Y₁ T =ᵐ[μ] Y₂ T := by
    filter_upwards [hS₁.Y_term, hS₂.Y_term, hX_all] with ω h1 h2 hX
    rw [h1, h2, hX T le_rfl]
  have hY₀_eq : Y₁₀ =ᵐ[μ] Y₂₀ := by
    filter_upwards [hS₁.Y_eq, hS₂.Y_eq, hY_term] with ω h1 h2 ht
    have hdiff : Y₁ T ω - Y₂ T ω = Y₁₀ ω - Y₂₀ ω := by
      ext a
      simp only [PiLp.sub_apply, h1 T le_rfl, h2 T le_rfl, multiItoProcess, multiDriftProcess,
        multiItoIntegralAt, PiLp.add_apply, show f₁P = f₂P from funext hf_eq, hZ_fun]; ring
    rw [ht, sub_self] at hdiff; exact sub_eq_zero.mp hdiff.symm
  have hY_all : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω := by
    filter_upwards [hS₁.Y_eq, hS₂.Y_eq, hY₀_eq] with ω h1 h2 h0 t ht
    rw [h1 t ht, h2 t ht]
    simp only [multiItoProcess, multiDriftProcess, multiItoIntegralAt, h0, hZ_fun, hf_eq]
  exact ⟨hZ_eq, hb_eq, hf_eq, hσ_eq, hY₀_eq, hX_all, hY_all⟩

/-- Solvability predicate at continuation parameter `α ∈ [0, 1]` for ALL inhomogeneous
`L²` shifts `(b₀, f₀, σ₀, g₀)`. -/
private def SolvableAt (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m) (μ₁ β₁ : ℝ) (x₀ : Ω → MultiState d) (α : ℝ) : Prop :=
  ∀ (b₀ f₀ : Fin d → PredictableL2 μ ℱ T) (σ₀ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (g₀ : Ω → MultiState d),
    StronglyMeasurable[ℱ T] g₀ → MemLp g₀ 2 μ →
    ∃ X Y Z bP fP σP Y₀,
      let (b, σ, f, g) := D.shiftAt μ₁ β₁ α b₀ f₀ σ₀ g₀
      IsMultiCoupledFBSDESolution hW T b f σ g x₀ X Y Z bP fP σP Y₀

/-- Base case `α = 0` of Peng–Wu continuation: decoupled forward Itô process + backward BSDE. -/
private lemma solvableAt_zero (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (hmrt : HasMultiMRT (d := d) hW T)
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ}
    {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_mem : MemLp x₀ 2 μ) :
    SolvableAt hW D μ₁ β₁ x₀ 0 := by
  intro b₀ f₀ σ₀ g₀ hg₀_sm hg₀_mem
  let X : ℝ≥0 → Ω → MultiState d := multiItoProcess hW T x₀ b₀ σ₀
  have hX_mem : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 a) 2
      (trimMeasureT (μ := μ) T ℱ) :=
    fun a ↦ multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₀ σ₀ a
  let fDec : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d :=
    fun t ω _ _ ↦ β₁ • X t ω + multiVecOf fun a ↦ ⇑(f₀ a) (t, ω)
  let ξ : Ω → MultiState d := fun ω ↦ μ₁ • X T ω + g₀ ω
  have hX_sp : IsStronglyPredictable ℱ X := multiItoProcess_isStronglyPredictable hW T hx₀_sm b₀ σ₀
  have hfDec_sm : ∀ y z, StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ fDec p.1 p.2 y z) := fun _ _ ↦ by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.add (hX_sp.const_smul β₁)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun a ↦ (Lp.stronglyMeasurable (f₀ a)).measurable)).stronglyMeasurable
  have hfDec_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖fDec s ω y₁ z₁ - fDec s ω y₂ z₂‖ ≤
        ((0 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ +
          ((0 : ℝ≥0) : ℝ) * Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j) := by
    intro s ω _ _ _ _; simp [fDec]
  have hfDec0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ fDec p.1 p.2 0 0 a) 2
      (trimMeasureT (μ := μ) T ℱ) := fun a ↦
    ((hX_mem a).const_mul β₁).add (Lp.memLp (f₀ a))
  have hξ_sm : StronglyMeasurable[ℱ T] ξ :=
    ((multiItoProcess_stronglyAdapted hW T hx₀_sm b₀ σ₀ T).const_smul μ₁).add hg₀_sm
  have hξ_mem : MemLp ξ 2 μ :=
    ((multiItoProcess_memLp hW T hx₀_mem b₀ σ₀ le_rfl).const_smul μ₁).add hg₀_mem
  obtain ⟨⟨Y, Z, fP, Y₀, hB, _⟩, _⟩ :=
    existsUnique_multi_bsde_pardoux_peng hW hmrt hfDec_sm hfDec_lip hfDec0 hξ_sm hξ_mem
  refine ⟨X, Y, Z, b₀, fP, σ₀, Y₀, ?_⟩
  refine {
    Y₀_sm := hB.Y₀_sm
    Y₀_mem := hB.Y₀_mem
    X_eq := ae_of_all _ fun _ _ _ ↦ rfl
    Y_eq := hB.eq_process
    Y_term := hB.terminal.mono fun ω hω ↦ by simpa [MultiFBSDEData.shiftAt, ξ] using hω
    b_ae_prod := fun a ↦ ae_of_all _ fun p ↦ by simp
    σ_ae_prod := fun a j ↦ ae_of_all _ fun p ↦ by simp
    f_ae_prod := fun a ↦ (hB.driver_ae_prod a).mono fun p hp ↦ by
      simpa [MultiFBSDEData.shiftAt, fDec] using hp
    b_ae_trim := fun a ↦ ae_of_all _ fun p ↦ by simp
    σ_ae_trim := fun a j ↦ ae_of_all _ fun p ↦ by simp
    f_ae_trim := fun a ↦ (hB.driver_ae a).mono fun p hp ↦ by
      simpa [MultiFBSDEData.shiftAt, fDec] using hp
  }

omit [IsProbabilityMeasure μ] in
private lemma integral_norm_sq_eq_eLpNorm_sq {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    ∫ ω, ‖f ω‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hf.norm.pow 2)]
  congr 1; congr 1; ext ω
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [IsProbabilityMeasure μ] in
private lemma predictable_xyz_sq_integrable {T : ℝ≥0}
    (X₁ X₂ Y₁ Y₂ : Fin d → PredictableL2 μ ℱ T)
    (Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let μt := trimMeasureT (μ := μ) T ℱ
    let fX p := ‖multiVecOf (fun a ↦ ⇑(X₁ a) p) - multiVecOf (fun a ↦ ⇑(X₂ a) p)‖ ^ 2
    let fY p := ‖multiVecOf (fun a ↦ ⇑(Y₁ a) p) - multiVecOf (fun a ↦ ⇑(Y₂ a) p)‖ ^ 2
    let fZ p := frobNormSq (fun a j ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p)
    Integrable fX μt ∧ Integrable fY μt ∧ Integrable fZ μt ∧
      (∑ a : Fin d, ‖X₁ a - X₂ a‖ ^ 2) + (∑ a : Fin d, ‖Y₁ a - Y₂ a‖ ^ 2) +
        (∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) =
        ∫ p, (fX p + fY p + fZ p) ∂μt := by
  intro μt fX fY fZ
  have hi_pt : ∀ (f₁ f₂ : Fin d → PredictableL2 μ ℱ T) a,
      Integrable (fun p ↦ (⇑(f₁ a) p - ⇑(f₂ a) p) ^ 2) μt :=
    fun f₁ f₂ a ↦ ((Lp.memLp (f₁ a)).sub (Lp.memLp (f₂ a))).integrable_sq
  have hvec_sq : ∀ (f₁ f₂ : Fin d → PredictableL2 μ ℱ T),
      ∑ a : Fin d, ‖f₁ a - f₂ a‖ ^ 2 =
        ∫ p, ‖multiVecOf (fun a ↦ ⇑(f₁ a) p) - multiVecOf (fun a ↦ ⇑(f₂ a) p)‖ ^ 2 ∂μt :=
    fun f₁ f₂ ↦ by
      have hpt : ∀ a, ‖f₁ a - f₂ a‖ ^ 2 = ∫ p, (⇑(f₁ a) p - ⇑(f₂ a) p) ^ 2 ∂μt := fun a ↦ by
        rw [L2_norm_sq_eq_integral_sq]
        exact integral_congr_ae ((Lp.coeFn_sub (f₁ a) (f₂ a)).mono fun _ hp ↦ congrArg (· ^ 2) hp)
      simp_rw [hpt]; rw [← int_finset_sum Finset.univ fun a _ ↦ hi_pt f₁ f₂ a]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only; rw [EuclideanSpace.real_norm_sq_eq]; rfl)
  have hiZ_pt : ∀ a j, Integrable (fun p ↦ (⇑(Z₁ a j) p - ⇑(Z₂ a j) p) ^ 2) μt :=
    fun a j ↦ ((Lp.memLp (Z₁ a j)).sub (Lp.memLp (Z₂ a j))).integrable_sq
  have hiX : Integrable fX μt := (integrable_finsetSum Finset.univ fun a _ ↦ hi_pt X₁ X₂ a).congr
    (ae_of_all _ fun p ↦ by dsimp only [fX]; rw [EuclideanSpace.real_norm_sq_eq]; rfl)
  have hiY : Integrable fY μt := (integrable_finsetSum Finset.univ fun a _ ↦ hi_pt Y₁ Y₂ a).congr
    (ae_of_all _ fun p ↦ by dsimp only [fY]; rw [EuclideanSpace.real_norm_sq_eq]; rfl)
  have hiZ : Integrable fZ μt := by
    simp_rw [fZ, frobNormSq_eq_sum_sq]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hiZ_pt a j
  have hZ : ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2 = ∫ p, fZ p ∂μt := by
    have hpt : ∀ a j, ‖Z₁ a j - Z₂ a j‖ ^ 2 = ∫ p, (⇑(Z₁ a j) p - ⇑(Z₂ a j) p) ^ 2 ∂μt :=
      fun a j ↦ by
        rw [L2_norm_sq_eq_integral_sq]
        exact integral_congr_ae
          ((Lp.coeFn_sub (Z₁ a j) (Z₂ a j)).mono fun _ hp ↦ congrArg (· ^ 2) hp)
    simp_rw [hpt, show ∀ a, ∑ j : Fin m, ∫ p, (⇑(Z₁ a j) p - ⇑(Z₂ a j) p) ^ 2 ∂μt =
        ∫ p, ∑ j : Fin m, (⇑(Z₁ a j) p - ⇑(Z₂ a j) p) ^ 2 ∂μt from
      fun a ↦ (int_finset_sum Finset.univ fun j _ ↦ hiZ_pt a j).symm, fZ, frobNormSq_eq_sum_sq]
    exact (int_finset_sum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hiZ_pt a j).symm
  refine ⟨hiX, hiY, hiZ, ?_⟩
  rw [hvec_sq X₁ X₂, hvec_sq Y₁ Y₂, hZ, ← integral_add hiX hiY]
  exact (integral_add (hiX.add hiY) hiZ).symm

omit [IsProbabilityMeasure μ] in
private lemma caratheodory_multi_L2_diff_le {T : ℝ≥0}
    {h : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {L : ℝ≥0} {L' : ℝ} (hLL' : (L : ℝ) ≤ L')
    (hh_sm : ∀ x y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ h p.1 p.2 x y z))
    (hh_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      ‖h t ω x₁ y₁ z₁ - h t ω x₂ y₂ z₂‖ ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
    (hh0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ h p.1 p.2 0 0 0 a) 2
      (trimMeasureT (μ := μ) T ℱ))
    (X₁ X₂ Y₁ Y₂ : Fin d → PredictableL2 μ ℱ T)
    (Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    ∑ a : Fin d,
      ‖(caratheodory_multi_memLp hh_sm hh_lip hh0 X₁ Y₁ Z₁ a).toLp _ -
       (caratheodory_multi_memLp hh_sm hh_lip hh0 X₂ Y₂ Z₂ a).toLp _‖ ^ 2 ≤
      3 * L' ^ 2 * ((∑ a : Fin d, ‖X₁ a - X₂ a‖ ^ 2) +
        (∑ a : Fin d, ‖Y₁ a - Y₂ a‖ ^ 2) +
        ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) := by
  obtain ⟨hiX, hiY, hiZ, hR⟩ := predictable_xyz_sq_integrable X₁ X₂ Y₁ Y₂ Z₁ Z₂
  let h₁ a := (caratheodory_multi_memLp hh_sm hh_lip hh0 X₁ Y₁ Z₁ a).toLp _
  let h₂ a := (caratheodory_multi_memLp hh_sm hh_lip hh0 X₂ Y₂ Z₂ a).toLp _
  have hL : ∑ a : Fin d, ‖h₁ a - h₂ a‖ ^ 2 =
      ∫ p, ∑ a : Fin d, (⇑(h₁ a - h₂ a) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
    simp_rw [L2_norm_sq_eq_integral_sq]
    exact (int_finset_sum Finset.univ fun a _ ↦ (Lp.memLp (h₁ a - h₂ a)).integrable_sq).symm
  rw [hL, hR, ← integral_const_mul]
  refine integral_mono_ae
    (integrable_finsetSum Finset.univ fun a _ ↦ (Lp.memLp (h₁ a - h₂ a)).integrable_sq)
    (((hiX.add hiY).add hiZ).const_mul _) ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ Lp.coeFn_sub (h₁ a) (h₂ a),
    ae_all_iff.mpr fun a ↦ MemLp.coeFn_toLp (caratheodory_multi_memLp hh_sm hh_lip hh0 X₁ Y₁ Z₁ a),
    ae_all_iff.mpr fun a ↦ MemLp.coeFn_toLp (caratheodory_multi_memLp hh_sm hh_lip hh0 X₂ Y₂ Z₂ a)]
    with p hs hc1 hc2
  let x₁ : MultiState d := multiVecOf fun c ↦ ⇑(X₁ c) p
  let x₂ : MultiState d := multiVecOf fun c ↦ ⇑(X₂ c) p
  let y₁ : MultiState d := multiVecOf fun c ↦ ⇑(Y₁ c) p
  let y₂ : MultiState d := multiVecOf fun c ↦ ⇑(Y₂ c) p
  let z₁ : Fin d → Fin m → ℝ := fun c j ↦ ⇑(Z₁ c j) p
  let z₂ : Fin d → Fin m → ℝ := fun c j ↦ ⇑(Z₂ c j) p
  have hsum_eq : ∑ a : Fin d, (⇑(h₁ a - h₂ a) p) ^ 2 =
      ‖h p.1 p.2 x₁ y₁ z₁ - h p.1 p.2 x₂ y₂ z₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hs a, Pi.sub_apply, hc1 a, hc2 a]; rfl
  rw [hsum_eq]
  have hlip := (hh_lip p.1 p.2 x₁ x₂ y₁ y₂ z₁ z₂).trans
    (mul_le_mul_of_nonneg_right hLL' (by positivity))
  have hsq : ∀ r s t : ℝ, (L' * (r + s + t)) ^ 2 ≤ 3 * L' ^ 2 * (r ^ 2 + s ^ 2 + t ^ 2) :=
    fun r s t ↦ by nlinarith [sq_nonneg (r - s), sq_nonneg (s - t), sq_nonneg (t - r), sq_nonneg L']
  have hbd := (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans
    (hsq ‖x₁ - x₂‖ ‖y₁ - y₂‖ (Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
  have hfnn : 0 ≤ frobNormSq fun a j ↦ z₁ a j - z₂ a j := by
    rw [frobNormSq_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hfnn] at hbd; exact hbd

omit [IsProbabilityMeasure μ] in
private lemma caratheodory_sigma_L2_diff_le {T : ℝ≥0}
    {σ : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → (Fin d → Fin m → ℝ)}
    {L : ℝ≥0} {L' : ℝ} (hLL' : (L : ℝ) ≤ L')
    (hσ_sm : ∀ x y z a j, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 x y z a j))
    (hσ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      Real.sqrt (frobNormSq fun a j ↦ σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j) ≤
        (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
    (hσ0 : ∀ a j, MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 0 0 0 a j) 2
      (trimMeasureT (μ := μ) T ℱ))
    (X₁ X₂ Y₁ Y₂ : Fin d → PredictableL2 μ ℱ T)
    (Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    ∑ a : Fin d, ∑ j : Fin m,
      ‖(caratheodory_sigma_memLp hσ_sm hσ_lip hσ0 X₁ Y₁ Z₁ a j).toLp _ -
       (caratheodory_sigma_memLp hσ_sm hσ_lip hσ0 X₂ Y₂ Z₂ a j).toLp _‖ ^ 2 ≤
      3 * L' ^ 2 * ((∑ a : Fin d, ‖X₁ a - X₂ a‖ ^ 2) +
        (∑ a : Fin d, ‖Y₁ a - Y₂ a‖ ^ 2) +
        ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) := by
  obtain ⟨hiX, hiY, hiZ, hR⟩ := predictable_xyz_sq_integrable X₁ X₂ Y₁ Y₂ Z₁ Z₂
  let s₁ a j := (caratheodory_sigma_memLp hσ_sm hσ_lip hσ0 X₁ Y₁ Z₁ a j).toLp _
  let s₂ a j := (caratheodory_sigma_memLp hσ_sm hσ_lip hσ0 X₂ Y₂ Z₂ a j).toLp _
  have hL : ∑ a : Fin d, ∑ j : Fin m, ‖s₁ a j - s₂ a j‖ ^ 2 =
      ∫ p, ∑ a : Fin d, ∑ j : Fin m, (⇑(s₁ a j - s₂ a j) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
    simp_rw [L2_norm_sq_eq_integral_sq, show ∀ a, ∑ j : Fin m,
        ∫ p, (⇑(s₁ a j - s₂ a j) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ p, ∑ j : Fin m, (⇑(s₁ a j - s₂ a j) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) from
      fun a ↦ (int_finset_sum Finset.univ
        fun j _ ↦ (Lp.memLp (s₁ a j - s₂ a j)).integrable_sq).symm]
    exact (int_finset_sum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memLp (s₁ a j - s₂ a j)).integrable_sq).symm
  rw [hL, hR, ← integral_const_mul]
  refine integral_mono_ae
    (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memLp (s₁ a j - s₂ a j)).integrable_sq)
    (((hiX.add hiY).add hiZ).const_mul _) ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (s₁ a j) (s₂ a j),
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
      MemLp.coeFn_toLp (caratheodory_sigma_memLp hσ_sm hσ_lip hσ0 X₁ Y₁ Z₁ a j),
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
      MemLp.coeFn_toLp (caratheodory_sigma_memLp hσ_sm hσ_lip hσ0 X₂ Y₂ Z₂ a j)]
    with p hs hc1 hc2
  let x₁ : MultiState d := multiVecOf fun c ↦ ⇑(X₁ c) p
  let x₂ : MultiState d := multiVecOf fun c ↦ ⇑(X₂ c) p
  let y₁ : MultiState d := multiVecOf fun c ↦ ⇑(Y₁ c) p
  let y₂ : MultiState d := multiVecOf fun c ↦ ⇑(Y₂ c) p
  let z₁ : Fin d → Fin m → ℝ := fun c k ↦ ⇑(Z₁ c k) p
  let z₂ : Fin d → Fin m → ℝ := fun c k ↦ ⇑(Z₂ c k) p
  have hsum_eq : ∑ a : Fin d, ∑ j : Fin m, (⇑(s₁ a j - s₂ a j) p) ^ 2 =
      frobNormSq fun a j ↦ σ p.1 p.2 x₁ y₁ z₁ a j - σ p.1 p.2 x₂ y₂ z₂ a j := by
    rw [frobNormSq_eq_sum_sq]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hs a j, Pi.sub_apply, hc1 a j, hc2 a j]
  rw [hsum_eq]
  have hlip := (hσ_lip p.1 p.2 x₁ x₂ y₁ y₂ z₁ z₂).trans
    (mul_le_mul_of_nonneg_right hLL' (by positivity))
  have hsq : ∀ r s t : ℝ, (L' * (r + s + t)) ^ 2 ≤ 3 * L' ^ 2 * (r ^ 2 + s ^ 2 + t ^ 2) :=
    fun r s t ↦ by nlinarith [sq_nonneg (r - s), sq_nonneg (s - t), sq_nonneg (t - r), sq_nonneg L']
  have hbd := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlip 2).trans
    (hsq ‖x₁ - x₂‖ ‖y₁ - y₂‖ (Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)))
  have hnn : ∀ M : Fin d → Fin m → ℝ, 0 ≤ frobNormSq M := fun M ↦ by
    rw [frobNormSq_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _)] at hbd
  exact hbd

private lemma condExp_multiState_L2_sq_le {T : ℝ≥0}
    (ξ₁ ξ₂ : Lp (MultiState d) 2 μ) :
    ∫ ω, ‖(μ[fun ω ↦ ξ₁ ω | ℱ T]) ω - (μ[fun ω ↦ ξ₂ ω | ℱ T]) ω‖ ^ 2 ∂μ ≤ ‖ξ₁ - ξ₂‖ ^ 2 := by
  have hsub_ce : (μ[fun ω ↦ ξ₁ ω | ℱ T]) =ᵐ[μ]
      (μ[fun ω ↦ ξ₂ ω | ℱ T]) + μ[fun ω ↦ ξ₁ ω - ξ₂ ω | ℱ T] := by
    filter_upwards [condExp_sub ((Lp.memLp ξ₁).integrable one_le_two)
      ((Lp.memLp ξ₂).integrable one_le_two) (ℱ T)] with ω hω
    dsimp only [Pi.add_apply]
    have hω' : (μ[fun ω ↦ ξ₁ ω - ξ₂ ω | ℱ T]) ω =
        (μ[fun ω ↦ ξ₁ ω | ℱ T]) ω - (μ[fun ω ↦ ξ₂ ω | ℱ T]) ω := hω
    rw [hω']; abel
  have heq : ∫ ω, ‖(μ[fun ω ↦ ξ₁ ω | ℱ T]) ω - (μ[fun ω ↦ ξ₂ ω | ℱ T]) ω‖ ^ 2 ∂μ =
      ∫ ω, ‖(μ[fun ω ↦ ξ₁ ω - ξ₂ ω | ℱ T]) ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hsub_ce.mono fun ω hω ↦ by
      dsimp only; rw [hω]; dsimp only [Pi.add_apply]; rw [add_sub_cancel_left])
  have hmem_d : MemLp (fun ω ↦ ξ₁ ω - ξ₂ ω) 2 μ := (Lp.memLp ξ₁).sub (Lp.memLp ξ₂)
  rw [heq, integral_norm_sq_eq_eLpNorm_sq
      (stronglyMeasurable_condExp.mono (ℱ.le T)).aestronglyMeasurable,
    Lp_multiState_norm_sq_eq,
    show ∫ ω, ‖(ξ₁ - ξ₂) ω‖ ^ 2 ∂μ = ∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂μ from
      integral_congr_ae ((Lp.coeFn_sub ξ₁ ξ₂).mono fun _ hω ↦ by dsimp only; rw [hω, Pi.sub_apply]),
    integral_norm_sq_eq_eLpNorm_sq hmem_d.aestronglyMeasurable]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hmem_d.eLpNorm_lt_top.ne
    (eLpNorm_condExp_le_eLpNorm (by norm_num) (f := fun ω ↦ ξ₁ ω - ξ₂ ω))) 2

/-- Drift shift `b_in + δ • b(X, Y, Z)` induced by a state `u` in a continuation step. -/
private def stepShiftB {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m) (δ : ℝ)
    (b_in : Fin d → PredictableL2 μ ℱ T) (u : MultiFBSDEState μ ℱ T d m) :
    Fin d → PredictableL2 μ ℱ T := fun a ↦
  b_in a + δ • (caratheodory_multi_memLp D.b_sm D.b_lip D.b0_mem (fbsdeX u) (fbsdeY u)
    (fun c j ↦ fbsdeZ u c j) a).toLp _

/-- Diffusion shift `σ_in + δ • σ(X, Y, Z)` induced by a state `u`. -/
private def stepShiftS {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m) (δ : ℝ)
    (σ_in : Fin d → Fin m → PredictableL2 μ ℱ T) (u : MultiFBSDEState μ ℱ T d m) :
    Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦
  σ_in a j + δ • (caratheodory_sigma_memLp D.σ_sm D.σ_lip D.σ0_mem (fbsdeX u) (fbsdeY u)
    (fun c k ↦ fbsdeZ u c k) a j).toLp _

/-- Generator shift `f_in + δ • (f(X, Y, Z) - β₁ X)` induced by a state `u`. -/
private def stepShiftF {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m) (β₁ δ : ℝ)
    (f_in : Fin d → PredictableL2 μ ℱ T) (u : MultiFBSDEState μ ℱ T d m) :
    Fin d → PredictableL2 μ ℱ T := fun a ↦
  f_in a + δ • ((caratheodory_multi_memLp D.f_sm D.f_lip D.f0_mem (fbsdeX u) (fbsdeY u)
    (fun c j ↦ fbsdeZ u c j) a).toLp _ - β₁ • fbsdeX u a)

/-- The `ℱ T`-measurable version `μ[ξ | ℱ T]` of the terminal component of a state `u`. -/
private def stepXiT {T : ℝ≥0} (u : MultiFBSDEState μ ℱ T d m) : Ω → MultiState d :=
  μ[fun ω ↦ (fbsdeξ u) ω | ℱ T]

/-- Terminal shift `g_in + δ • (g(ξ_T) - μ₁ ξ_T)` induced by a state `u`. -/
private def stepShiftG {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m) (μ₁ δ : ℝ)
    (g_in : Ω → MultiState d) (u : MultiFBSDEState μ ℱ T d m) : Ω → MultiState d := fun ω ↦
  g_in ω + δ • (D.g ω (stepXiT u ω) - μ₁ • stepXiT u ω)

/-- Lipschitz bound `16 L'² δ² ‖u₁ - u₂‖²` on the continuation-step shift perturbation. -/
private lemma stepShift_normSq_le {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ δ L' : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hβ₁ : 0 ≤ β₁) (hδ0 : 0 ≤ δ) (hL_le : (D.L : ℝ) ≤ L') (hμ_le : μ₁ ≤ L')
    (hβ_le : β₁ ≤ L') (b_in f_in : Fin d → PredictableL2 μ ℱ T)
    (σ_in : Fin d → Fin m → PredictableL2 μ ℱ T) {g_in : Ω → MultiState d}
    (hg_in_mem : MemLp g_in 2 μ) (u₁ u₂ : MultiFBSDEState μ ℱ T d m) :
    fbsdeShiftNormSq
      (fun a ↦ stepShiftB D δ b_in u₁ a - stepShiftB D δ b_in u₂ a)
      (fun a ↦ stepShiftF D β₁ δ f_in u₁ a - stepShiftF D β₁ δ f_in u₂ a)
      (fun a j ↦ stepShiftS D δ σ_in u₁ a j - stepShiftS D δ σ_in u₂ a j)
      (fun ω ↦ stepShiftG D μ₁ δ g_in u₁ ω - stepShiftG D μ₁ δ g_in u₂ ω) ≤
      16 * L' ^ 2 * δ ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
  have hξT_sm (u : MultiFBSDEState μ ℱ T d m) : StronglyMeasurable[ℱ T] (stepXiT u) :=
    stronglyMeasurable_condExp
  have hξT_mem (u : MultiFBSDEState μ ℱ T d m) : MemLp (stepXiT u) 2 μ :=
    MemLp.condExp one_le_two (Lp.memLp (fbsdeξ u))
  have hG_mem (u : MultiFBSDEState μ ℱ T d m) : MemLp (stepShiftG D μ₁ δ g_in u) 2 μ := by
    obtain ⟨-, hmem⟩ := caratheodory_g_memLp D.g_sm D.g_lip D.g0_mem (hξT_sm u) (hξT_mem u)
    exact hg_in_mem.add ((hmem.sub ((hξT_mem u).const_smul μ₁)).const_smul δ)
  have hXnn : 0 ≤ ∑ a : Fin d, ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hYnn : 0 ≤ ∑ a : Fin d, ‖fbsdeY u₁ a - fbsdeY u₂ a‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hZnn : 0 ≤ ∑ a : Fin d, ∑ j : Fin m, ‖fbsdeZ u₁ a j - fbsdeZ u₂ a j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_bd : ∑ a : Fin d, ‖stepShiftB D δ b_in u₁ a - stepShiftB D δ b_in u₂ a‖ ^ 2 ≤
      3 * L' ^ 2 * δ ^ 2 * ((∑ a : Fin d, ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2) +
        (∑ a : Fin d, ‖fbsdeY u₁ a - fbsdeY u₂ a‖ ^ 2) +
        ∑ a : Fin d, ∑ j : Fin m, ‖fbsdeZ u₁ a j - fbsdeZ u₂ a j‖ ^ 2) := by
    have hsub : ∀ a, stepShiftB D δ b_in u₁ a - stepShiftB D δ b_in u₂ a =
        δ • ((caratheodory_multi_memLp D.b_sm D.b_lip D.b0_mem (fbsdeX u₁) (fbsdeY u₁)
          (fun c j ↦ fbsdeZ u₁ c j) a).toLp _ -
        (caratheodory_multi_memLp D.b_sm D.b_lip D.b0_mem (fbsdeX u₂) (fbsdeY u₂)
          (fun c j ↦ fbsdeZ u₂ c j) a).toLp _) := fun a ↦ by
      dsimp only [stepShiftB]; rw [add_sub_add_left_eq_sub, ← smul_sub]
    simp_rw [hsub, norm_smul, Real.norm_of_nonneg hδ0, mul_pow, ← Finset.mul_sum]
    have hsum_le := caratheodory_multi_L2_diff_le hL_le D.b_sm D.b_lip D.b0_mem
      (fbsdeX u₁) (fbsdeX u₂) (fbsdeY u₁) (fbsdeY u₂)
      (fun c j ↦ fbsdeZ u₁ c j) (fun c j ↦ fbsdeZ u₂ c j)
    nlinarith [sq_nonneg δ]
  have hσ_bd : ∑ a : Fin d, ∑ j : Fin m,
      ‖stepShiftS D δ σ_in u₁ a j - stepShiftS D δ σ_in u₂ a j‖ ^ 2 ≤
      3 * L' ^ 2 * δ ^ 2 * ((∑ a : Fin d, ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2) +
        (∑ a : Fin d, ‖fbsdeY u₁ a - fbsdeY u₂ a‖ ^ 2) +
        ∑ a : Fin d, ∑ j : Fin m, ‖fbsdeZ u₁ a j - fbsdeZ u₂ a j‖ ^ 2) := by
    have hsub : ∀ a j, stepShiftS D δ σ_in u₁ a j - stepShiftS D δ σ_in u₂ a j =
        δ • ((caratheodory_sigma_memLp D.σ_sm D.σ_lip D.σ0_mem (fbsdeX u₁) (fbsdeY u₁)
          (fun c k ↦ fbsdeZ u₁ c k) a j).toLp _ -
        (caratheodory_sigma_memLp D.σ_sm D.σ_lip D.σ0_mem (fbsdeX u₂) (fbsdeY u₂)
          (fun c k ↦ fbsdeZ u₂ c k) a j).toLp _) := fun a j ↦ by
      dsimp only [stepShiftS]; rw [add_sub_add_left_eq_sub, ← smul_sub]
    simp_rw [hsub, norm_smul, Real.norm_of_nonneg hδ0, mul_pow, ← Finset.mul_sum]
    have hsum_le := caratheodory_sigma_L2_diff_le hL_le D.σ_sm D.σ_lip D.σ0_mem
      (fbsdeX u₁) (fbsdeX u₂) (fbsdeY u₁) (fbsdeY u₂)
      (fun c k ↦ fbsdeZ u₁ c k) (fun c k ↦ fbsdeZ u₂ c k)
    nlinarith [sq_nonneg δ]
  have hf_bd : ∑ a : Fin d, ‖stepShiftF D β₁ δ f_in u₁ a - stepShiftF D β₁ δ f_in u₂ a‖ ^ 2 ≤
      (8 * L' ^ 2) * δ ^ 2 * ((∑ a : Fin d, ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2) +
        (∑ a : Fin d, ‖fbsdeY u₁ a - fbsdeY u₂ a‖ ^ 2) +
        ∑ a : Fin d, ∑ j : Fin m, ‖fbsdeZ u₁ a j - fbsdeZ u₂ a j‖ ^ 2) := by
    let df a := (caratheodory_multi_memLp D.f_sm D.f_lip D.f0_mem (fbsdeX u₁) (fbsdeY u₁)
        (fun c j ↦ fbsdeZ u₁ c j) a).toLp _ -
      (caratheodory_multi_memLp D.f_sm D.f_lip D.f0_mem (fbsdeX u₂) (fbsdeY u₂)
        (fun c j ↦ fbsdeZ u₂ c j) a).toLp _
    have hsub : ∀ a, stepShiftF D β₁ δ f_in u₁ a - stepShiftF D β₁ δ f_in u₂ a =
        δ • (df a - β₁ • (fbsdeX u₁ a - fbsdeX u₂ a)) := fun a ↦ by
      dsimp only [stepShiftF, df]; rw [add_sub_add_left_eq_sub, ← smul_sub]
      congr 1; rw [smul_sub]; abel
    simp_rw [hsub, norm_smul, Real.norm_of_nonneg hδ0, mul_pow, ← Finset.mul_sum]
    have htri : ∀ a : Fin d, ‖df a - β₁ • (fbsdeX u₁ a - fbsdeX u₂ a)‖ ^ 2 ≤
        2 * ‖df a‖ ^ 2 + 2 * β₁ ^ 2 * ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2 := fun a ↦ by
      have hn := norm_sub_le (df a) (β₁ • (fbsdeX u₁ a - fbsdeX u₂ a))
      rw [norm_smul, Real.norm_of_nonneg hβ₁] at hn
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖df a‖ - β₁ * ‖fbsdeX u₁ a - fbsdeX u₂ a‖)]
    have hf_lip_sum := caratheodory_multi_L2_diff_le hL_le D.f_sm D.f_lip D.f0_mem
      (fbsdeX u₁) (fbsdeX u₂) (fbsdeY u₁) (fbsdeY u₂)
      (fun c j ↦ fbsdeZ u₁ c j) (fun c j ↦ fbsdeZ u₂ c j)
    have hsum : ∑ a : Fin d, ‖df a - β₁ • (fbsdeX u₁ a - fbsdeX u₂ a)‖ ^ 2 ≤
        ∑ a : Fin d, (2 * ‖df a‖ ^ 2 + 2 * β₁ ^ 2 * ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2) :=
      Finset.sum_le_sum fun a _ ↦ htri a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hβsq : β₁ ^ 2 ≤ L' ^ 2 := pow_le_pow_left₀ hβ₁ hβ_le 2
    have hsum_le : ∑ a : Fin d, ‖df a - β₁ • (fbsdeX u₁ a - fbsdeX u₂ a)‖ ^ 2 ≤
        8 * L' ^ 2 * ((∑ a : Fin d, ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2) +
          (∑ a : Fin d, ‖fbsdeY u₁ a - fbsdeY u₂ a‖ ^ 2) +
          ∑ a : Fin d, ∑ j : Fin m, ‖fbsdeZ u₁ a j - fbsdeZ u₂ a j‖ ^ 2) := by
      nlinarith [hf_lip_sum, hsum]
    nlinarith [sq_nonneg δ]
  have hg_bd : ∫ ω, ‖stepShiftG D μ₁ δ g_in u₁ ω - stepShiftG D μ₁ δ g_in u₂ ω‖ ^ 2 ∂μ ≤
      4 * L' ^ 2 * δ ^ 2 * ‖fbsdeξ u₁ - fbsdeξ u₂‖ ^ 2 := by
    have hce_le : ∫ ω, ‖stepXiT u₁ ω - stepXiT u₂ ω‖ ^ 2 ∂μ ≤ ‖fbsdeξ u₁ - fbsdeξ u₂‖ ^ 2 :=
      condExp_multiState_L2_sq_le (fbsdeξ u₁) (fbsdeξ u₂)
    have hpt : ∀ ω, ‖stepShiftG D μ₁ δ g_in u₁ ω - stepShiftG D μ₁ δ g_in u₂ ω‖ ^ 2 ≤
        4 * L' ^ 2 * δ ^ 2 * ‖stepXiT u₁ ω - stepXiT u₂ ω‖ ^ 2 := fun ω ↦ by
      simp only [stepShiftG]
      generalize stepXiT u₁ ω = x₁; generalize stepXiT u₂ ω = x₂
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hδ0, mul_pow,
        show D.g ω x₁ - μ₁ • x₁ - (D.g ω x₂ - μ₁ • x₂) = D.g ω x₁ - D.g ω x₂ - μ₁ • (x₁ - x₂) by
          rw [smul_sub]; abel]
      have htri := norm_sub_le (D.g ω x₁ - D.g ω x₂) (μ₁ • (x₁ - x₂))
      rw [norm_smul, Real.norm_of_nonneg hμ₁] at htri
      have hlip := (D.g_lip ω x₁ x₂).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
      have hμl := mul_le_mul_of_nonneg_right hμ_le (norm_nonneg (x₁ - x₂))
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (show ‖D.g ω x₁ - D.g ω x₂ - μ₁ • (x₁ - x₂)‖ ≤ 2 * L' * ‖x₁ - x₂‖ by linarith) 2
      nlinarith [sq_nonneg δ]
    exact (integral_mono (((hG_mem u₁).sub (hG_mem u₂)).norm.integrable_sq)
      ((((hξT_mem u₁).sub (hξT_mem u₂)).norm.integrable_sq).const_mul
        (4 * L' ^ 2 * δ ^ 2)) hpt).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hce_le (by positivity))
  have hU_sq : ‖u₁ - u₂‖ ^ 2 =
      (∑ a : Fin d, ‖fbsdeX u₁ a - fbsdeX u₂ a‖ ^ 2) +
      (∑ a : Fin d, ‖fbsdeY u₁ a - fbsdeY u₂ a‖ ^ 2) +
      (∑ a : Fin d, ∑ j : Fin m, ‖fbsdeZ u₁ a j - fbsdeZ u₂ a j‖ ^ 2) +
      ‖fbsdeξ u₁ - fbsdeξ u₂‖ ^ 2 := by rw [multiFBSDEState_norm_sq]; rfl
  simp only [fbsdeShiftNormSq]
  rw [hU_sq]
  have hc : 0 ≤ L' ^ 2 * δ ^ 2 := by positivity
  linarith [hb_bd, hσ_bd, hf_bd, hg_bd, mul_nonneg hc hXnn, mul_nonneg hc hYnn,
    mul_nonneg hc hZnn, mul_nonneg hc (sq_nonneg ‖fbsdeξ u₁ - fbsdeξ u₂‖)]

/-- One continuation step of Peng–Wu (1999): if the system is solvable for all shifts at `α₀`
and `0 ≤ δ ≤ (8 L' √K + 1)⁻¹` with `α₀ + δ ≤ 1`, then it is solvable for all shifts at
`α₀ + δ`. -/
private lemma solvableAt_step (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_mem : MemLp x₀ 2 μ)
    {α₀ δ : ℝ} (hα0 : 0 ≤ α₀) (hδ0 : 0 ≤ δ) (hαδ : α₀ + δ ≤ 1)
    (hδ_le : δ ≤ (8 * max (D.L : ℝ) (max μ₁ β₁) * Real.sqrt (pengWuConst T D.L μ₁ β₁) + 1)⁻¹)
    (hSolv : SolvableAt hW D μ₁ β₁ x₀ α₀) :
    SolvableAt hW D μ₁ β₁ x₀ (α₀ + δ) := by
  intro b_in f_in σ_in g_in hg_in_sm hg_in_mem
  set L' : ℝ := max (D.L : ℝ) (max μ₁ β₁)
  set K : ℝ := pengWuConst T D.L μ₁ β₁
  have hL'_pos : 0 < L' := lt_of_lt_of_le hM.μ₁_pos ((le_max_left _ _).trans (le_max_right _ _))
  have hK_nn : 0 ≤ K := by
    have hγ : 0 < min μ₁ β₁ := lt_min hM.μ₁_pos hM.β₁_pos
    dsimp only [K, pengWuConst]
    positivity
  have hμ_le : μ₁ ≤ L' := (le_max_left _ _).trans (le_max_right _ _)
  have hβ_le : β₁ ≤ L' := (le_max_right _ _).trans (le_max_right _ _)
  have hL_le : (D.L : ℝ) ≤ L' := le_max_left _ _
  let E := MultiFBSDEState μ ℱ T d m
  let bShift : E → Fin d → PredictableL2 μ ℱ T := stepShiftB D δ b_in
  let σShift : E → Fin d → Fin m → PredictableL2 μ ℱ T := stepShiftS D δ σ_in
  let fShift : E → Fin d → PredictableL2 μ ℱ T := stepShiftF D β₁ δ f_in
  let gShift : E → Ω → MultiState d := stepShiftG D μ₁ δ g_in
  have hgShift_prop (u : E) :
      StronglyMeasurable[ℱ T] (gShift u) ∧ MemLp (gShift u) 2 μ := by
    have hξT_sm : StronglyMeasurable[ℱ T] (stepXiT u) := stronglyMeasurable_condExp
    have hξT_mem : MemLp (stepXiT u) 2 μ := MemLp.condExp one_le_two (Lp.memLp (fbsdeξ u))
    obtain ⟨hsm, hmem⟩ := caratheodory_g_memLp D.g_sm D.g_lip D.g0_mem hξT_sm hξT_mem
    exact ⟨hg_in_sm.add ((hsm.sub (hξT_sm.const_smul μ₁)).const_smul δ),
      hg_in_mem.add ((hmem.sub (hξT_mem.const_smul μ₁)).const_smul δ)⟩
  choose XOf YOf ZOf bPOf fPOf σPOf Y₀Of hSolOf using fun u : E ↦
    hSolv (bShift u) (fShift u) (σShift u) (gShift u) (hgShift_prop u).1 (hgShift_prop u).2
  let Φ (u : E) : E :=
    mkFBSDEState
      (fun a ↦ (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem (bPOf u) (σPOf u) a).toLp _)
      (fun a ↦ (multiItoProcess_toPredictableL2 hW T (hSolOf u).Y₀_sm (hSolOf u).Y₀_mem
        (fun c ↦ -fPOf u c) (ZOf u) a).toLp _)
      (ZOf u)
      ((multiItoProcess_memLp hW T hx₀_mem (bPOf u) (σPOf u) le_rfl).toLp _)
  -- Contraction bound: `‖Φ u₁ - Φ u₂‖ ≤ (1/2) * ‖u₁ - u₂‖`.
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hap := multi_fbsde_monotone_apriori_le hW D hM hα0 (by linarith) hx₀_sm hx₀_mem
      (hgShift_prop u₁).2 (hgShift_prop u₂).2 (hSolOf u₁) (hSolOf u₂)
    have hnorm_lhs : ‖Φ u₁ - Φ u₂‖ ^ 2 =
        (∑ a : Fin d,
          ‖(multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem (bPOf u₁) (σPOf u₁) a).toLp _ -
          (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem (bPOf u₂) (σPOf u₂) a).toLp _‖ ^ 2) +
        (∑ a : Fin d, ‖(multiItoProcess_toPredictableL2 hW T (hSolOf u₁).Y₀_sm (hSolOf u₁).Y₀_mem
            (fun c ↦ -fPOf u₁ c) (ZOf u₁) a).toLp _ -
          (multiItoProcess_toPredictableL2 hW T (hSolOf u₂).Y₀_sm (hSolOf u₂).Y₀_mem
            (fun c ↦ -fPOf u₂ c) (ZOf u₂) a).toLp _‖ ^ 2) +
        (∑ a : Fin d, ∑ j : Fin m, ‖ZOf u₁ a j - ZOf u₂ a j‖ ^ 2) +
        (∫ ω, ‖XOf u₁ T ω - XOf u₂ T ω‖ ^ 2 ∂μ) := by
      have hsub_ξ : ‖(multiItoProcess_memLp hW T hx₀_mem (bPOf u₁) (σPOf u₁) le_rfl).toLp _ -
          (multiItoProcess_memLp hW T hx₀_mem (bPOf u₂) (σPOf u₂) le_rfl).toLp _‖ ^ 2 =
          ∫ ω, ‖XOf u₁ T ω - XOf u₂ T ω‖ ^ 2 ∂μ := by
        rw [Lp_multiState_norm_sq_eq]
        refine integral_congr_ae ?_
        let m₁ := multiItoProcess_memLp hW T hx₀_mem (bPOf u₁) (σPOf u₁) le_rfl
        let m₂ := multiItoProcess_memLp hW T hx₀_mem (bPOf u₂) (σPOf u₂) le_rfl
        filter_upwards [Lp.coeFn_sub (m₁.toLp _) (m₂.toLp _), MemLp.coeFn_toLp m₁,
          MemLp.coeFn_toLp m₂, (hSolOf u₁).X_eq, (hSolOf u₂).X_eq] with ω hs h1 h2 hx1 hx2
        rw [hs, Pi.sub_apply, h1, h2, ← hx1 T le_rfl, ← hx2 T le_rfl]
      rw [show Φ u₁ - Φ u₂ = _ from rfl, mkFBSDEState_sub_norm_sq, hsub_ξ]
    have hshift_bd := stepShift_normSq_le D hM.μ₁_pos.le hM.β₁_pos.le hδ0 hL_le hμ_le hβ_le
      b_in f_in σ_in hg_in_mem u₁ u₂
    have hcoeff : K * (16 * L' ^ 2 * δ ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
      have hmul : 8 * L' * Real.sqrt K * δ ≤ 1 := by
        have hpos : 0 < 8 * L' * Real.sqrt K + 1 := by positivity
        have := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 8 * L' * Real.sqrt K)
        have hle1 : (8 * L' * Real.sqrt K) * (8 * L' * Real.sqrt K + 1)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hpos]; linarith
        linarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * L' * Real.sqrt K * δ) hmul 2
      have hLHS : (8 * L' * Real.sqrt K * δ) ^ 2 = 4 * (K * (16 * L' ^ 2 * δ ^ 2)) := by
        ring_nf; rw [Real.sq_sqrt hK_nn]; ring
      linarith
    have hsq_le : ‖Φ u₁ - Φ u₂‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖u₁ - u₂‖) ^ 2 := by
      calc ‖Φ u₁ - Φ u₂‖ ^ 2
          ≤ K * fbsdeShiftNormSq (fun a ↦ bShift u₁ a - bShift u₂ a)
              (fun a ↦ fShift u₁ a - fShift u₂ a)
              (fun a j ↦ σShift u₁ a j - σShift u₂ a j)
              (fun ω ↦ gShift u₁ ω - gShift u₂ ω) := by rw [hnorm_lhs]; exact hap
        _ ≤ K * (16 * L' ^ 2 * δ ^ 2 * ‖u₁ - u₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hshift_bd hK_nn
        _ = K * (16 * L' ^ 2 * δ ^ 2) * ‖u₁ - u₂‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) ^ 2 * ‖u₁ - u₂‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ = ((1 / 2 : ℝ) * ‖u₁ - u₂‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  -- Apply Banach fixed point theorem on the complete space `MultiFBSDEState`.
  have : CompleteSpace (WithLp 2 (Fin m → PredictableL2 μ ℱ T)) := completeSpace_withLp2_fin
  have : CompleteSpace (WithLp 2 (Fin d → WithLp 2 (Fin m → PredictableL2 μ ℱ T))) :=
    completeSpace_withLp2_fin
  have : CompleteSpace (WithLp 2 (Fin d → PredictableL2 μ ℱ T)) := completeSpace_withLp2_fin
  have : CompleteSpace (WithLp 2 (WithLp 2 (Fin d → WithLp 2 (Fin m → PredictableL2 μ ℱ T)) ×
      Lp (MultiState d) 2 μ)) := completeSpace_withLp2_prod
  have : CompleteSpace (WithLp 2 (WithLp 2 (Fin d → PredictableL2 μ ℱ T) ×
      WithLp 2 (WithLp 2 (Fin d → WithLp 2 (Fin m → PredictableL2 μ ℱ T)) ×
        Lp (MultiState d) 2 μ))) := completeSpace_withLp2_prod
  have : CompleteSpace E := completeSpace_withLp2_prod
  obtain ⟨u, hfix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  have hu1 : ∀ a, fbsdeX u a =
      (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem (bPOf u) (σPOf u) a).toLp _ :=
    fun a ↦ by have := congrArg (fun v : E ↦ fbsdeX v a) hfix; exact this.symm
  have hu2 : ∀ a, fbsdeY u a =
      (multiItoProcess_toPredictableL2 hW T (hSolOf u).Y₀_sm (hSolOf u).Y₀_mem
        (fun c ↦ -fPOf u c) (ZOf u) a).toLp _ :=
    fun a ↦ by have := congrArg (fun v : E ↦ fbsdeY v a) hfix; exact this.symm
  have hu3 : ∀ a j, fbsdeZ u a j = ZOf u a j :=
    fun a j ↦ by have := congrArg (fun v : E ↦ fbsdeZ v a j) hfix; exact this.symm
  have hu4 : (fbsdeξ u) =
      (multiItoProcess_memLp hW T hx₀_mem (bPOf u) (σPOf u) le_rfl).toLp _ :=
    by have := congrArg (fun v : E ↦ fbsdeξ v) hfix; exact this.symm
  let X := multiItoProcess hW T x₀ (bPOf u) (σPOf u)
  let Y := multiItoProcess hW T (Y₀Of u) (fun c ↦ -fPOf u c) (ZOf u)
  have hX_ae_trim : ∀ a,
      (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 a) =ᵐ[trimMeasureT (μ := μ) T ℱ] ⇑(fbsdeX u a) := fun a ↦ by
    rw [hu1 a]
    exact (MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem
      (bPOf u) (σPOf u) a)).symm
  have hY_ae_trim : ∀ a,
      (fun p : ℝ≥0 × Ω ↦ Y p.1 p.2 a) =ᵐ[trimMeasureT (μ := μ) T ℱ] ⇑(fbsdeY u a) := fun a ↦ by
    rw [hu2 a]
    exact (MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T (hSolOf u).Y₀_sm
      (hSolOf u).Y₀_mem (fun c ↦ -fPOf u c) (ZOf u) a)).symm
  have hξT_eq : stepXiT u =ᵐ[μ] XOf u T := by
    have hXT_sm : StronglyMeasurable[ℱ T] (X T) :=
      multiItoProcess_stronglyAdapted hW T hx₀_sm (bPOf u) (σPOf u) T
    have hXT_mem : MemLp (X T) 2 μ :=
      multiItoProcess_memLp hW T hx₀_mem (bPOf u) (σPOf u) le_rfl
    have h1 : (fun ω ↦ (fbsdeξ u) ω) =ᵐ[μ] X T := by
      rw [hu4]; exact MemLp.coeFn_toLp _
    have h2 : stepXiT u =ᵐ[μ] μ[X T | ℱ T] := condExp_congr_ae h1
    have h3 : μ[X T | ℱ T] = X T :=
      condExp_of_stronglyMeasurable (ℱ.le T) hXT_sm (hXT_mem.integrable one_le_two)
    filter_upwards [h2, (hSolOf u).X_eq] with ω hω hx
    rw [hω, h3]; exact (hx T le_rfl).symm
  have hX_ae_prod : ∀ a,
      (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 a) =ᵐ[(timeMeasureT T).prod μ] ⇑(fbsdeX u a) := fun a ↦
    ae_prod_of_ae_trim ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
      (multiItoProcess_isStronglyPredictable hW T hx₀_sm (bPOf u) (σPOf u)))
      (Lp.stronglyMeasurable (fbsdeX u a)) (hX_ae_trim a)
  have hY_ae_prod : ∀ a,
      (fun p : ℝ≥0 × Ω ↦ Y p.1 p.2 a) =ᵐ[(timeMeasureT T).prod μ] ⇑(fbsdeY u a) := fun a ↦
    ae_prod_of_ae_trim ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
      (multiItoProcess_isStronglyPredictable hW T (hSolOf u).Y₀_sm (fun c ↦ -fPOf u c) (ZOf u)))
      (Lp.stronglyMeasurable (fbsdeY u a)) (hY_ae_trim a)
  have hX_eq_XOf : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ), X p.1 p.2 = XOf u p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hSolOf u).X_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hx ht
    exact (hx p.1 ht.2).symm
  have hY_eq_YOf : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ), Y p.1 p.2 = YOf u p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hSolOf u).Y_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hy ht
    exact (hy p.1 ht.2).symm
  have hZ_ae_trim : ∀ c j, ⇑(fbsdeZ u c j) =ᵐ[trimMeasureT (μ := μ) T ℱ] ⇑(ZOf u c j) :=
    fun c j ↦ by rw [hu3 c j]
  have hZ_ae_prod : ∀ c j, ⇑(fbsdeZ u c j) =ᵐ[(timeMeasureT T).prod μ] ⇑(ZOf u c j) :=
    fun c j ↦ by rw [hu3 c j]
  have hxyz_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      X p.1 p.2 = (multiVecOf fun c ↦ ⇑(fbsdeX u c) p) ∧
      Y p.1 p.2 = (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) ∧
      (fun c j ↦ ⇑(ZOf u c j) p) = (fun c j ↦ ⇑(fbsdeZ u c j) p) := by
    filter_upwards [ae_all_iff.mpr hX_ae_prod, ae_all_iff.mpr hY_ae_prod,
      ae_all_iff.mpr fun c ↦ ae_all_iff.mpr (hZ_ae_prod c)] with p hX hY hZ
    exact ⟨by ext c; exact hX c, by ext c; exact hY c, by funext c j; exact (hZ c j).symm⟩
  have hxyz_trim : ∀ᵐ p : ℝ≥0 × Ω ∂(trimMeasureT (μ := μ) T ℱ),
      X p.1 p.2 = (multiVecOf fun c ↦ ⇑(fbsdeX u c) p) ∧
      Y p.1 p.2 = (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) ∧
      (fun c j ↦ ⇑(ZOf u c j) p) = (fun c j ↦ ⇑(fbsdeZ u c j) p) := by
    filter_upwards [ae_all_iff.mpr hX_ae_trim, ae_all_iff.mpr hY_ae_trim,
      ae_all_iff.mpr fun c ↦ ae_all_iff.mpr (hZ_ae_trim c)] with p hX hY hZ
    exact ⟨by ext c; exact hX c, by ext c; exact hY c, by funext c j; exact (hZ c j).symm⟩
  have hb_prod : ∀ a, ⇑(bPOf u a) =ᵐ[(timeMeasureT T).prod μ]
      fun p ↦ (α₀ + δ) * D.b p.1 p.2 (multiVecOf fun c ↦ ⇑(fbsdeX u c) p)
        (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) (fun c j ↦ ⇑(fbsdeZ u c j) p) a + ⇑(b_in a) p :=
    fun a ↦ by
      let cb := (caratheodory_multi_memLp D.b_sm D.b_lip D.b0_mem
        (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a).toLp _
      have hsh_b : ⇑(bShift u a) =ᵐ[(timeMeasureT T).prod μ]
          fun p ↦ ⇑(b_in a) p + δ * D.b p.1 p.2 (multiVecOf fun c ↦ ⇑(fbsdeX u c) p)
            (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) (fun c j ↦ ⇑(fbsdeZ u c j) p) a := by
        refine ae_prod_of_ae_trim (Lp.stronglyMeasurable (bShift u a))
          ((Lp.stronglyMeasurable (b_in a)).add
            ((caratheodory_multi_stronglyMeasurable D.b_sm D.b_lip
              (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a).const_mul δ)) ?_
        filter_upwards [Lp.coeFn_add (b_in a) (δ • cb), Lp.coeFn_smul δ cb,
          MemLp.coeFn_toLp (caratheodory_multi_memLp D.b_sm D.b_lip D.b0_mem
            (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a)] with p ha hsm hc
        change ⇑(b_in a + δ • cb) p = _
        rw [ha, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hc]
      filter_upwards [(hSolOf u).b_ae_prod a, hX_eq_XOf, hY_eq_YOf, hxyz_prod, hsh_b]
        with p hb hx0 hy0 ⟨hXv, hYv, hZv⟩ hsh
      rw [hb, ← hx0, ← hy0, hXv, hYv, hZv]
      dsimp only [MultiFBSDEData.shiftAt, PiLp.add_apply, PiLp.smul_apply,
        multiVecOf_apply, smul_eq_mul] at *
      rw [Prod.mk.eta, hsh]; ring
  have hσ_prod : ∀ a j, ⇑(σPOf u a j) =ᵐ[(timeMeasureT T).prod μ]
      fun p ↦ (α₀ + δ) * D.σ p.1 p.2 (multiVecOf fun c ↦ ⇑(fbsdeX u c) p)
        (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) (fun c k ↦ ⇑(fbsdeZ u c k) p) a j +
        ⇑(σ_in a j) p :=
    fun a j ↦ by
      let cs := (caratheodory_sigma_memLp D.σ_sm D.σ_lip D.σ0_mem
        (fbsdeX u) (fbsdeY u) (fun c k ↦ fbsdeZ u c k) a j).toLp _
      have hsh_s : ⇑(σShift u a j) =ᵐ[(timeMeasureT T).prod μ]
          fun p ↦ ⇑(σ_in a j) p + δ * D.σ p.1 p.2 (multiVecOf fun c ↦ ⇑(fbsdeX u c) p)
            (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) (fun c k ↦ ⇑(fbsdeZ u c k) p) a j := by
        refine ae_prod_of_ae_trim (Lp.stronglyMeasurable (σShift u a j))
          ((Lp.stronglyMeasurable (σ_in a j)).add
            ((caratheodory_sigma_stronglyMeasurable D.σ_sm D.σ_lip
              (fbsdeX u) (fbsdeY u) (fun c k ↦ fbsdeZ u c k) a j).const_mul δ)) ?_
        filter_upwards [Lp.coeFn_add (σ_in a j) (δ • cs), Lp.coeFn_smul δ cs,
          MemLp.coeFn_toLp (caratheodory_sigma_memLp D.σ_sm D.σ_lip D.σ0_mem
            (fbsdeX u) (fbsdeY u) (fun c k ↦ fbsdeZ u c k) a j)] with p ha hsm hc
        change ⇑(σ_in a j + δ • cs) p = _
        rw [ha, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hc]
      filter_upwards [(hSolOf u).σ_ae_prod a j, hX_eq_XOf, hY_eq_YOf, hxyz_prod, hsh_s]
        with p hs hx0 hy0 ⟨hXv, hYv, hZv⟩ hsh
      rw [hs, ← hx0, ← hy0, hXv, hYv, hZv]
      dsimp only [MultiFBSDEData.shiftAt] at *
      rw [Prod.mk.eta, hsh]; ring
  have hf_prod : ∀ a, ⇑(fPOf u a) =ᵐ[(timeMeasureT T).prod μ]
      fun p ↦ (α₀ + δ) * D.f p.1 p.2 (multiVecOf fun c ↦ ⇑(fbsdeX u c) p)
        (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) (fun c j ↦ ⇑(fbsdeZ u c j) p) a +
        (1 - (α₀ + δ)) * β₁ * ⇑(fbsdeX u a) p + ⇑(f_in a) p :=
    fun a ↦ by
      let cf := (caratheodory_multi_memLp D.f_sm D.f_lip D.f0_mem
        (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a).toLp _
      have hsh_f : ⇑(fShift u a) =ᵐ[(timeMeasureT T).prod μ]
          fun p ↦ ⇑(f_in a) p + δ * (D.f p.1 p.2 (multiVecOf fun c ↦ ⇑(fbsdeX u c) p)
            (multiVecOf fun c ↦ ⇑(fbsdeY u c) p) (fun c j ↦ ⇑(fbsdeZ u c j) p) a -
            β₁ * ⇑(fbsdeX u a) p) := by
        refine ae_prod_of_ae_trim (Lp.stronglyMeasurable (fShift u a))
          ((Lp.stronglyMeasurable (f_in a)).add
            (((caratheodory_multi_stronglyMeasurable D.f_sm D.f_lip
              (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a).sub
              ((Lp.stronglyMeasurable (fbsdeX u a)).const_mul β₁)).const_mul δ)) ?_
        filter_upwards [Lp.coeFn_add (f_in a) (δ • (cf - β₁ • fbsdeX u a)),
          Lp.coeFn_smul δ (cf - β₁ • fbsdeX u a), Lp.coeFn_sub cf (β₁ • fbsdeX u a),
          Lp.coeFn_smul β₁ (fbsdeX u a),
          MemLp.coeFn_toLp (caratheodory_multi_memLp D.f_sm D.f_lip D.f0_mem
            (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a)] with p ha hsm hsub hsmβ hc
        change ⇑(f_in a + δ • (cf - β₁ • fbsdeX u a)) p = _
        rw [ha, Pi.add_apply, hsm, Pi.smul_apply, hsub, Pi.sub_apply, hsmβ, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, hc]
      filter_upwards [(hSolOf u).f_ae_prod a, hX_eq_XOf, hY_eq_YOf, hxyz_prod, hsh_f]
        with p hf hx0 hy0 ⟨hXv, hYv, hZv⟩ hsh
      rw [hf, ← hx0, ← hy0, hXv, hYv, hZv]
      dsimp only [MultiFBSDEData.shiftAt, PiLp.add_apply, PiLp.smul_apply,
        multiVecOf_apply, smul_eq_mul] at *
      rw [Prod.mk.eta, hsh]; ring
  refine ⟨X, Y, ZOf u, bPOf u, fPOf u, σPOf u, Y₀Of u, {
    Y₀_sm := (hSolOf u).Y₀_sm
    Y₀_mem := (hSolOf u).Y₀_mem
    X_eq := ae_of_all _ fun _ _ _ ↦ rfl
    Y_eq := ae_of_all _ fun _ _ _ ↦ rfl
    Y_term := by
      filter_upwards [(hSolOf u).Y_term, (hSolOf u).X_eq, (hSolOf u).Y_eq, hξT_eq]
        with ω hterm hx hy hξ
      rw [show Y T ω = YOf u T ω from (hy T le_rfl).symm, hterm]
      dsimp only [MultiFBSDEData.shiftAt, gShift, stepShiftG]
      rw [hξ, hx T le_rfl]; ext a; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
    b_ae_prod := fun a ↦ by
      filter_upwards [hb_prod a, hxyz_prod] with p hb ⟨hXv, hYv, hZv⟩
      rw [hXv, hYv, hZv]; exact hb
    σ_ae_prod := fun a j ↦ by
      filter_upwards [hσ_prod a j, hxyz_prod] with p hs ⟨hXv, hYv, hZv⟩
      rw [hXv, hYv, hZv]; exact hs
    f_ae_prod := fun a ↦ by
      filter_upwards [hf_prod a, hxyz_prod] with p hf ⟨hXv, hYv, hZv⟩
      rw [hXv, hYv, hZv]; exact hf
    b_ae_trim := fun a ↦ by
      have ht := ae_trim_of_ae_prod (Lp.stronglyMeasurable (bPOf u a))
        (((caratheodory_multi_stronglyMeasurable D.b_sm D.b_lip
            (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a).const_mul (α₀ + δ)).add
          (Lp.stronglyMeasurable (b_in a))) (hb_prod a)
      filter_upwards [ht, hxyz_trim] with p hb ⟨hXv, hYv, hZv⟩
      rw [hXv, hYv, hZv]; exact hb
    σ_ae_trim := fun a j ↦ by
      have ht := ae_trim_of_ae_prod (Lp.stronglyMeasurable (σPOf u a j))
        (((caratheodory_sigma_stronglyMeasurable D.σ_sm D.σ_lip
            (fbsdeX u) (fbsdeY u) (fun c k ↦ fbsdeZ u c k) a j).const_mul (α₀ + δ)).add
          (Lp.stronglyMeasurable (σ_in a j))) (hσ_prod a j)
      filter_upwards [ht, hxyz_trim] with p hs ⟨hXv, hYv, hZv⟩
      rw [hXv, hYv, hZv]; exact hs
    f_ae_trim := fun a ↦ by
      have ht := ae_trim_of_ae_prod (Lp.stronglyMeasurable (fPOf u a))
        ((((caratheodory_multi_stronglyMeasurable D.f_sm D.f_lip
            (fbsdeX u) (fbsdeY u) (fun c j ↦ fbsdeZ u c j) a).const_mul (α₀ + δ)).add
          ((Lp.stronglyMeasurable (fbsdeX u a)).const_mul ((1 - (α₀ + δ)) * β₁))).add
          (Lp.stronglyMeasurable (f_in a))) (hf_prod a)
      filter_upwards [ht, hxyz_trim] with p hf ⟨hXv, hYv, hZv⟩
      rw [hXv, hYv, hZv]; exact hf
  }⟩

/-- **Peng–Wu (1999) Theorem 2.6: global existence and uniqueness of fully coupled
multidimensional FBSDEs on arbitrary finite horizons (`16.16`, [pengwu1999]).**

On any filtered probability space `(Ω, mΩ, ℱ, μ)` carrying an `m`-dimensional orthogonal filtered
Brownian motion `W` satisfying `HasMultiMRT hW T`, every Lipschitz `d`-dimensional coupled FBSDE
satisfying the Peng–Wu monotonicity condition (`μ₁ > 0, β₁ > 0`) admits a **unique** strong
predictable `L²` solution `(X, Y, Z, bP, fP, σP, Y₀)` on **any** finite horizon `T : ℝ≥0`.

Adapted from [pengwu1999]: differs from Theorem 2.6 by executing the continuation `α = 0 → α = 1`
with uniform explicit step `δ = 1 / (⌈8 L' √K + 1⌉₊ + 1)` on the `WithLp 2` product Hilbert space
`MultiFBSDEState`, avoiding any small-horizon assumption. -/
@[main_result, cite pengwu1999
  "Theorem 2.6 (Global existence and uniqueness via method of continuation)"
  (relation := adapted)]
theorem existsUnique_multi_coupled_fbsde_monotone
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (hmrt : HasMultiMRT (d := d) hW T)
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_mem : MemLp x₀ 2 μ) :
    (∃ X Y Z bP fP σP Y₀,
      IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X Y Z bP fP σP Y₀) ∧
    ∀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀,
      IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀ →
      IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀ →
      (∀ a j, Z₁ a j = Z₂ a j) ∧
        (∀ a, b₁P a = b₂P a) ∧ (∀ a, f₁P a = f₂P a) ∧ (∀ a j, σ₁P a j = σ₂P a j) ∧
        (Y₁₀ =ᵐ[μ] Y₂₀) ∧
        (∀ᵐ ω ∂μ, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
        (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  let L' : ℝ := max (D.L : ℝ) (max μ₁ β₁)
  let K : ℝ := pengWuConst T D.L μ₁ β₁
  let M : ℝ := 8 * L' * Real.sqrt K + 1
  have hM_pos : 0 < M := by
    have hL'_pos : 0 < L' := lt_of_lt_of_le hM.μ₁_pos ((le_max_left _ _).trans (le_max_right _ _))
    have hK_nn : 0 ≤ K := by
      have hγ : 0 < min μ₁ β₁ := lt_min hM.μ₁_pos hM.β₁_pos
      dsimp only [K, pengWuConst]; positivity
    dsimp only [M]; positivity
  let N : ℕ := ⌈M⌉₊
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ M⁻¹ := by
    dsimp only [δ]
    rw [one_div]
    exact inv_anti₀ hM_pos ((Nat.le_ceil M).trans (by linarith))
  have hind : ∀ k : ℕ, k ≤ N + 1 → SolvableAt hW D μ₁ β₁ x₀ ((k : ℝ) * δ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using solvableAt_zero hW hmrt D hx₀_sm hx₀_mem
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N + 1 := Nat.le_of_succ_le hk
      have hstep_eq : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
      rw [hstep_eq]
      refine solvableAt_step hW D hM hx₀_sm hx₀_mem (by positivity) hδ_pos.le ?_ hδ_le (ih hk_le)
      have h1 : (k : ℝ) * δ + δ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
      rw [h1]
      dsimp only [δ]
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast hk
  have h1_solv : SolvableAt hW D μ₁ β₁ x₀ 1 := by
    have hN1 : ((N + 1 : ℕ) : ℝ) * δ = 1 := by
      dsimp only [δ]; push_cast; field_simp
    have h := hind (N + 1) le_rfl
    rwa [hN1] at h
  refine ⟨?_, fun X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀ h1 h2 ↦
    multi_fbsde_monotone_uniqueness hW D hM hx₀_sm hx₀_mem h1 h2⟩
  obtain ⟨X, Y, Z, bP, fP, σP, Y₀, hS⟩ := h1_solv 0 0 0 0 stronglyMeasurable_const MemLp.zero
  exact ⟨X, Y, Z, bP, fP, σP, Y₀, (shiftAt_one_zero_iff (μ₁ := μ₁) (β₁ := β₁) hW D).mpr hS⟩

/-- **Decoupled multidimensional FBSDE existence and uniqueness (`16.16`, [pardouxpeng1990]).**
Given any predictable `L²` forward process `X` with `ℱ T`-measurable `L²` terminal state `X T`,
the coupled backward Lipschitz BSDE with generator `f(t, ω, X_t, y, z)` and terminal condition
`g(ω, X_T)` admits a unique strong predictable `L²` solution on any finite horizon `T : ℝ≥0`.

Adapted from [pardouxpeng1990]: differs from Theorem 3.1 by composing the predictable forward
process `X` directly into the Carathéodory Lipschitz generator and terminal datum under
`HasMultiMRT hW T`. -/
@[main_result, cite pardouxpeng1990 "Theorem 3.1 (Decoupled FBSDE specialization)"
  (relation := adapted)]
theorem existsUnique_multi_decoupled_fbsde
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} {Lx Ly Lz : ℝ≥0}
    (hmrt : HasMultiMRT (d := d) hW T)
    {f : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {g : Ω → MultiState d → MultiState d}
    {X : ℝ≥0 → Ω → MultiState d}
    (hX_sp : IsStronglyPredictable ℱ X)
    (hX_mem : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 a) 2 (trimMeasureT (μ := μ) T ℱ))
    (hXT_sm : StronglyMeasurable[ℱ T] (X T))
    (hXT_mem : MemLp (X T) 2 μ)
    (hf_sm : ∀ x y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 x y z))
    (hf_lip : ∀ s ω x₁ x₂ y₁ y₂ z₁ z₂,
      ‖f s ω x₁ y₁ z₁ - f s ω x₂ y₂ z₂‖ ≤
        (Lx : ℝ) * ‖x₁ - x₂‖ + (Ly : ℝ) * ‖y₁ - y₂‖ +
          (Lz : ℝ) * Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j))
    (hf0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0 0 0 a) 2 (trimMeasureT (μ := μ) T ℱ))
    (hg_sm : ∀ x, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_lip : ∀ ω x₁ x₂, ‖g ω x₁ - g ω x₂‖ ≤ (Lx : ℝ) * ‖x₁ - x₂‖)
    (hg0 : MemLp (fun ω ↦ g ω 0) 2 μ) :
    let fX : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d :=
      fun s ω y z ↦ f s ω (X s ω) y z
    let ξX : Ω → MultiState d := fun ω ↦ g ω (X T ω)
    (∃ Y Z β Y₀, IsMultiBSDESolution hW T fX ξX Y Z β Y₀ ∧ IsStronglyPredictable ℱ Y) ∧
      ∀ Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀,
        IsMultiBSDESolution hW T fX ξX Y₁ Z₁ β₁ Y₁₀ →
        IsMultiBSDESolution hW T fX ξX Y₂ Z₂ β₂ Y₂₀ →
        (Y₁₀ =ᵐ[μ] Y₂₀) ∧ (∀ a j, Z₁ a j = Z₂ a j) ∧ (∀ a, β₁ a = β₂ a) ∧
          (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  intro fX ξX
  have hfX_sm : ∀ y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ fX p.1 p.2 y z) :=
    fun y z ↦ caratheodory_lip_stronglyMeasurable (E := MultiState d) Lx.coe_nonneg
      (fun x ↦ hf_sm x y z)
      (fun p x₁ x₂ ↦ by
        have h := hf_lip p.1 p.2 x₁ x₂ y y z z
        simp only [sub_self, norm_zero, mul_zero, add_zero, frobNormSq_eq_sum_sq, sq,
          Finset.sum_const_zero, Real.sqrt_zero] at h
        rwa [dist_eq_norm])
      hX_sp.measurable
  have hfX_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖fX s ω y₁ z₁ - fX s ω y₂ z₂‖ ≤
        (Ly : ℝ) * ‖y₁ - y₂‖ + (Lz : ℝ) * Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j) :=
    fun s ω y₁ y₂ z₁ z₂ ↦ by simpa [fX] using hf_lip s ω (X s ω) (X s ω) y₁ y₂ z₁ z₂
  have hfX0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ fX p.1 p.2 0 0 a) 2
      (trimMeasureT (μ := μ) T ℱ) := fun a ↦ by
    let XP : Fin d → PredictableL2 μ ℱ T := fun c ↦ (hX_mem c).toLp _
    let hL := max Lx (max Ly Lz)
    have hmem := caratheodory_multi_memLp (L := hL) hf_sm
      (fun t ω x₁ x₂ y₁ y₂ z₁ z₂ ↦ (hf_lip t ω x₁ x₂ y₁ y₂ z₁ z₂).trans (by
        have h1 : (Lx : ℝ) ≤ (hL : ℝ) := by exact_mod_cast le_max_left Lx (max Ly Lz)
        have h2 : (Ly : ℝ) ≤ (hL : ℝ) := by
          exact_mod_cast (le_max_left Ly Lz).trans (le_max_right Lx (max Ly Lz))
        have h3 : (Lz : ℝ) ≤ (hL : ℝ) := by
          exact_mod_cast (le_max_right Ly Lz).trans (le_max_right Lx (max Ly Lz))
        have ha : 0 ≤ ‖x₁ - x₂‖ := norm_nonneg _
        have hb : 0 ≤ ‖y₁ - y₂‖ := norm_nonneg _
        have hc : 0 ≤ Real.sqrt (frobNormSq fun c j ↦ z₁ c j - z₂ c j) := Real.sqrt_nonneg _
        nlinarith))
      hf0 XP 0 0 a
    refine hmem.ae_eq ?_
    filter_upwards [ae_all_iff.mpr fun c ↦ MemLp.coeFn_toLp (hX_mem c),
      Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := μ) T ℱ)] with p hp h0
    have h0p : ⇑(0 : PredictableL2 μ ℱ T) p = 0 := h0
    have hXv : (multiVecOf fun c ↦ ⇑(XP c) p) = X p.1 p.2 := by ext c; exact hp c
    have h0y : (multiVecOf fun c : Fin d ↦ ⇑((0 : Fin d → PredictableL2 μ ℱ T) c) p) = 0 := by
      ext c; exact h0p
    have h0z : (fun c j ↦ ⇑((0 : Fin d → Fin m → PredictableL2 μ ℱ T) c j) p) = 0 := by
      funext c j; exact h0p
    exact congrArg (fun v : MultiState d ↦ v a) (by rw [hXv, h0y, h0z])
  obtain ⟨hξ_sm, hξ_mem⟩ := caratheodory_g_memLp hg_sm hg_lip hg0 hXT_sm hXT_mem
  exact existsUnique_multi_bsde_pardoux_peng hW hmrt hfX_sm hfX_lip hfX0 hξ_sm hξ_mem

end Continuation

end OptimizationDynamics.OptimalControl.Stochastic.Multidim
