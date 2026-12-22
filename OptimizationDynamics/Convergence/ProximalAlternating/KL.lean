/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
public import OptimizationDynamics.Dynamics.Splitting.ProximalAlternating
import OptimizationDynamics.Convergence.ProximalAlternating.Basic
import OptimizationDynamics.Prox.Nonconvex
import OptimizationDynamics.Convergence.Descent.CompactKL
import OptimizationDynamics.Sequences.Descent
import Mathlib.Analysis.Normed.Operator.Prod
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Proximal alternating residuals and critical KL convergence

The objective has two extended-real nonsmooth terms and a differentiable coupling.
Actual slice minimizers give regular composite subgradients at the new pair. Proximal
comparison recovers energy continuity along cluster subsequences, without assuming
continuity of the nonsmooth terms.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

variable {E F : Type*} {g : E → EReal} {f : F → EReal} {Q : E × F → ℝ}

local notation "Φ" => (fun z : E × F ↦ g (Prod.fst z) + f (Prod.snd z) + (Q z : EReal))

private lemma pam_energy_ne_bot (hg : ∀ x, g x ≠ ⊥) (hf : ∀ y, f y ≠ ⊥) (p : E × F) :
    Φ p ≠ ⊥ := EReal.add_ne_bot_iff.mpr
  ⟨EReal.add_ne_bot_iff.mpr ⟨hg p.1, hf p.2⟩, EReal.coe_ne_bot _⟩

private lemma pam_energy_ne_top {p : E × F} (hg : g p.1 ≠ ⊤) (hf : f p.2 ≠ ⊤) :
    Φ p ≠ ⊤ := EReal.add_ne_top (EReal.add_ne_top hg hf) (EReal.coe_ne_top _)

private lemma pam_components_ne_top (hg : ∀ x, g x ≠ ⊥) (hf : ∀ y, f y ≠ ⊥)
    {p : E × F} (hp : Φ p ≠ ⊤) : g p.1 ≠ ⊤ ∧ f p.2 ≠ ⊤ := by
  have hs : g p.1 + f p.2 ≠ ⊤ := fun ht ↦ hp (by
    change g p.1 + f p.2 + (Q p : EReal) = ⊤
    rw [ht, EReal.top_add_coe])
  exact ⟨fun hgt ↦ hs (EReal.add_eq_top_iff.mpr (.inl ⟨hgt, hf p.2⟩)),
    fun hft ↦ hs (EReal.add_eq_top_iff.mpr (.inr ⟨hg p.1, hft⟩))⟩

private lemma pam_energy_toReal (hg : ∀ x, g x ≠ ⊥) (hf : ∀ y, f y ≠ ⊥)
    {p : E × F} (hgt : g p.1 ≠ ⊤) (hft : f p.2 ≠ ⊤) :
    (Φ p).toReal = (g p.1).toReal + (f p.2).toReal + Q p := by
  rw [EReal.toReal_add (EReal.add_ne_top hgt hft)
    (EReal.add_ne_bot_iff.mpr ⟨hg p.1, hf p.2⟩) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add hgt (hg p.1) hft (hf p.2), EReal.toReal_coe]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma pam_fst_derivative {X : E →L[ℝ] ℝ} {Y : F →L[ℝ] ℝ} {x : E} {y : F}
    (hQ : HasFDerivAt Q (X.comp (.fst ℝ E F) + Y.comp (.snd ℝ E F)) (x, y)) :
    HasFDerivAt (fun u ↦ Q (u, y)) X x := by
  convert! hQ.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) y x)) using 1
  ext v
  simp

private lemma pam_snd_derivative {X : E →L[ℝ] ℝ} {Y : F →L[ℝ] ℝ} {x : E} {y : F}
    (hQ : HasFDerivAt Q (X.comp (.fst ℝ E F) + Y.comp (.snd ℝ E F)) (x, y)) :
    HasFDerivAt (fun v ↦ Q (x, v)) Y y := by
  convert! hQ.comp y ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) y)) using 1
  ext v
  simp

/-- **Actual composite proximal alternating residual.** The two slice minima construct
a norm-limiting composite subgradient at the new pair. The first component includes the
change of the coupling derivative caused by the second block's update. A cross-derivative
bound gives the standard new-iterate relative-error estimate in the product max norm.
This differs from [attouch2010] by constructing the dual witness from the existing regular
product and smooth-perturbation rules, without supplied subgradients or convexity. -/
@[main_result, cite attouch2010 (relation := adapted),
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate)
    (rate := "Constructed composite subgradient with standard relative error")]
theorem proximalAlternating_residual_le
    {α β L : ℝ} {p q : E × F} {X : E × F → E →L[ℝ] ℝ} {Y : E × F → F →L[ℝ] ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 ≤ L)
    (hg : ∀ x, g x ≠ ⊥) (hf : ∀ y, f y ≠ ⊥)
    (hu : Splitting.IsProximalAlternatingUpdate Φ α β p q)
    (hQ : ∀ z, HasFDerivAt Q ((X z).comp (.fst ℝ E F) + (Y z).comp (.snd ℝ E F)) z)
    (hcross : ‖X q - X (q.1, p.2)‖ ≤ L * ‖q.2 - p.2‖) :
    ∃ ξ ∈ limitingSubdiff Φ q, ‖ξ‖ ≤ (α⁻¹ + β⁻¹ + L) * ‖q - p‖ := by
  have hm := pam_components_ne_top hg hf hu.1.1
  have hq := pam_components_ne_top hg hf hu.2.1
  have h₁ : innerSL ℝ (α⁻¹ • (p.1 - q.1)) ∈ frechetSubdiff (fun x ↦ Φ (x, p.2)) q.1 := by
    simpa only [smul_zero, sub_zero] using Prox.innerSL_mem_frechetSubdiff_of_mem_proximalPoints
      (x := p.1) (v := (0 : E)) hα (fun x ↦ pam_energy_ne_bot hg hf (x, p.2))
      (by simpa only [smul_zero, sub_zero] using hu.1)
  have h₂ : innerSL ℝ (β⁻¹ • (p.2 - q.2)) ∈ frechetSubdiff (fun y ↦ Φ (q.1, y)) q.2 := by
    simpa only [smul_zero, sub_zero] using Prox.innerSL_mem_frechetSubdiff_of_mem_proximalPoints
      (x := p.2) (v := (0 : F)) hβ (fun y ↦ pam_energy_ne_bot hg hf (q.1, y))
      (by simpa only [smul_zero, sub_zero] using hu.2)
  have heq₁ : (fun x ↦ Φ (x, p.2)) =
      (fun x ↦ g x + ((Q (x, p.2) + (f p.2).toReal : ℝ) : EReal)) := by
    funext x
    rw [EReal.coe_add, EReal.coe_toReal hm.2 (hf p.2)]
    ac_rfl
  have heq₂ : (fun y ↦ Φ (q.1, y)) =
      (fun y ↦ f y + ((Q (q.1, y) + (g q.1).toReal : ℝ) : EReal)) := by
    funext y
    rw [EReal.coe_add, EReal.coe_toReal hq.1 (hg q.1)]
    ac_rfl
  rw [heq₁] at h₁
  rw [heq₂] at h₂
  have hξ₁ := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    ((pam_fst_derivative (hQ (q.1, p.2))).add_const (f p.2).toReal)).mp h₁
  have hξ₂ := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    ((pam_snd_derivative (hQ (q.1, q.2))).add_const (g q.1).toReal)).mp h₂
  let ζ₁ := innerSL ℝ (α⁻¹ • (p.1 - q.1)) + (X q - X (q.1, p.2))
  let ζ₂ := innerSL ℝ (β⁻¹ • (p.2 - q.2))
  let ξ := ζ₁.comp (.fst ℝ E F) + ζ₂.comp (.snd ℝ E F)
  refine ⟨ξ, frechetSubdiff_subset_limitingSubdiff _ _ ?_, ?_⟩
  · apply (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hQ q)).mpr
    have heq : ξ - ((X q).comp (.fst ℝ E F) + (Y q).comp (.snd ℝ E F)) =
        (innerSL ℝ (α⁻¹ • (p.1 - q.1)) - X (q.1, p.2)).comp (.fst ℝ E F) +
        (innerSL ℝ (β⁻¹ • (p.2 - q.2)) - Y q).comp (.snd ℝ E F) := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [ξ, ζ₁, ζ₂, sub_apply, add_apply, ContinuousLinearMap.comp_apply]
      abel
    rw [heq]
    exact mem_frechetSubdiff_add_prod hξ₁ hξ₂
  · have hn₁ : ‖ζ₁‖ ≤ α⁻¹ * ‖q.1 - p.1‖ + L * ‖q.2 - p.2‖ := by
      calc ‖ζ₁‖ ≤ ‖innerSL ℝ (α⁻¹ • (p.1 - q.1))‖ + ‖X q - X (q.1, p.2)‖ := norm_add_le _ _
        _ ≤ α⁻¹ * ‖q.1 - p.1‖ + L * ‖q.2 - p.2‖ := by
          rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
            norm_sub_rev p.1 q.1]
          exact add_le_add le_rfl hcross
    have hn₂ : ‖ζ₂‖ = β⁻¹ * ‖q.2 - p.2‖ := by
      dsimp only [ζ₂]
      rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le),
        norm_sub_rev p.2 q.2]
    have hp₁ : ‖ζ₁.comp (.fst ℝ E F)‖ ≤ ‖ζ₁‖ := by
      calc _ ≤ ‖ζ₁‖ * ‖ContinuousLinearMap.fst ℝ E F‖ := ζ₁.opNorm_comp_le _
        _ ≤ ‖ζ₁‖ * 1 := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_fst_le ℝ E F) (norm_nonneg ζ₁)
        _ = ‖ζ₁‖ := mul_one _
    have hp₂ : ‖ζ₂.comp (.snd ℝ E F)‖ ≤ ‖ζ₂‖ := by
      calc _ ≤ ‖ζ₂‖ * ‖ContinuousLinearMap.snd ℝ E F‖ := ζ₂.opNorm_comp_le _
        _ ≤ ‖ζ₂‖ * 1 := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_snd_le ℝ E F) (norm_nonneg ζ₂)
        _ = ‖ζ₂‖ := mul_one _
    have hs : ‖ξ‖ ≤ ‖ζ₁‖ + ‖ζ₂‖ := (norm_add_le _ _).trans (add_le_add hp₁ hp₂)
    have hdx : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
    have hdy : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
    have hA := mul_le_mul_of_nonneg_left hdx (inv_nonneg.mpr hα.le)
    have hB := mul_le_mul_of_nonneg_left hdy (add_nonneg (inv_nonneg.mpr hβ.le) hL)
    nlinarith only [hs, hn₁, hn₂, hA, hB]

/-- **Two-block proximal comparison with a finite pair.** The actual block minima bound
the new composite value by the competitor's nonsmooth values, continuous coupling terms,
and two quadratic errors. This yields matching cluster energies when the steps vanish.
This differs from [attouch2010] by exposing the finite-value comparison in the canonical
proximal representation, without continuity assumptions on the nonsmooth terms. -/
@[main_result, cite attouch2010 (relation := adapted),
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate)
    (rate := "Finite-competitor comparison for subsequence energy continuity")]
theorem proximalAlternating_comparison_le
    {α β : ℝ} {p q z : E × F} (hα : 0 < α) (hβ : 0 < β)
    (hg : ∀ x, g x ≠ ⊥) (hf : ∀ y, f y ≠ ⊥)
    (hu : Splitting.IsProximalAlternatingUpdate Φ α β p q) (hz : Φ z ≠ ⊤) :
    (Φ q).toReal ≤ (g z.1).toReal + (f z.2).toReal + Q (z.1, p.2) - Q (q.1, p.2) +
      Q (q.1, z.2) + α⁻¹ / 2 * ‖z.1 - p.1‖ ^ 2 + β⁻¹ / 2 * ‖z.2 - p.2‖ ^ 2 := by
  have hm := pam_components_ne_top hg hf hu.1.1
  have hq := pam_components_ne_top hg hf hu.2.1
  have hzz := pam_components_ne_top hg hf hz
  have h₁ := Prox.apply_le_model_of_mem_proximalPoints (v := (0 : E))
    (x := p.1) (y := q.1) (z := z.1) hα le_rfl
    (by simpa only [smul_zero, sub_zero] using hu.1)
    (pam_energy_ne_top (g := g) (f := f) (Q := Q) (p := (z.1, p.2)) hzz.1 hm.2)
  have h₂ := Prox.apply_le_model_of_mem_proximalPoints (v := (0 : F))
    (x := p.2) (y := q.2) (z := z.2) hβ le_rfl
    (by simpa only [smul_zero, sub_zero] using hu.2)
    (pam_energy_ne_top (g := g) (f := f) (Q := Q) (p := (q.1, z.2)) hq.1 hzz.2)
  simp only [inner_zero_left, add_zero] at h₁ h₂
  rw [pam_energy_toReal (p := (q.1, p.2)) hg hf hm.1 hm.2,
    pam_energy_toReal (p := (z.1, p.2)) hg hf hzz.1 hm.2] at h₁
  rw [pam_energy_toReal (p := q) hg hf hq.1 hq.2,
    pam_energy_toReal (p := (q.1, z.2)) hg hf hq.1 hzz.2] at h₂
  rw [pam_energy_toReal (p := q) hg hf hq.1 hq.2]
  nlinarith only [h₁, h₂]

section Convergence

variable [ProperSpace E] [ProperSpace F]

/-- **Constructed two-block proximal alternating KL convergence.** Lower-semicontinuous
nonsmooth terms, an actually differentiable coupling with a uniformly bounded first-block
cross derivative, a real lower bound, and a compact finite initial sublevel construct an
actual path of finite length and its critical limit under local KL at critical points.
Both block minima, the path, the relative-error gradients, and matching cluster energies
are constructed. No nonsmooth continuity, supplied path, energy limit, or subsequence
energy-continuity hypothesis is needed.
This differs from [attouch2010] by using the existing effective-domain proximal points,
regular product calculus, norm-limiting subgradients, and compact KL convergence on the
ordinary product max norm, with explicit finite-value guards. -/
@[main_result, cite attouch2010 (relation := adapted),
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate)
    (rate := "Constructed finite-length alternating path and critical limit under local KL")]
theorem proximalAlternating_trajectory_tendsto_of_compact_sublevel
    {α β L : ℝ} {X : E × F → E →L[ℝ] ℝ} {Y : E × F → F →L[ℝ] ℝ} (p₀ : E × F)
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 ≤ L)
    (hg : ∀ x, g x ≠ ⊥) (hf : ∀ y, f y ≠ ⊥) (hp₀ : Φ p₀ ≠ ⊤)
    (hlscg : LowerSemicontinuous g) (hlscf : LowerSemicontinuous f)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ Φ z)
    (hQ : ∀ z, HasFDerivAt Q ((X z).comp (.fst ℝ E F) + (Y z).comp (.snd ℝ E F)) z)
    (hcross : ∀ x y₁ y₂, ‖X (x, y₂) - X (x, y₁)‖ ≤ L * ‖y₂ - y₁‖)
    (hK : IsCompact {z | Φ z ≤ Φ p₀})
    (hkl : ∀ z, (0 : E × F →L[ℝ] ℝ) ∈ limitingSubdiff Φ z → HasLocalSubdiffKLAt Φ z) :
    ∃ x : ℕ → E × F, x 0 = p₀ ∧
      (∀ n, Splitting.IsProximalAlternatingUpdate Φ α β (x n) (x (n + 1))) ∧
      Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ {z | Φ z ≤ Φ p₀}, Tendsto x atTop (𝓝 z) ∧
        (0 : E × F →L[ℝ] ℝ) ∈ limitingSubdiff Φ z ∧
        Tendsto (fun n ↦ (Φ (x n)).toReal) atTop (𝓝 (Φ z).toReal) := by
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun z ↦ (hQ z).continuousAt
  have hφlsc : LowerSemicontinuous Φ :=
    ((hlscg.comp continuous_fst).add' (hlscf.comp continuous_snd)
      (fun z ↦ EReal.continuousAt_add (.inr (hf z.2)) (.inl (hg z.1)))).add'
      (continuous_coe_real_ereal.comp hQc).lowerSemicontinuous
      (fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  have hφbot : ∀ z, Φ z ≠ ⊥ := pam_energy_ne_bot hg hf
  obtain ⟨x, hx, hdata⟩ := proximalAlternating_trajectory_exists p₀ hα hβ hφbot hp₀ hφlsc hbdd
  let a := min α⁻¹ β⁻¹ / 2
  let b := α⁻¹ + β⁻¹ + L
  let e : ℕ → ℝ := fun n ↦ (Φ (x n)).toReal
  let K := {z | Φ z ≤ Φ p₀}
  have ha : 0 < a := div_pos (lt_min (inv_pos.mpr hα) (inv_pos.mpr hβ)) zero_lt_two
  have hb : 0 < b := add_pos_of_pos_of_nonneg (add_pos (inv_pos.mpr hα) (inv_pos.mpr hβ)) hL
  have hfin : ∀ n, Φ (x n) ≠ ⊤ := fun n ↦ (hdata n).2
  have hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ e n - e (n + 1) := by
    intro n
    have hh := proximalAlternating_energy_le hα hβ hφbot (hdata n).1
    change Φ (x (n + 1)) + ((a * ‖x (n + 1) - x n‖ ^ 2 : ℝ) : EReal) ≤ Φ (x n) at hh
    rw [← EReal.coe_toReal (hfin (n + 1)) (hφbot _),
      ← EReal.coe_toReal (hfin n) (hφbot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
    dsimp only [e]
    rw [dist_eq_norm, norm_sub_rev]
    linarith only [hh]
  have hanti : Antitone e := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  have hxinK : ∀ n, x n ∈ K := by
    intro n
    change Φ (x n) ≤ Φ p₀
    rw [← hx, ← EReal.coe_toReal (hfin n) (hφbot _),
      ← EReal.coe_toReal (hfin 0) (hφbot _), EReal.coe_le_coe_iff]
    exact hanti (Nat.zero_le n)
  obtain ⟨m, hm⟩ := hbdd
  have hle : ∀ n, m ≤ e n := by
    intro n
    have hh := hm (x n)
    rw [← EReal.coe_toReal (hfin n) (hφbot _), EReal.coe_le_coe_iff] at hh
    exact hh
  have hsq : Tendsto (fun n ↦ dist (x n) (x (n + 1)) ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_le_sub_mul (V := fun n ↦ e n - m) ha
      (fun n ↦ sub_nonneg.mpr (hle n)) (fun _ ↦ sq_nonneg _)
      (fun n ↦ by linarith only [hdec n])
  have hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ Real.sqrt_sq dist_nonneg
  choose ξ hξ hnorm using fun n ↦ proximalAlternating_residual_le hα hβ hL hg hf
    (hdata n).1 hQ (hcross (x (n + 1)).1 (x n).2 (x (n + 1)).2)
  let u : ℕ → E × F := fun n ↦ x (n + 1)
  have hseq : ∀ (z : E × F) (σ : ℕ → ℕ), StrictMono σ → Tendsto (u ∘ σ) atTop (𝓝 z) →
      Φ z ≠ ⊥ ∧ Φ z ≠ ⊤ ∧ Tendsto (fun k ↦ (Φ (u (σ k))).toReal) atTop (𝓝 (Φ z).toReal) := by
    intro z σ hσ hlim
    have hy : Tendsto (fun k ↦ x (σ k + 1)) atTop (𝓝 z) := hlim
    have hp : Tendsto (fun k ↦ x (σ k)) atTop (𝓝 z) := hy.congr_dist (by
      have hd := hstep.comp hσ.tendsto_atTop
      change Tendsto (fun k ↦ dist (x (σ k)) (x (σ k + 1))) atTop (𝓝 0) at hd
      simpa only [dist_comm] using hd)
    have hzK : z ∈ K := hK.isClosed.mem_of_tendsto hy
      (Eventually.of_forall fun k ↦ hxinK (σ k + 1))
    have hzt : Φ z ≠ ⊤ := by
      intro ht
      change Φ z ≤ Φ p₀ at hzK
      exact hp₀ (top_le_iff.mp (ht ▸ hzK))
    have hzz := pam_components_ne_top hg hf hzt
    let M : ℕ → ℝ := fun k ↦ (g z.1).toReal + (f z.2).toReal +
      Q (z.1, (x (σ k)).2) - Q ((x (σ k + 1)).1, (x (σ k)).2) +
      Q ((x (σ k + 1)).1, z.2) + α⁻¹ / 2 * ‖z.1 - (x (σ k)).1‖ ^ 2 +
      β⁻¹ / 2 * ‖z.2 - (x (σ k)).2‖ ^ 2
    have hQ₁ : Tendsto (fun k ↦ Q (z.1, (x (σ k)).2)) atTop (𝓝 (Q z)) :=
      hQc.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hp.snd_nhds)
    have hQ₂ : Tendsto (fun k ↦ Q ((x (σ k + 1)).1, (x (σ k)).2)) atTop (𝓝 (Q z)) :=
      hQc.continuousAt.tendsto.comp (hy.fst_nhds.prodMk_nhds hp.snd_nhds)
    have hQ₃ : Tendsto (fun k ↦ Q ((x (σ k + 1)).1, z.2)) atTop (𝓝 (Q z)) :=
      hQc.continuousAt.tendsto.comp (hy.fst_nhds.prodMk_nhds tendsto_const_nhds)
    have hA : Tendsto (fun k ↦ α⁻¹ / 2 * ‖z.1 - (x (σ k)).1‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using
        (((tendsto_const_nhds (x := z.1)).sub hp.fst_nhds).norm.pow 2).const_mul (α⁻¹ / 2)
    have hB : Tendsto (fun k ↦ β⁻¹ / 2 * ‖z.2 - (x (σ k)).2‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using
        (((tendsto_const_nhds (x := z.2)).sub hp.snd_nhds).norm.pow 2).const_mul (β⁻¹ / 2)
    have hM : Tendsto M atTop (𝓝 (Φ z).toReal) := by
      have hv : (g z.1).toReal + (f z.2).toReal + Q z - Q z + Q z + 0 + 0 =
          (Φ z).toReal := by rw [pam_energy_toReal hg hf hzz.1 hzz.2]; ring
      have hh := (((((tendsto_const_nhds (x := (g z.1).toReal + (f z.2).toReal)).add hQ₁).sub
        hQ₂).add hQ₃).add hA).add hB
      rw [hv] at hh
      exact hh
    have hME : Tendsto (fun k ↦ (M k : EReal)) atTop (𝓝 (Φ z)) := by
      have hh := continuous_coe_real_ereal.continuousAt.tendsto.comp hM
      change Tendsto (fun k ↦ (M k : EReal)) atTop (𝓝 ((Φ z).toReal : EReal)) at hh
      rwa [EReal.coe_toReal hzt (hφbot z)] at hh
    have hupper : ∀ k, Φ (x (σ k + 1)) ≤ (M k : EReal) := by
      intro k
      rw [← EReal.coe_toReal (hfin _) (hφbot _), EReal.coe_le_coe_iff]
      exact proximalAlternating_comparison_le hα hβ hg hf (hdata (σ k)).1 hzt
    have hE : Tendsto (fun k ↦ Φ (x (σ k + 1))) atTop (𝓝 (Φ z)) := by
      refine tendsto_order.2 ⟨fun A hA ↦ hy.eventually (hφlsc z A hA), fun B hB ↦ ?_⟩
      exact (hME.eventually (eventually_lt_nhds hB)).mono fun k hk ↦ (hupper k).trans_lt hk
    exact ⟨hφbot z, hzt, (EReal.tendsto_toReal hzt (hφbot z)).comp hE⟩
  obtain ⟨henergy, _, hsum, z, hz, hlim, hzero⟩ :=
    subdiffKL_critical_convergence_of_compact_descent (x := u) (ξ := ξ) hK
      (Eventually.of_forall fun n ↦ hxinK (n + 1)) ha hb hξ
      (fun n ↦ hdec (n + 1))
      (fun n ↦ by simpa only [u, dist_eq_norm, norm_sub_rev] using hnorm (n + 1)) hseq hkl
  obtain ⟨c, hc, hconst⟩ := henergy
  have hcz : c = (Φ z).toReal := by
    change c = (g z.1 + f z.2 + (Q z : EReal)).toReal
    rw [hconst z hz, EReal.toReal_coe]
  have hlimx : Tendsto x atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).mp hlim
  refine ⟨x, hx, fun n ↦ (hdata n).1, (summable_nat_add_iff 1).mp hsum,
    z, hK.isClosed.mem_of_tendsto hlimx (Eventually.of_forall hxinK), hlimx, hzero, ?_⟩
  change Tendsto e atTop (𝓝 (Φ z).toReal)
  rw [← hcz]
  exact (tendsto_add_atTop_iff_nat 1).mp hc

end Convergence

end OptimizationDynamics
