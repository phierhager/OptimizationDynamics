/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Banach-Space Difference Quotients and Nirenberg H² Regularity for Elliptic PDEs

Formalizes Evans §5.8.2 Theorem 3(i) and §6.3.1 Theorem 1 (Brezis Theorem 9.25) at maximal
Mathlib generality:

1. **Banach-space / Haar-measure directional difference-quotient calculus (`dirDiffQuot`)**:
   - `dirDiffQuot_smul`: discrete Leibniz rule for arbitrary real vector spaces `E, F`.
   - `dirDiffQuot_ibp`: discrete IBP `∫ (D_e^h u) v dμ = - ∫ u (D_e^{-h} v) dμ` for any additive
     group `E` with a right-translation-invariant measure `μ`.
   - `dirDiffQuot_fderiv_comm`: Fréchet-derivative commutation for arbitrary normed spaces `E, F`.
   - `dirDiffQuot_lp_le`: Evans §5.8.2 Thm. 3(i) `∫ ‖D_e^h u‖^p dμ ≤ ∫ ‖Du(·) e‖^p dμ` for any
     second-countable normed space `E` with `σ`-finite right-invariant Borel measure `μ`, any real
     Banach space `F`, any direction `e : E`, any `p ≥ 1`, and any `h ≠ 0`.
2. **Coordinate difference-quotient specializations on `Fin d → ℝ`** (`shiftDir`, `diffQuot`,
   `pDeriv`, `gradNormSq`, `matBilin`, `diffQuot_mul`, `diffQuot_ibp`, `diffQuot_partialDeriv_comm`,
   `diffQuot_lp_le`) — derived directly from the Banach-space layer.
3. **Global variable-coefficient Nirenberg `H²` regularity** (`nirenberg_h2_global_le`,
   `nirenberg_h2_limit_global_le`) for compactly supported solutions on `ℝ^d` (`∀ d ≥ 1`).
4. **Full interior cutoff Nirenberg `H²` regularity** (`nirenberg_h2_interior_le`,
   `nirenberg_h2_limit_interior_le`, `nirenberg_h2_limit_interior_with_c_le`):
   arbitrary dimension `d ≥ 1`, arbitrary open `Ω ⊂ ℝ^d`, arbitrary measurable `V ⊆ {ζ = 1} ⊂⊂ Ω`,
   variable uniformly elliptic bounded Lipschitz `A(x)`, bounded zero-order term `c(x) u`, and
   **no compact support assumption on `u`**.

Background references: [evans2010] and [brezis2011].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace OptimizationDynamics.PDE.Elliptic.NirenbergH2Regularity

section BanachDirDiffQuot

/-- General directional difference quotient `D_e^h u(x) := h⁻¹ • (u (x + h • e) - u x)`
for maps between arbitrary real vector spaces. -/
def dirDiffQuot {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E) (h : ℝ) (u : E → F) (x : E) : F :=
  h⁻¹ • (u (x + h • e) - u x)

/-- Discrete Leibniz rule for scalar-vector products in arbitrary real vector spaces. -/
@[main_result, cite evans2010 "Section 5.8.2, Difference quotients" (relation := adapted)]
theorem dirDiffQuot_smul {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E) {h : ℝ} (hh : h ≠ 0)
    (a : E → ℝ) (b : E → F) (x : E) :
    dirDiffQuot e h (fun y ↦ a y • b y) x =
      a (x + h • e) • dirDiffQuot e h b x + dirDiffQuot e h a x • b x := by
  have _ := hh
  unfold dirDiffQuot
  simp only [smul_sub, smul_smul, smul_eq_mul, mul_sub, sub_smul]
  rw [mul_comm (a (x + h • e)) h⁻¹]
  abel

/-- **General Haar-measure discrete integration by parts**: for any additive group `E` with a
right-translation-invariant measure `μ`, `∫ (D_e^h u) v dμ = - ∫ u (D_e^{-h} v) dμ`. -/
@[main_result, cite evans2010 "Section 5.8.2, Difference quotients" (relation := adapted)]
theorem dirDiffQuot_ibp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] {μ : Measure E} [μ.IsAddRightInvariant]
    (e : E) {h : ℝ} (hh : h ≠ 0) {u v : E → ℝ}
    (h1 : Integrable (fun x ↦ u (x + h • e) * v x) μ)
    (h2 : Integrable (fun x ↦ u x * v x) μ) :
    ∫ x, dirDiffQuot e h u x * v x ∂μ = - ∫ x, u x * dirDiffQuot e (-h) v x ∂μ := by
  have htr : ∫ x, u (x + h • e) * v x ∂μ = ∫ x, u x * v (x + (-h) • e) ∂μ := by
    have hcomp := (MeasureTheory.measurePreserving_add_right μ (h • e)).integral_comp
      (MeasurableEquiv.addRight (h • e)).measurableEmbedding
      (fun y : E ↦ u y * v (y + (-h) • e))
    have heq : (fun x : E ↦ u (x + h • e) * v (x + h • e + (-h) • e)) =
        fun x ↦ u (x + h • e) * v x := funext fun x ↦ by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    change ∫ x, u (x + h • e) * v (x + h • e + (-h) • e) ∂μ = _ at hcomp
    rw [heq] at hcomp; exact hcomp
  have h2' : Integrable (fun x ↦ u x * v (x + (-h) • e)) μ := by
    have hcomp := ((MeasureTheory.measurePreserving_add_right μ ((-h) • e)).integrable_comp_emb
      (MeasurableEquiv.addRight ((-h) • e)).measurableEmbedding).mpr h1
    refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, MeasurableEquiv.coe_addRight]
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  have hlhs : (fun x ↦ dirDiffQuot e h u x * v x) =
      fun x ↦ h⁻¹ * (u (x + h • e) * v x - u x * v x) := funext fun x ↦ by
    unfold dirDiffQuot; simp only [smul_eq_mul]; ring
  have hrhs : (fun x ↦ u x * dirDiffQuot e (-h) v x) =
      fun x ↦ -h⁻¹ * (u x * v (x + (-h) • e) - u x * v x) := funext fun x ↦ by
    unfold dirDiffQuot; simp only [smul_eq_mul]; field_simp [hh]
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul,
    integral_sub h1 h2, integral_sub h2' h2, htr]
  ring

/-- **Fréchet-derivative commutation** in arbitrary real normed spaces `E, F`. -/
theorem dirDiffQuot_fderiv_comm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E) (h : ℝ) {u : E → F} (hu : ContDiff ℝ 1 u) (x : E) :
    fderiv ℝ (dirDiffQuot e h u) x = dirDiffQuot e h (fderiv ℝ u) x := by
  have hd_u1 : HasFDerivAt (fun y : E ↦ u (y + h • e)) (fderiv ℝ u (x + h • e)) x := by
    have hs : HasFDerivAt (fun y : E ↦ y + h • e) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).add_const (h • e)
    exact ((hu.differentiable (by decide) (x + h • e)).hasFDerivAt.comp x hs).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hd_u0 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by decide) x).hasFDerivAt
  have hd_dq : HasFDerivAt (dirDiffQuot e h u)
      (h⁻¹ • (fderiv ℝ u (x + h • e) - fderiv ℝ u x)) x :=
    (hd_u1.sub hd_u0).const_smul h⁻¹
  rw [hd_dq.fderiv]; rfl

private lemma dirDiffQuot_norm_rpow_le_avg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E) {h p : ℝ} (hh : h ≠ 0) (hp : 1 ≤ p)
    {u : E → F} (hu : ContDiff ℝ 1 u) (x : E) :
    ‖dirDiffQuot e h u x‖ ^ p ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x + (t * h) • e) e‖ ^ p := by
  have hp_pos : 0 < p := by linarith
  let γ : ℝ → E := fun t ↦ x + (t * h) • e
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (h • e) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s * h) h t := by
      simpa using (hasDerivAt_id t).mul_const h
    simpa [γ] using (ht.smul_const e).const_add x
  have hc_d : ∀ t : ℝ, HasDerivAt (u ∘ γ) (h • fderiv ℝ u (γ t) e) t := fun t ↦
    (((hu.differentiable (by decide) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_d t)).congr_deriv
      (by simp [map_smul])
  have hγ_c : Continuous γ :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hc_c : Continuous (fun t : ℝ ↦ fderiv ℝ u (γ t) e) :=
    (ContinuousLinearMap.apply ℝ F e).continuous.comp
      ((hu.continuous_fderiv (by decide)).comp hγ_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hc_d t) ((hc_c.const_smul h).intervalIntegrable 0 1)
  have hdq_eq : dirDiffQuot e h u x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ u (γ t) e := by
    have h1 : u (γ 1) - u (γ 0) = h • ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ u (γ t) e := by
      rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← intervalIntegral.integral_smul, hftc]
      simp [Function.comp_apply]
    unfold dirDiffQuot
    have hγ1 : γ 1 = x + h • e := by simp [γ]
    have hγ0 : γ 0 = x := by simp [γ]
    rw [← hγ1, ← hγ0, h1, inv_smul_smul₀ hh]
  have hnorm_le : ‖dirDiffQuot e h u x‖ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (γ t) e‖ := by
    rw [hdq_eq]; exact norm_integral_le_integral_norm _
  have hvol : volume (Ioc (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioc]
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol]⟩
  have hci : Integrable (fun t : ℝ ↦ ‖fderiv ℝ u (γ t) e‖) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    hc_c.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcp : Integrable (fun t : ℝ ↦ ‖fderiv ℝ u (γ t) e‖ ^ p) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hc_c.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hjensen := (convexOn_rpow hp).map_integral_le
    (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn
    isClosed_Ici (Eventually.of_forall fun _ ↦ norm_nonneg _) hci hcp
  exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le).trans hjensen

/-- **Banach-space / Haar-measure Evans §5.8.2 Theorem 3(i)**: for any real normed space `E` with
a `σ`-finite right-translation-invariant Borel measure `μ` (`SecondCountableTopology E`), any real
Banach space `F`, any direction `e : E`, any `p ≥ 1`, any `h ≠ 0`, and any `C¹` map `u : E → F`:
`∫ x, ‖D_e^h u x‖ ^ p dμ ≤ ∫ x, ‖fderiv ℝ u x e‖ ^ p dμ`. -/
@[main_result, cite evans2010 "Section 5.8.2, Theorem 3(i)" (relation := adapted)]
theorem dirDiffQuot_lp_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [μ.IsAddRightInvariant] [SigmaFinite μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E) {h p : ℝ} (hh : h ≠ 0) (hp : 1 ≤ p)
    {u : E → F} (hu : ContDiff ℝ 1 u)
    (hpd_int : Integrable (fun x : E ↦ ‖fderiv ℝ u x e‖ ^ p) μ) :
    ∫ x, ‖dirDiffQuot e h u x‖ ^ p ∂μ ≤ ∫ x, ‖fderiv ℝ u x e‖ ^ p ∂μ := by
  have hp_pos : 0 < p := by linarith
  have hpt := dirDiffQuot_norm_rpow_le_avg e hh hp hu
  let G : E → ℝ := fun y ↦ ‖fderiv ℝ u y e‖ ^ p
  let g : E → ℝ → ℝ := fun x t ↦ G (x + (t * h) • e)
  have hG_cont : Continuous G :=
    ((ContinuousLinearMap.apply ℝ F e).continuous.comp
      (hu.continuous_fderiv (by decide))).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hprod_int : Integrable (Function.uncurry g)
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hsh : Continuous (fun q : E × ℝ ↦ q.1 + (q.2 * h) • e) :=
      continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const)
    have hm : AEStronglyMeasurable (Function.uncurry g)
        (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (hG_cont.comp hsh).aestronglyMeasurable
    rw [integrable_prod_iff' hm]
    refine ⟨Eventually.of_forall fun t ↦
      ((MeasureTheory.measurePreserving_add_right μ ((t * h) • e)).integrable_comp_emb
        (MeasurableEquiv.addRight ((t * h) • e)).measurableEmbedding).mpr hpd_int, ?_⟩
    have heq : (fun t : ℝ ↦ ∫ x, ‖Function.uncurry g (x, t)‖ ∂μ) = fun _ ↦ ∫ x, G x ∂μ := by
      funext t
      have hpos : ∀ x : E, ‖Function.uncurry g (x, t)‖ = G (x + (t * h) • e) :=
        fun x ↦ Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      simp_rw [hpos]
      exact (MeasureTheory.measurePreserving_add_right μ ((t * h) • e)).integral_comp
        (MeasurableEquiv.addRight ((t * h) • e)).measurableEmbedding G
    rw [heq]
    exact integrableOn_const (C := ∫ x, G x ∂μ) (hs := by simp)
  have hlhs_int : Integrable (fun x : E ↦ ‖dirDiffQuot e h u x‖ ^ p) μ := by
    have hc_dq : Continuous (dirDiffQuot e h u) :=
      (((hu.continuous.comp (continuous_id.add continuous_const)).sub
        hu.continuous).const_smul h⁻¹)
    refine Integrable.mono' hprod_int.integral_prod_left
      (hc_dq.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact hpt x
  have hswap := integral_integral_swap (f := g) hprod_int
  have hcongr : ∫ t in Ioc (0 : ℝ) 1, ∫ x, g x t ∂μ =
      ∫ _t in Ioc (0 : ℝ) 1, ∫ x, G x ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
      (MeasureTheory.measurePreserving_add_right μ ((t * h) • e)).integral_comp
        (MeasurableEquiv.addRight ((t * h) • e)).measurableEmbedding G
  have hone : ∫ _t in Ioc (0 : ℝ) 1, ∫ x, G x ∂μ = ∫ x, G x ∂μ := by simp
  exact (integral_mono hlhs_int hprod_int.integral_prod_left hpt).trans_eq
    ((hswap.trans hcongr).trans hone)

end BanachDirDiffQuot

section CoordinateCalculus

/-- Forward unit coordinate shift `x + h • e_k` in `Fin d → ℝ`. -/
def shiftDir {d : ℕ} (k : Fin d) (h : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  x + h • Pi.single k (1 : ℝ)

/-- Forward difference quotient `D_k^h u(x) := (u(x + h e_k) - u(x)) / h`. -/
def diffQuot {d : ℕ} (k : Fin d) (h : ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (u (shiftDir k h x) - u x) / h

/-- Partial derivative `∂_j u(x) := fderiv ℝ u x (Pi.single j 1)`. -/
def pDeriv {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single j 1)

/-- Squared Euclidean gradient norm `‖∇u(x)‖₂² = ∑ j, (∂_j u(x))²`. -/
def gradNormSq {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (pDeriv j u x) ^ 2

/-- Elliptic bilinear density `⟨A(x) ξ, η⟩ = ∑ i, ∑ j, A x i j * ξ j * η i`. -/
def matBilin {d : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x ξ η : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A x i j * ξ j * η i

lemma diffQuot_eq_dirDiffQuot {d : ℕ} (k : Fin d) (h : ℝ) (u : (Fin d → ℝ) → ℝ) :
    diffQuot k h u = dirDiffQuot (Pi.single k (1 : ℝ)) h u := by
  funext x; simp [diffQuot, dirDiffQuot, shiftDir, smul_eq_mul, div_eq_inv_mul]

lemma shiftDir_zero {d : ℕ} (k : Fin d) (x : Fin d → ℝ) : shiftDir k 0 x = x := by
  unfold shiftDir; simp

lemma continuous_shiftDir {d : ℕ} (k : Fin d) (h : ℝ) : Continuous (shiftDir k h) :=
  continuous_id'.add continuous_const

lemma continuous_diffQuot {d : ℕ} (k : Fin d) (h : ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : Continuous u) : Continuous (diffQuot k h u) :=
  ((hu.comp (continuous_shiftDir k h)).sub hu).div_const h

lemma contDiff_diffQuot {d : ℕ} (k : Fin d) (h : ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (diffQuot k h u) :=
  ((hu.comp (contDiff_id.add contDiff_const)).sub hu).div_const h

lemma cont_pDeriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin d) :
    Continuous (pDeriv j f) :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
    (hf.continuous_fderiv (by decide))

lemma hasCompactSupport_diffQuot {d : ℕ} (k : Fin d) (h : ℝ) {u : (Fin d → ℝ) → ℝ}
    (hcs : HasCompactSupport u) : HasCompactSupport (diffQuot k h u) := by
  let e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) := Homeomorph.addRight (h • Pi.single k (1 : ℝ))
  have h1 : HasCompactSupport (fun x ↦ u (shiftDir k h x)) :=
    HasCompactSupport.of_support_subset_isCompact (hcs.isCompact.image e.symm.continuous)
      fun x hx ↦ ⟨e x, subset_tsupport u hx, by
        change x + h • Pi.single k (1 : ℝ) + -(h • Pi.single k (1 : ℝ)) = x; abel⟩
  exact (h1.sub hcs).comp_left (g := fun s : ℝ ↦ s / h) (by simp)

private lemma pDeriv_zero_of_notMem_tsupport {d : ℕ} (j : Fin d) {f : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hx : x ∉ tsupport f) : pDeriv j f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  change fderiv ℝ f x (Pi.single j 1) = 0
  rw [hev.fderiv_eq]; simp

private lemma hasCompactSupport_pDeriv {d : ℕ} (j : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hcs : HasCompactSupport f) : HasCompactSupport (pDeriv j f) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun _ hx ↦ by
    by_contra hnot; exact hx (pDeriv_zero_of_notMem_tsupport j hnot)

/-- Exact discrete product rule: `D_k^h (a · b)(x) = a(x + h e_k) D_k^h b(x) + D_k^h a(x) b(x)`. -/
@[main_result, cite evans2010 "Section 5.8.2, Difference quotients" (relation := adapted)]
theorem diffQuot_mul {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    (a b : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    diffQuot k h (fun y ↦ a y * b y) x =
      a (shiftDir k h x) * diffQuot k h b x + diffQuot k h a x * b x := by
  unfold diffQuot; field_simp [hh]; ring

/-- Exact discrete integration by parts on `ℝ^d`: `∫ (D_k^h u) v = - ∫ u (D_k^{-h} v)`. -/
@[main_result, cite evans2010 "Section 5.8.2, Difference quotients" (relation := adapted)]
theorem diffQuot_ibp {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {u v : (Fin d → ℝ) → ℝ}
    (h1 : Integrable (fun x ↦ u (shiftDir k h x) * v x) volume)
    (h2 : Integrable (fun x ↦ u x * v x) volume) :
    ∫ x, diffQuot k h u x * v x = - ∫ x, u x * diffQuot k (-h) v x := by
  have hL : (fun x ↦ diffQuot k h u x * v x) =
      fun x ↦ dirDiffQuot (Pi.single k (1 : ℝ)) h u x * v x :=
    funext fun x ↦ by rw [diffQuot_eq_dirDiffQuot]
  have hR : (fun x ↦ u x * diffQuot k (-h) v x) =
      fun x ↦ u x * dirDiffQuot (Pi.single k (1 : ℝ)) (-h) v x :=
    funext fun x ↦ by rw [diffQuot_eq_dirDiffQuot]
  rw [hL, hR]
  exact dirDiffQuot_ibp (E := Fin d → ℝ) (μ := (volume : Measure (Fin d → ℝ)))
    (Pi.single k (1 : ℝ)) hh h1 h2

/-- Exact commutation of partial derivatives and difference quotients for `C¹` functions. -/
theorem diffQuot_partialDeriv_comm {d : ℕ} (j k : Fin d) (h : ℝ)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (x : Fin d → ℝ) :
    pDeriv j (diffQuot k h u) x = diffQuot k h (pDeriv j u) x := by
  rw [diffQuot_eq_dirDiffQuot, diffQuot_eq_dirDiffQuot]
  change fderiv ℝ (dirDiffQuot (Pi.single k (1 : ℝ)) h u) x (Pi.single j 1) = _
  rw [dirDiffQuot_fderiv_comm (Pi.single k (1 : ℝ)) h hu x]
  simp [dirDiffQuot, pDeriv, smul_eq_mul]

/-- **Evans §5.8.2 Theorem 3(i): Uniform `L^p` difference-quotient bound** (ALL `d ≥ 1`, `p ≥ 1`,
`h ≠ 0`): `∫ x, |D_k^h u x| ^ p ≤ ∫ x, |∂_k u x| ^ p`. -/
@[main_result, cite evans2010 "Section 5.8.2, Theorem 3(i)" (relation := adapted)]
theorem diffQuot_lp_le {d : ℕ} (k : Fin d) {h p : ℝ} (hh : h ≠ 0) (hp : 1 ≤ p)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hpd_int : Integrable (fun x ↦ |pDeriv k u x| ^ p) volume) :
    ∫ x, |diffQuot k h u x| ^ p ≤ ∫ x, |pDeriv k u x| ^ p := by
  have hres := dirDiffQuot_lp_le (E := Fin d → ℝ) (F := ℝ)
    (μ := (volume : Measure (Fin d → ℝ))) (Pi.single k (1 : ℝ)) hh hp hu hpd_int
  have hL : (fun x ↦ |diffQuot k h u x| ^ p) =
      fun x ↦ ‖dirDiffQuot (Pi.single k (1 : ℝ)) h u x‖ ^ p :=
    funext fun x ↦ by rw [diffQuot_eq_dirDiffQuot, Real.norm_eq_abs]
  rw [hL]; exact hres

private lemma hasCompactSupport_gradNormSq {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hcs : HasCompactSupport f) : HasCompactSupport (gradNormSq f) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
    by_contra hn
    have hz : gradNormSq f x = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [pDeriv_zero_of_notMem_tsupport j hn]; norm_num
    exact hx hz

private lemma bilin_ibp_step {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    {u φ : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (hφ_cs : HasCompactSupport φ) :
    ∫ x, matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i (fun y ↦ -diffQuot k (-h) φ y) x) =
      ∫ x, ∑ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i φ x := by
  let v : (Fin d → ℝ) → ℝ := fun y ↦ -diffQuot k (-h) φ y
  have hv_c1 : ContDiff ℝ 1 v := (contDiff_diffQuot k (-h) hφ).neg
  have hv_cs : HasCompactSupport v := (hasCompactSupport_diffQuot k (-h) hφ_cs).neg
  have hpd_v : ∀ i x, pDeriv i v x = -diffQuot k (-h) (pDeriv i φ) x := fun i x ↦ by
    have hd := ((contDiff_diffQuot k (-h) hφ).differentiable (by decide) x).hasFDerivAt
    change fderiv ℝ (-diffQuot k (-h) φ) x (Pi.single i 1) = _
    rw [hd.neg.fderiv]
    exact congrArg Neg.neg (diffQuot_partialDeriv_comm i k (-h) hφ x)
  have hflux_int : ∀ i, Integrable (fun x ↦
      (∑ j, A x i j * pDeriv j u x) * pDeriv i v x) volume := fun i ↦
    ((continuous_finsetSum _ fun j _ ↦ (hA_cont i j).mul (cont_pDeriv hu j)).mul
      (cont_pDeriv hv_c1 i)).integrable_of_hasCompactSupport
        (hasCompactSupport_pDeriv i hv_cs).mul_left
  have hl : (fun x ↦ matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x)) =
      fun x ↦ ∑ i, (∑ j, A x i j * pDeriv j u x) * pDeriv i v x := funext fun x ↦ by
    unfold matBilin; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hl, integral_finsetSum Finset.univ fun i _ ↦ hflux_int i]
  have hterm : ∀ i : Fin d,
      ∫ x, (∑ j, A x i j * pDeriv j u x) * pDeriv i v x =
      ∫ x, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i φ x := fun i ↦ by
    have hcF : Continuous (fun y ↦ ∑ j : Fin d, A y i j * pDeriv j u y) :=
      continuous_finsetSum _ fun j _ ↦ (hA_cont i j).mul (cont_pDeriv hu j)
    have hcP := cont_pDeriv hφ i
    have hcs_p := hasCompactSupport_pDeriv i hφ_cs
    have h1_int : Integrable (fun x ↦
        (∑ j : Fin d, A (shiftDir k h x) i j * pDeriv j u (shiftDir k h x)) * pDeriv i φ x)
        volume :=
      ((hcF.comp (continuous_shiftDir k h)).mul hcP).integrable_of_hasCompactSupport
        (μ := volume) hcs_p.mul_left
    have h2_int : Integrable (fun x ↦
        (∑ j : Fin d, A x i j * pDeriv j u x) * pDeriv i φ x) volume :=
      (hcF.mul hcP).integrable_of_hasCompactSupport (μ := volume) hcs_p.mul_left
    have hsub : (fun x ↦ (∑ j, A x i j * pDeriv j u x) * pDeriv i v x) =
        fun x ↦ -((∑ j, A x i j * pDeriv j u x) * diffQuot k (-h) (pDeriv i φ) x) :=
      funext fun x ↦ by rw [hpd_v i x]; ring
    rw [hsub, integral_neg]
    exact (diffQuot_ibp k hh (u := fun y ↦ ∑ j, A y i j * pDeriv j u y) (v := pDeriv i φ)
      h1_int h2_int).symm
  simp_rw [hterm]
  refine (integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
  have hcF : Continuous (fun y ↦ ∑ j : Fin d, A y i j * pDeriv j u y) :=
    continuous_finsetSum _ fun j _ ↦ (hA_cont i j).mul (cont_pDeriv hu j)
  exact ((continuous_diffQuot k h hcF).mul (cont_pDeriv hφ i)).integrable_of_hasCompactSupport
    (μ := volume) (hasCompactSupport_pDeriv i hφ_cs).mul_left

private lemma tendsto_diffQuot_sq_sum {d : ℕ} (k : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Fin d → ℝ) :
    Tendsto (fun m : ℕ ↦ ∑ j : Fin d, (diffQuot k (((m + 1 : ℕ) : ℝ)⁻¹) (pDeriv j u) x) ^ 2)
      atTop (𝓝 (∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2)) := by
  let hseq : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  have hh_ne : ∀ m, hseq m ≠ 0 := fun m ↦ inv_ne_zero (by positivity)
  have hh_lim : Tendsto hseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hpd_c1 : ∀ j : Fin d, ContDiff ℝ 1 (pDeriv j u) := fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff).comp (hu.fderiv_right (by decide))
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hjd : HasDerivAt (fun t : ℝ ↦ pDeriv j u (shiftDir k t x))
      (pDeriv k (pDeriv j u) x) 0 := by
    have hs : HasDerivAt (fun t : ℝ ↦ shiftDir k t x) (Pi.single k (1 : ℝ)) 0 := by
      unfold shiftDir
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add x
    have hf : HasFDerivAt (pDeriv j u)
        (fderiv ℝ (pDeriv j u) (shiftDir k 0 x)) (shiftDir k 0 x) := by
      rw [shiftDir_zero k x]; exact ((hpd_c1 j).differentiable (by decide) x).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hs
    change HasDerivAt (pDeriv j u ∘ fun t : ℝ ↦ shiftDir k t x)
      (fderiv ℝ (pDeriv j u) x (Pi.single k 1)) 0
    simpa [shiftDir_zero] using hcomp
  have hlim_sub : Tendsto (fun m : ℕ ↦ diffQuot k (hseq m) (pDeriv j u) x)
      atTop (𝓝 (pDeriv k (pDeriv j u) x)) := by
    have hsl := hjd.tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
        (Eventually.of_forall hh_ne))
    exact hsl.congr fun m ↦ by
      simp [hseq, diffQuot, shiftDir_zero, div_eq_inv_mul, smul_eq_mul]
  exact hlim_sub.pow 2

private lemma diffQuot_comm_bound {d : ℕ} (k : Fin d) {h M_A : ℝ} (hh : h ≠ 0)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_lip : ∀ x ξ η : Fin d → ℝ,
      |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
        M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    (x ξ η : Fin d → ℝ) :
    |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * ξ j * η i| ≤
      M_A * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2) := by
  have heq : (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * ξ j * η i) =
      (∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i) / h := by
    unfold diffQuot; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, abs_div, div_le_iff₀ (abs_pos.mpr hh)]
  exact (hA_lip x ξ η).trans_eq (by ring)

end CoordinateCalculus

section GlobalH2Regularity

/-- **Global Variable-Coefficient Nirenberg `H²` Estimate** (`ζ ≡ 1`, ALL `d ≥ 1`, ALL `h ≠ 0`):
`∫ x, ∑ j, (D_k^h (∂_j u) x)² ≤ (2 / θ²) * (M_A² * ∫ gradNormSq u + 2 * ∫ g²)`. -/
@[main_result, cite evans2010 "Section 6.3.1, Theorem 1 (Interior H² regularity)"
  (relation := adapted)]
theorem nirenberg_h2_global_le {d : ℕ} (k : Fin d) {h θ M_A : ℝ} (hh : h ≠ 0) (hθ : 0 < θ)
    (_hMA : 0 ≤ M_A)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_lip : ∀ x ξ η : Fin d → ℝ,
      |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
        M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {u g : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u)
    (hg_cont : Continuous g) (hg_int : Integrable (fun x ↦ g x ^ 2) volume)
    (hweak : ∀ v : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) = ∫ x, g x * v x) :
    ∫ x, ∑ j : Fin d, (diffQuot k h (pDeriv j u) x) ^ 2 ≤
      (2 / θ ^ 2) * (M_A ^ 2 * (∫ x, gradNormSq u x) + 2 * (∫ x, g x ^ 2)) := by
  let w : (Fin d → ℝ) → ℝ := diffQuot k h u
  let v : (Fin d → ℝ) → ℝ := fun x ↦ -diffQuot k (-h) w x
  have hw_c1 : ContDiff ℝ 1 w := contDiff_diffQuot k h hu
  have hw_cs : HasCompactSupport w := hasCompactSupport_diffQuot k h hcs
  have hv_c1 : ContDiff ℝ 1 v := (contDiff_diffQuot k (-h) hw_c1).neg
  have hv_cs : HasCompactSupport v := (hasCompactSupport_diffQuot k (-h) hw_cs).neg
  have hbilin_ibp := bilin_ibp_step k hh hA_cont hu hw_c1 hw_cs
  have htest := hweak v hv_c1 hv_cs
  have hpw_le : ∀ x,
      (θ / 2) * gradNormSq w x ≤
        ∑ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i w x +
        (M_A ^ 2 / (2 * θ)) * gradNormSq u x := fun x ↦ by
    have hsplit : ∑ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i w x =
        matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i w x) +
        ∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i w x := by
      have h1 : ∀ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x =
          ∑ j, (A (shiftDir k h x) i j * pDeriv j w x +
            diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x) := fun i ↦ by
        have hs : diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x =
            ∑ j, diffQuot k h (fun y ↦ A y i j * pDeriv j u y) x := by
          unfold diffQuot; rw [← Finset.sum_sub_distrib, Finset.sum_div]
        rw [hs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [diffQuot_mul k hh (fun y ↦ A y i j) (pDeriv j u) x,
          ← diffQuot_partialDeriv_comm j k h hu x]
      simp_rw [h1, Finset.sum_mul, add_mul, Finset.sum_add_distrib]; rfl
    rw [hsplit]
    have hell := hA_ell (shiftDir k h x) (fun j ↦ pDeriv j w x)
    have hcomm := diffQuot_comm_bound k hh hA_lip x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i w x)
    set a := Real.sqrt (gradNormSq w x)
    set b := M_A * Real.sqrt (gradNormSq u x)
    have ha2 : a ^ 2 = gradNormSq w x := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hb2 : b ^ 2 = M_A ^ 2 * gradNormSq u x := by
      dsimp [b]; rw [mul_pow, show Real.sqrt (gradNormSq u x) ^ 2 = gradNormSq u x from
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hy : b * a ≤ (θ / 2) * a ^ 2 + b ^ 2 / (2 * θ) := by
      have hpos : 0 < 2 * θ := by linarith
      rw [show (θ / 2) * a ^ 2 + b ^ 2 / (2 * θ) = (θ ^ 2 * a ^ 2 + b ^ 2) / (2 * θ) by
        field_simp [hθ.ne'], le_div_iff₀ hpos]
      nlinarith [sq_nonneg (θ * a - b)]
    have hcomm' : |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i w x| ≤
        b * a := by
      refine hcomm.trans_eq ?_; dsimp [a, b, gradNormSq]
    rw [ha2, hb2] at hy
    have heq : M_A ^ 2 * gradNormSq u x / (2 * θ) = M_A ^ 2 / (2 * θ) * gradNormSq u x := by ring
    have hneg := neg_le_of_abs_le hcomm'
    have hell' : θ * gradNormSq w x ≤
        matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i w x) := hell
    linarith [hell', hy, heq, hneg]
  have hgv_le : ∫ x, g x * v x ≤
      (θ / 4) * (∫ x, gradNormSq w x) + (1 / θ) * (∫ x, g x ^ 2) := by
    have hv_int : Integrable (fun x ↦ v x ^ 2) volume :=
      (hv_c1.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun _ hx ↦
          subset_tsupport v fun h0 ↦ hx (by simp [h0]))
    have hpk_int : Integrable (fun x ↦ |pDeriv k w x| ^ (2 : ℝ)) volume :=
      (((cont_pDeriv hw_c1 k).abs).rpow_const fun _ ↦ Or.inr (by norm_num)
        ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (hasCompactSupport_pDeriv k hw_cs).isCompact fun _ hx ↦
              subset_tsupport (pDeriv k w) fun h0 ↦ hx (by simp [h0]))
    have h1 := diffQuot_lp_le k (h := -h) (p := 2) (neg_ne_zero.mpr hh) (by norm_num) hw_c1 hpk_int
    have he1 : (fun x ↦ |diffQuot k (-h) w x| ^ (2 : ℝ)) = fun x ↦ v x ^ 2 :=
      funext fun x ↦ by dsimp [v]; simp [sq_abs]
    have he2 : (fun x ↦ |pDeriv k w x| ^ (2 : ℝ)) = fun x ↦ (pDeriv k w x) ^ 2 :=
      funext fun x ↦ by simp [sq_abs]
    rw [he1, he2] at h1
    have hgw_int : Integrable (gradNormSq w) volume :=
      (continuous_finsetSum _ fun j _ ↦ (cont_pDeriv hw_c1 j).pow 2
        ).integrable_of_hasCompactSupport (hasCompactSupport_gradNormSq hw_cs)
    have hpk_sq_int : Integrable (fun x ↦ (pDeriv k w x) ^ 2) volume :=
      ((cont_pDeriv hw_c1 k).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_pDeriv k hw_cs).isCompact fun _ hx ↦
            subset_tsupport (pDeriv k w) fun h0 ↦ hx (by simp [h0]))
    have hv_l2 : ∫ x, v x ^ 2 ≤ ∫ x, gradNormSq w x :=
      h1.trans (integral_mono hpk_sq_int hgw_int fun x ↦
        Finset.single_le_sum (f := fun j : Fin d ↦ (pDeriv j w x) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
    have hpw_gv : ∀ x, g x * v x ≤ (θ / 4) * v x ^ 2 + (1 / θ) * g x ^ 2 := fun x ↦ by
      have hpos : 0 < 4 * θ := by linarith
      rw [show (θ / 4) * v x ^ 2 + (1 / θ) * g x ^ 2 = (θ ^ 2 * v x ^ 2 + 4 * g x ^ 2) / (4 * θ)
        by field_simp [hθ.ne'], le_div_iff₀ hpos]
      nlinarith [sq_nonneg (θ * v x - 2 * g x)]
    have hgi : Integrable (fun x ↦ g x * v x) volume :=
      (hg_cont.mul hv_c1.continuous).integrable_of_hasCompactSupport hv_cs.mul_left
    have hbd := integral_mono (f := fun x ↦ g x * v x)
      (g := fun x ↦ (θ / 4) * v x ^ 2 + (1 / θ) * g x ^ 2)
      hgi ((hv_int.const_mul (θ / 4)).add (hg_int.const_mul (1 / θ))) hpw_gv
    rw [integral_add (hv_int.const_mul _) (hg_int.const_mul _),
      integral_const_mul, integral_const_mul] at hbd
    exact hbd.trans (add_le_add
      (mul_le_mul_of_nonneg_left hv_l2 (show 0 ≤ θ / 4 by linarith)) le_rfl)
  have hgw_int : Integrable (gradNormSq w) volume :=
    (continuous_finsetSum _ fun j _ ↦ (cont_pDeriv hw_c1 j).pow 2
      ).integrable_of_hasCompactSupport (hasCompactSupport_gradNormSq hw_cs)
  have hgu_int : Integrable (gradNormSq u) volume :=
    (continuous_finsetSum _ fun j _ ↦ (cont_pDeriv hu j).pow 2
      ).integrable_of_hasCompactSupport (hasCompactSupport_gradNormSq hcs)
  have hlhs_int : Integrable (fun x ↦
      ∑ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i w x) volume :=
    (continuous_finsetSum _ fun i _ ↦
      (continuous_diffQuot k h (continuous_finsetSum _ fun j _ ↦
        (hA_cont i j).mul (cont_pDeriv hu j))).mul (cont_pDeriv hw_c1 i)
      ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hw_cs.isCompact fun _ hx ↦ by
          by_contra hn; exact hx (by simp [fun i ↦ pDeriv_zero_of_notMem_tsupport i hn]))
  have hmain := integral_mono (f := fun x ↦ (θ / 2) * gradNormSq w x)
    (g := fun x ↦ (∑ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i w x) +
      (M_A ^ 2 / (2 * θ)) * gradNormSq u x)
    (hgw_int.const_mul (θ / 2)) (hlhs_int.add (hgu_int.const_mul (M_A ^ 2 / (2 * θ)))) hpw_le
  rw [integral_const_mul, integral_add hlhs_int (hgu_int.const_mul _),
    integral_const_mul, ← hbilin_ibp, htest] at hmain
  have hfin_eq : ∫ x, ∑ j : Fin d, (diffQuot k h (pDeriv j u) x) ^ 2 = ∫ x, gradNormSq w x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [diffQuot_partialDeriv_comm j k h hu x])
  rw [hfin_eq]
  have hθ4 : (θ / 4) * (∫ x, gradNormSq w x) ≤
      (M_A ^ 2 / (2 * θ)) * (∫ x, gradNormSq u x) + (1 / θ) * (∫ x, g x ^ 2) := by linarith
  have hmul4 := mul_le_mul_of_nonneg_left hθ4 (show 0 ≤ 4 / θ by positivity)
  have hl : (4 / θ) * ((θ / 4) * (∫ x, gradNormSq w x)) = ∫ x, gradNormSq w x := by
    field_simp [hθ.ne']
  have hr : (4 / θ) * ((M_A ^ 2 / (2 * θ)) * (∫ x, gradNormSq u x) + (1 / θ) * (∫ x, g x ^ 2)) =
      (2 / θ ^ 2) * (M_A ^ 2 * (∫ x, gradNormSq u x) + 2 * (∫ x, g x ^ 2)) := by
    field_simp [hθ.ne']; ring
  linarith

/-- **Exact `h → 0` Global Nirenberg `H²` Limit Bound** (via Fatou's lemma for `C²` solutions). -/
@[main_result, cite evans2010 "Section 6.3.1, Theorem 1 (Interior H² regularity)"
  (relation := adapted)]
theorem nirenberg_h2_limit_global_le {d : ℕ} (k : Fin d) {θ M_A : ℝ} (hθ : 0 < θ) (hMA : 0 ≤ M_A)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_lip : ∀ h : ℝ, h ≠ 0 → ∀ x ξ η : Fin d → ℝ,
      |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
        M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {u g : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u)
    (hg_cont : Continuous g) (hg_int : Integrable (fun x ↦ g x ^ 2) volume)
    (hweak : ∀ v : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) = ∫ x, g x * v x) :
    ∫ x, ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2 ≤
      (2 / θ ^ 2) * (M_A ^ 2 * (∫ x, gradNormSq u x) + 2 * (∫ x, g x ^ 2)) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by decide)
  set C : ℝ := (2 / θ ^ 2) * (M_A ^ 2 * (∫ x, gradNormSq u x) + 2 * (∫ x, g x ^ 2))
  let hseq : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  have hh_ne : ∀ m, hseq m ≠ 0 := fun m ↦ inv_ne_zero (by positivity)
  have hpd_c1 : ∀ j : Fin d, ContDiff ℝ 1 (pDeriv j u) := fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff).comp (hu.fderiv_right (by decide))
  have hfatou : ∫⁻ x, ENNReal.ofReal (∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2) ≤
      ENNReal.ofReal C := by
    have hm : ∀ m, AEMeasurable (fun x ↦
        ENNReal.ofReal (∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2)) volume := fun m ↦
      (ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun j _ ↦
        (continuous_diffQuot k (hseq m) (hpd_c1 j).continuous).pow 2)).aemeasurable
    have hlim_e : ∀ x, ENNReal.ofReal (∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2) =
        liminf (fun m ↦ ENNReal.ofReal (∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2))
          atTop := fun x ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_diffQuot_sq_sum k hu x)).liminf_eq.symm
    calc ∫⁻ x, ENNReal.ofReal (∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2)
        = ∫⁻ x, liminf (fun m ↦ ENNReal.ofReal
            (∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2)) atTop :=
          lintegral_congr hlim_e
      _ ≤ liminf (fun m ↦ ∫⁻ x, ENNReal.ofReal
            (∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2)) atTop :=
          lintegral_liminf_le' hm
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun m ↦ ?_).frequently
          have hbd := nirenberg_h2_global_le k (hh_ne m) hθ hMA hA_cont hA_ell
            (hA_lip (hseq m) (hh_ne m)) hu1 hcs hg_cont hg_int hweak
          have hcs_d : HasCompactSupport (fun x ↦
              ∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2) :=
            HasCompactSupport.of_support_subset_isCompact
              (hasCompactSupport_diffQuot k (hseq m) hcs).isCompact fun _ hx ↦ by
              by_contra hn
              have hz : ∀ j : Fin d, diffQuot k (hseq m) (pDeriv j u) _ = 0 := fun j ↦ by
                rw [← diffQuot_partialDeriv_comm j k (hseq m) hu1 _]
                exact pDeriv_zero_of_notMem_tsupport j hn
              exact hx (by simp [hz])
          have hint_d : Integrable (fun x ↦
              ∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2) volume :=
            (continuous_finsetSum _ fun j _ ↦
              (continuous_diffQuot k (hseq m) (hpd_c1 j).continuous).pow 2
              ).integrable_of_hasCompactSupport hcs_d
          rw [← ofReal_integral_eq_lintegral_ofReal hint_d
            (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hbd
  have hcs_lim : HasCompactSupport (fun x ↦ ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun _ hx ↦ by
      by_contra hn
      have hz : ∀ j : Fin d, pDeriv k (pDeriv j u) _ = 0 := fun j ↦
        pDeriv_zero_of_notMem_tsupport k (f := pDeriv j u) fun hm ↦
          hn (closure_minimal (fun y hy ↦ by
            by_contra hny; exact hy (pDeriv_zero_of_notMem_tsupport j hny))
            (isClosed_tsupport u) hm)
      exact hx (by simp [hz])
  have hint_lim : Integrable (fun x ↦ ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2) volume :=
    (continuous_finsetSum _ fun j _ ↦
      (cont_pDeriv (hpd_c1 j) k).pow 2).integrable_of_hasCompactSupport hcs_lim
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg θ))
    (add_nonneg (mul_nonneg (sq_nonneg M_A)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (integral_nonneg fun _ ↦ sq_nonneg _)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lim
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hfatou

end GlobalH2Regularity

section InteriorH2Regularity

private lemma setIntegral_shift_le {d : ℕ} {S K : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (_hK : MeasurableSet K) (v : Fin d → ℝ)
    (hsub : ∀ x ∈ S, x + v ∈ K) {F : (Fin d → ℝ) → ℝ}
    (hF_nn : ∀ y, 0 ≤ F y) (hF_int : IntegrableOn F K volume) :
    ∫ x in S, F (x + v) ≤ ∫ y in K, F y := by
  have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure (Fin d → ℝ)) v
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.addRight v
  have himg_m : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  have h1 : ∫ x in S, F (x + v) = ∫ y in e '' S, F y := by
    rw [← integral_indicator hS, ← integral_indicator himg_m,
      ← hmp.integral_comp e.measurableEmbedding ((e '' S).indicator F)]
    congr 1; funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, show x + v = e x from rfl,
        Set.indicator_of_mem (Set.mem_image_of_mem e hx)]
    · have hnot : e x ∉ e '' S := by rintro ⟨y, hy, he⟩; exact hx (e.injective he ▸ hy)
      rw [Set.indicator_of_notMem hx, show x + v = e x from rfl, Set.indicator_of_notMem hnot]
  rw [h1]
  exact setIntegral_mono_set hF_int (Eventually.of_forall hF_nn)
    (Eventually.of_forall fun _ ⟨x, hx, he⟩ ↦ he ▸ hsub x hx)

private lemma setIntegral_diffQuot_sq_le {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {S K : Set (Fin d → ℝ)} (hS : MeasurableSet S) (hSc : IsCompact S) (hK : MeasurableSet K)
    (hK_sub : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, shiftDir k (t * h) x ∈ K)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hgu_int : IntegrableOn (gradNormSq u) K volume) :
    ∫ x in S, (diffQuot k h u x) ^ 2 ≤ ∫ y in K, gradNormSq u y := by
  let F : (Fin d → ℝ) → ℝ := fun y ↦ (pDeriv k u y) ^ 2
  have hF_c : Continuous F := (cont_pDeriv hu k).pow 2
  have hF_nn : ∀ y, 0 ≤ F y := fun _ ↦ sq_nonneg _
  have hF_int : IntegrableOn F K volume :=
    Integrable.mono' hgu_int hF_c.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hF_nn y)]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ (pDeriv j u y) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
  have hpt : ∀ x : Fin d → ℝ,
      (diffQuot k h u x) ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, F (x + (t * h) • Pi.single k 1) := fun x ↦ by
    have h0 := dirDiffQuot_norm_rpow_le_avg (Pi.single k (1 : ℝ)) hh (p := 2) (by norm_num) hu x
    rw [← diffQuot_eq_dirDiffQuot] at h0
    simpa [F, pDeriv, Real.norm_eq_abs, sq_abs] using h0
  let g : (Fin d → ℝ) → ℝ → ℝ := fun x t ↦ F (x + (t * h) • Pi.single k 1)
  have hprod_int : Integrable (Function.uncurry g)
      ((volume.restrict S).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hsh : Continuous (fun q : (Fin d → ℝ) × ℝ ↦ q.1 + (q.2 * h) • Pi.single k (1 : ℝ)) :=
      continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const)
    rw [Measure.prod_restrict]
    exact ((hF_c.comp hsh).continuousOn.integrableOn_compact
      (hSc.prod isCompact_Icc)).mono_set (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hw_int : IntegrableOn (fun x : Fin d → ℝ ↦ (diffQuot k h u x) ^ 2) S volume :=
    ((continuous_diffQuot k h hu.continuous).pow 2).continuousOn.integrableOn_compact hSc
  have h1 := setIntegral_mono_on hw_int hprod_int.integral_prod_left hS fun x _ ↦ hpt x
  have hswap := integral_integral_swap (f := g) hprod_int
  have h2 : ∫ t in Ioc (0 : ℝ) 1, ∫ x in S, g x t ≤ ∫ y in K, F y := by
    simpa using setIntegral_mono_on hprod_int.integral_prod_right
      (integrableOn_const (C := ∫ y in K, F y) (hs := by simp))
      measurableSet_Ioc fun t ht ↦ setIntegral_shift_le hS hK ((t * h) • Pi.single k 1)
        (fun x hx ↦ hK_sub x hx t (Ioc_subset_Icc_self ht)) hF_nn hF_int
  have h3 := setIntegral_mono_on hF_int hgu_int hK fun y _ ↦
    Finset.single_le_sum (f := fun j : Fin d ↦ (pDeriv j u y) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  exact (h1.trans_eq hswap).trans (h2.trans h3)

/-- Closed-form constant for the interior Nirenberg `H²` Caccioppoli estimate:
`C_grad(θ, Λ, M_A, M_ζ) = 3 M_A² / (2 θ) + M_A² + 6 Λ² M_ζ² / θ + M_ζ² + 2 θ M_ζ² / 3`. -/
def nirenbergInteriorConst (θ Λ M_A M_ζ : ℝ) : ℝ :=
  3 * M_A ^ 2 / (2 * θ) + M_A ^ 2 + 6 * Λ ^ 2 * M_ζ ^ 2 / θ + M_ζ ^ 2 + 2 * θ * M_ζ ^ 2 / 3

lemma nirenbergInteriorConst_nonneg {θ Λ M_A M_ζ : ℝ} (hθ : 0 < θ) :
    0 ≤ nirenbergInteriorConst θ Λ M_A M_ζ := by
  unfold nirenbergInteriorConst; positivity

set_option maxHeartbeats 400000 in
-- Kernel check of 4-term interior Caccioppoli Young absorption and cutoff IBP.
/-- **Evans §6.3.1 Theorem 1 — Interior Cutoff Variable-Coefficient Nirenberg `H²` Estimate**
(ALL `d ≥ 1`, ALL `h ≠ 0`, NO compact support assumed on `u`). -/
@[main_result, cite evans2010 "Section 6.3.1, Theorem 1 (Interior H² regularity)"
  (relation := adapted)]
theorem nirenberg_h2_interior_le {d : ℕ} (k : Fin d) {h θ Λ M_A M_ζ : ℝ}
    (hh : h ≠ 0) (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hMA : 0 ≤ M_A) (_hMζ : 0 ≤ M_ζ)
    {K : Set (Fin d → ℝ)} (hK : MeasurableSet K)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_bdd : ∀ x ξ η : Fin d → ℝ,
      |matBilin A x ξ η| ≤ Λ * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    (hA_lip : ∀ x ξ η : Fin d → ℝ,
      |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
        M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (hK_sub : ∀ x ∈ tsupport ζ, ∀ t ∈ Icc (0 : ℝ) 1, shiftDir k (t * h) x ∈ K)
    {u g : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hg_cont : Continuous g)
    (hgu_int : IntegrableOn (gradNormSq u) K volume)
    (hg_int : IntegrableOn (fun x ↦ g x ^ 2) K volume)
    (hweak : ∀ v : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) = ∫ x, g x * v x) :
    ∫ x, ζ x ^ 2 * ∑ j : Fin d, (diffQuot k h (pDeriv j u) x) ^ 2 ≤
      (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in K, gradNormSq u x) +
        (3 / θ) * (∫ x in K, g x ^ 2)) := by
  let S : Set (Fin d → ℝ) := tsupport ζ
  have hS_meas : MeasurableSet S := (isClosed_tsupport ζ).measurableSet
  have hS_comp : IsCompact S := hζ_cs.isCompact
  let w : (Fin d → ℝ) → ℝ := diffQuot k h u
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * w x
  let v : (Fin d → ℝ) → ℝ := fun x ↦ -diffQuot k (-h) φ x
  have hw_c1 : ContDiff ℝ 1 w := contDiff_diffQuot k h hu
  have hφ_c1 : ContDiff ℝ 1 φ := (hζ.pow 2).mul hw_c1
  have hts_φ : tsupport φ ⊆ S := closure_minimal
    (fun y hy ↦ by
      by_contra hnot
      exact hy (by simp [φ, image_eq_zero_of_notMem_tsupport hnot]))
    (isClosed_tsupport ζ)
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hS_comp fun _ hy ↦ hts_φ (subset_tsupport φ hy)
  have hv_c1 : ContDiff ℝ 1 v := (contDiff_diffQuot k (-h) hφ_c1).neg
  have hv_cs : HasCompactSupport v := (hasCompactSupport_diffQuot k (-h) hφ_cs).neg
  have hbilin_ibp := bilin_ibp_step k hh hA_cont hu hφ_c1 hφ_cs
  have htest := hweak v hv_c1 hv_cs
  have hS_sub_K : S ⊆ K := fun x hx ↦ by
    simpa [shiftDir_zero] using hK_sub x hx 0 ⟨le_rfl, zero_le_one⟩
  have hv_supp_K : ∀ x, x ∉ K → v x = 0 := fun x hx ↦ by
    have h1 : x ∉ S := fun hs ↦ hx (hS_sub_K hs)
    have h2 : shiftDir k (-h) x ∉ S := fun hs ↦ by
      have hm := hK_sub (shiftDir k (-h) x) hs 1 ⟨zero_le_one, le_rfl⟩
      have heq : shiftDir k (1 * h) (shiftDir k (-h) x) = x := by
        unfold shiftDir; rw [one_mul, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      rw [heq] at hm; exact hx hm
    simp [v, diffQuot, φ, image_eq_zero_of_notMem_tsupport h1,
      image_eq_zero_of_notMem_tsupport h2]
  have hpd_φ : ∀ i x, pDeriv i φ x = ζ x ^ 2 * pDeriv i w x + 2 * ζ x * pDeriv i ζ x * w x :=
    fun i x ↦ by
      have hζd := (hζ.differentiable (by decide) x).hasFDerivAt
      have hwd := (hw_c1.differentiable (by decide) x).hasFDerivAt
      have hmd := (hζd.mul hζd).mul hwd
      have hφ_eq : φ = (ζ * ζ) * w := funext fun y ↦ by dsimp [φ]; ring
      unfold pDeriv; rw [hφ_eq, hmd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
      ring
  let L_int : (Fin d → ℝ) → ℝ :=
    fun x ↦ ∑ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i φ x
  let C_u : ℝ := 3 * M_A ^ 2 / (2 * θ) + M_A ^ 2
  let C_w : ℝ := 6 * Λ ^ 2 * M_ζ ^ 2 / θ + M_ζ ^ 2
  have hpw_lhs : ∀ x,
      (2 * θ / 3) * (ζ x ^ 2 * gradNormSq w x) ≤
        L_int x + S.indicator (fun y ↦ C_u * gradNormSq u y + C_w * w y ^ 2) x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hsplit : L_int x =
          ζ x ^ 2 * matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i w x) +
          2 * ζ x * w x *
            matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i ζ x) +
          ζ x ^ 2 * (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i w x) +
          2 * ζ x * w x *
            (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i ζ x) := by
        dsimp only [L_int]; unfold matBilin
        have h1 : ∀ i, diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x =
            ∑ j, (A (shiftDir k h x) i j * pDeriv j w x +
              diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x) := fun i ↦ by
          have hs : diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x =
              ∑ j, diffQuot k h (fun y ↦ A y i j * pDeriv j u y) x := by
            unfold diffQuot; rw [← Finset.sum_sub_distrib, Finset.sum_div]
          rw [hs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [diffQuot_mul k hh (fun y ↦ A y i j) (pDeriv j u) x,
            ← diffQuot_partialDeriv_comm j k h hu x]
        have hterm : ∀ i,
            diffQuot k h (fun y ↦ ∑ j, A y i j * pDeriv j u y) x * pDeriv i φ x =
              ζ x ^ 2 * (∑ j, A (shiftDir k h x) i j * pDeriv j w x * pDeriv i w x) +
              2 * ζ x * w x * (∑ j, A (shiftDir k h x) i j * pDeriv j w x * pDeriv i ζ x) +
              ζ x ^ 2 * (∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i w x) +
              2 * ζ x * w x *
                (∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i ζ x) :=
          fun i ↦ by
            rw [h1 i, hpd_φ i x, Finset.sum_mul]
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit]
      set nw : ℝ := Real.sqrt (gradNormSq w x)
      set nu : ℝ := Real.sqrt (gradNormSq u x)
      have hnw2 : nw ^ 2 = gradNormSq w x := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hnu2 : nu ^ 2 = gradNormSq u x := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hζ2_le : ζ x ^ 2 ≤ 1 := by nlinarith [hζ_nn x, hζ_le x]
      have hT1 : θ * (ζ x ^ 2 * gradNormSq w x) ≤
          ζ x ^ 2 * matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i w x) := by
        have h0 := mul_le_mul_of_nonneg_left (hA_ell (shiftDir k h x) (fun j ↦ pDeriv j w x))
          (sq_nonneg (ζ x))
        calc θ * (ζ x ^ 2 * gradNormSq w x) = ζ x ^ 2 * (θ * gradNormSq w x) := by ring
          _ ≤ _ := h0
      have hT2 : |2 * ζ x * w x *
            matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i ζ x)| ≤
          (θ / 6) * (ζ x ^ 2 * gradNormSq w x) + (6 * Λ ^ 2 * M_ζ ^ 2 / θ) * w x ^ 2 := by
        have h1 : |matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i ζ x)| ≤
            Λ * nw * M_ζ :=
          (hA_bdd (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i ζ x)).trans
            (mul_le_mul_of_nonneg_left (hζ_grad x) (mul_nonneg hΛ (Real.sqrt_nonneg _)))
        have hstep1 : |2 * ζ x * w x *
            matBilin A (shiftDir k h x) (fun j ↦ pDeriv j w x) (fun i ↦ pDeriv i ζ x)| ≤
            2 * (ζ x * nw) * (Λ * M_ζ * |w x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hζ_nn x),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          calc 2 * ζ x * |w x| * _ ≤ 2 * ζ x * |w x| * (Λ * nw * M_ζ) :=
                mul_le_mul_of_nonneg_left h1
                  (mul_nonneg (mul_nonneg (by norm_num) (hζ_nn x)) (abs_nonneg _))
            _ = 2 * (ζ x * nw) * (Λ * M_ζ * |w x|) := by ring
        have hy : 2 * (ζ x * nw) * (Λ * M_ζ * |w x|) ≤
            (θ / 6) * (ζ x * nw) ^ 2 + (6 / θ) * (Λ * M_ζ * |w x|) ^ 2 := by
          have hpos : 0 < 6 * θ := by linarith
          have heq_f : (θ / 6) * (ζ x * nw) ^ 2 + (6 / θ) * (Λ * M_ζ * |w x|) ^ 2 =
              (θ ^ 2 * (ζ x * nw) ^ 2 + 36 * (Λ * M_ζ * |w x|) ^ 2) / (6 * θ) := by
            field_simp [hθ.ne']; ring
          rw [heq_f, le_div_iff₀ hpos]
          nlinarith [sq_nonneg (θ * (ζ x * nw) - 6 * (Λ * M_ζ * |w x|))]
        have heq_r : (θ / 6) * (ζ x * nw) ^ 2 + (6 / θ) * (Λ * M_ζ * |w x|) ^ 2 =
            (θ / 6) * (ζ x ^ 2 * gradNormSq w x) + (6 * Λ ^ 2 * M_ζ ^ 2 / θ) * w x ^ 2 := by
          rw [mul_pow, hnw2, mul_pow, mul_pow, sq_abs]; ring
        exact hstep1.trans (hy.trans_eq heq_r)
      have hT3 : |ζ x ^ 2 *
            (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i w x)| ≤
          (θ / 6) * (ζ x ^ 2 * gradNormSq w x) + (3 * M_A ^ 2 / (2 * θ)) * gradNormSq u x := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (ζ x))]
        have hstep1 : ζ x ^ 2 *
            |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i w x| ≤
            (ζ x * nw) * (M_A * ζ x * nu) := by
          calc ζ x ^ 2 * _ ≤ ζ x ^ 2 * (M_A * nu * nw) :=
                mul_le_mul_of_nonneg_left
                  (diffQuot_comm_bound k hh hA_lip x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i w x))
                  (sq_nonneg _)
            _ = (ζ x * nw) * (M_A * ζ x * nu) := by ring
        have hy : (ζ x * nw) * (M_A * ζ x * nu) ≤
            (θ / 6) * (ζ x * nw) ^ 2 + (3 / (2 * θ)) * (M_A * ζ x * nu) ^ 2 := by
          have hpos : 0 < 6 * θ := by linarith
          have heq_f : (θ / 6) * (ζ x * nw) ^ 2 + (3 / (2 * θ)) * (M_A * ζ x * nu) ^ 2 =
              (θ ^ 2 * (ζ x * nw) ^ 2 + 9 * (M_A * ζ x * nu) ^ 2) / (6 * θ) := by
            field_simp [hθ.ne']; ring
          rw [heq_f, le_div_iff₀ hpos]
          nlinarith [sq_nonneg (θ * (ζ x * nw) - 3 * (M_A * ζ x * nu))]
        have hr : (θ / 6) * (ζ x * nw) ^ 2 + (3 / (2 * θ)) * (M_A * ζ x * nu) ^ 2 ≤
            (θ / 6) * (ζ x ^ 2 * gradNormSq w x) + (3 * M_A ^ 2 / (2 * θ)) * gradNormSq u x := by
          rw [mul_pow, hnw2, mul_pow, mul_pow, hnu2]
          have hle1 : ζ x ^ 2 * gradNormSq u x ≤ gradNormSq u x :=
            mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hζ2_le
          have hcf : 0 ≤ 3 * M_A ^ 2 / (2 * θ) := div_nonneg (by positivity) (by linarith)
          have hrew : (3 / (2 * θ)) * (M_A ^ 2 * ζ x ^ 2 * gradNormSq u x) =
              (3 * M_A ^ 2 / (2 * θ)) * (ζ x ^ 2 * gradNormSq u x) := by ring
          rw [hrew]; nlinarith
        exact hstep1.trans (hy.trans hr)
      have hT4 : |2 * ζ x * w x *
            (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i ζ x)| ≤
          M_A ^ 2 * gradNormSq u x + M_ζ ^ 2 * w x ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hζ_nn x),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hc : |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i ζ x| ≤
            M_A * nu * M_ζ :=
          (diffQuot_comm_bound k hh hA_lip x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i ζ x)).trans
            (mul_le_mul_of_nonneg_left (hζ_grad x) (mul_nonneg hMA (Real.sqrt_nonneg _)))
        have hstep1 : 2 * ζ x * |w x| *
            |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * pDeriv j u x * pDeriv i ζ x| ≤
            2 * (M_A * nu) * (M_ζ * |w x|) := by
          calc 2 * ζ x * |w x| * _ ≤ 2 * 1 * |w x| * (M_A * nu * M_ζ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hζ_le x) (by norm_num)) (abs_nonneg _))
                  hc (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
            _ = 2 * (M_A * nu) * (M_ζ * |w x|) := by ring
        have hy : 2 * (M_A * nu) * (M_ζ * |w x|) ≤ (M_A * nu) ^ 2 + (M_ζ * |w x|) ^ 2 := by
          nlinarith [sq_nonneg (M_A * nu - M_ζ * |w x|)]
        exact hstep1.trans (hy.trans_eq (by rw [mul_pow, hnu2, mul_pow, sq_abs]))
      dsimp only [C_u, C_w]
      linarith [neg_le_of_abs_le hT2, neg_le_of_abs_le hT3, neg_le_of_abs_le hT4]
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hpd0 : ∀ i, pDeriv i φ x = 0 := fun i ↦ by rw [hpd_φ i x, hζ0]; ring
      dsimp only [L_int]; simp [hζ0, hpd0]
  have h_ζw_int : Integrable (fun x ↦ ζ x ^ 2 * gradNormSq w x) volume :=
    ((hζ.continuous.pow 2).mul (continuous_finsetSum _ fun j _ ↦
      (cont_pDeriv hw_c1 j).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hS_comp fun _ hx ↦ by
          by_contra hn; exact hx (by simp [image_eq_zero_of_notMem_tsupport hn]))
  have hgv_le : ∫ x, g x * v x ≤
      (θ / 6) * (∫ x, ζ x ^ 2 * gradNormSq w x) +
      (2 * θ * M_ζ ^ 2 / 3) * (∫ x in S, w x ^ 2) +
      (3 / θ) * (∫ x in K, g x ^ 2) := by
    have hv_eq_K : ∫ x, g x * v x = ∫ x in K, g x * v x := by
      rw [← integral_indicator hK]; congr 1; funext x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hv_supp_K x hx, mul_zero]
    have hv_sq_int : Integrable (fun x ↦ v x ^ 2) volume :=
      (hv_c1.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun _ hx ↦
          subset_tsupport v fun h0 ↦ hx (by simp [h0]))
    have hgv_K_int : IntegrableOn (fun x ↦ g x * v x) K volume :=
      ((hg_cont.mul hv_c1.continuous).integrable_of_hasCompactSupport hv_cs.mul_left).integrableOn
    have hK_bd : ∫ x in K, g x * v x ≤
        (θ / 12) * (∫ x, v x ^ 2) + (3 / θ) * (∫ x in K, g x ^ 2) := by
      have hrhs_int : IntegrableOn (fun x ↦ (θ / 12) * v x ^ 2 + (3 / θ) * g x ^ 2) K volume :=
        (hv_sq_int.integrableOn.const_mul (θ / 12)).add (hg_int.const_mul (3 / θ))
      have hmono := setIntegral_mono_on (f := fun x ↦ g x * v x)
        (g := fun x ↦ (θ / 12) * v x ^ 2 + (3 / θ) * g x ^ 2) hgv_K_int hrhs_int hK fun x _ ↦ by
          have hpos : 0 < 12 * θ := by linarith
          have heq_f : (θ / 12) * v x ^ 2 + (3 / θ) * g x ^ 2 =
              (θ ^ 2 * v x ^ 2 + 36 * g x ^ 2) / (12 * θ) := by field_simp [hθ.ne']; ring
          rw [heq_f, le_div_iff₀ hpos]
          nlinarith [sq_nonneg (θ * v x - 6 * g x)]
      rw [integral_add (hv_sq_int.integrableOn.const_mul _) (hg_int.const_mul _),
        integral_const_mul, integral_const_mul] at hmono
      exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hv_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
        (show 0 ≤ θ / 12 by linarith)) le_rfl)
    have hpk_φ_cs : HasCompactSupport (pDeriv k φ) := hasCompactSupport_pDeriv k hφ_cs
    have hpk_φ_int : Integrable (fun x ↦ |pDeriv k φ x| ^ (2 : ℝ)) volume :=
      (((cont_pDeriv hφ_c1 k).abs).rpow_const fun _ ↦ Or.inr (by norm_num)
        ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hpk_φ_cs.isCompact fun _ hx ↦
            subset_tsupport (pDeriv k φ) fun h0 ↦ hx (by simp [h0]))
    have hv_l2 : ∫ x, v x ^ 2 ≤ ∫ x, (pDeriv k φ x) ^ 2 := by
      have h1 := diffQuot_lp_le k (h := -h) (p := 2) (neg_ne_zero.mpr hh) (by norm_num)
        hφ_c1 hpk_φ_int
      have he1 : (fun x ↦ |diffQuot k (-h) φ x| ^ (2 : ℝ)) = fun x ↦ v x ^ 2 :=
        funext fun x ↦ by dsimp [v]; simp [sq_abs]
      have he2 : (fun x ↦ |pDeriv k φ x| ^ (2 : ℝ)) = fun x ↦ (pDeriv k φ x) ^ 2 :=
        funext fun x ↦ by simp [sq_abs]
      rwa [he1, he2] at h1
    have hφ_bd : ∫ x, (pDeriv k φ x) ^ 2 ≤
        2 * (∫ x, ζ x ^ 2 * gradNormSq w x) + 8 * M_ζ ^ 2 * (∫ x in S, w x ^ 2) := by
      have h_pk_int : Integrable (fun x ↦ (pDeriv k φ x) ^ 2) volume :=
        ((cont_pDeriv hφ_c1 k).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hpk_φ_cs.isCompact fun _ hx ↦
            subset_tsupport (pDeriv k φ) fun h0 ↦ hx (by simp [h0]))
      have h_ind_int : Integrable (S.indicator fun y ↦ 8 * M_ζ ^ 2 * w y ^ 2) volume :=
        (integrable_indicator_iff hS_meas).mpr
          (((hw_c1.continuous.pow 2).const_mul _).continuousOn.integrableOn_compact hS_comp)
      have hmono := integral_mono (f := fun x ↦ (pDeriv k φ x) ^ 2)
        (g := fun x ↦ 2 * (ζ x ^ 2 * gradNormSq w x) +
          S.indicator (fun y ↦ 8 * M_ζ ^ 2 * w y ^ 2) x)
        h_pk_int ((h_ζw_int.const_mul 2).add h_ind_int) fun x ↦ by
          dsimp only
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx, hpd_φ k x]
            have hζ2_le : ζ x ^ 2 ≤ 1 := by nlinarith [hζ_nn x, hζ_le x]
            have h1 : (ζ x ^ 2 * pDeriv k w x) ^ 2 ≤ ζ x ^ 2 * gradNormSq w x := by
              have ha : (pDeriv k w x) ^ 2 ≤ gradNormSq w x :=
                Finset.single_le_sum (f := fun j : Fin d ↦ (pDeriv j w x) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
              calc (ζ x ^ 2 * pDeriv k w x) ^ 2
                  = ζ x ^ 2 * (ζ x ^ 2 * (pDeriv k w x) ^ 2) := by ring
                _ ≤ ζ x ^ 2 * (1 * gradNormSq w x) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hζ2_le ha (sq_nonneg _) zero_le_one) (sq_nonneg _)
                _ = ζ x ^ 2 * gradNormSq w x := by ring
            have h2 : (2 * ζ x * pDeriv k ζ x * w x) ^ 2 ≤ 4 * M_ζ ^ 2 * w x ^ 2 := by
              have hns : gradNormSq ζ x ≤ M_ζ ^ 2 := by
                have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hζ_grad x) 2
                have hsr : Real.sqrt (gradNormSq ζ x) ^ 2 = gradNormSq ζ x :=
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                rwa [hsr] at hsq
              have hb : (pDeriv k ζ x) ^ 2 ≤ M_ζ ^ 2 :=
                (Finset.single_le_sum (f := fun j : Fin d ↦ (pDeriv j ζ x) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans hns
              calc (2 * ζ x * pDeriv k ζ x * w x) ^ 2
                  = 4 * ζ x ^ 2 * (pDeriv k ζ x) ^ 2 * w x ^ 2 := by ring
                _ ≤ 4 * 1 * M_ζ ^ 2 * w x ^ 2 :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul (mul_le_mul_of_nonneg_left hζ2_le (by norm_num))
                        hb (sq_nonneg _) (by norm_num)) (sq_nonneg _)
                _ = 4 * M_ζ ^ 2 * w x ^ 2 := by ring
            nlinarith [sq_nonneg (ζ x ^ 2 * pDeriv k w x - 2 * ζ x * pDeriv k ζ x * w x)]
          · rw [Set.indicator_of_notMem hx, add_zero, hpd_φ k x,
              image_eq_zero_of_notMem_tsupport hx]; simp
      rw [integral_add (h_ζw_int.const_mul 2) h_ind_int, integral_const_mul,
        integral_indicator hS_meas, integral_const_mul] at hmono
      exact hmono
    rw [hv_eq_K]
    have hmul := mul_le_mul_of_nonneg_left (hv_l2.trans hφ_bd) (show 0 ≤ θ / 12 by linarith)
    linarith
  have h_L_int : Integrable L_int volume :=
    (continuous_finsetSum _ fun i _ ↦
      (continuous_diffQuot k h (continuous_finsetSum _ fun j _ ↦
        (hA_cont i j).mul (cont_pDeriv hu j))).mul (cont_pDeriv hφ_c1 i)
      ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hS_comp fun _ hx ↦ by
          by_contra hn
          have hz : ∀ i, pDeriv i φ _ = 0 := fun i ↦
            pDeriv_zero_of_notMem_tsupport i fun hm ↦ hn (hts_φ hm)
          exact hx (by dsimp [L_int]; simp [hz]))
  have h_ind_int : Integrable
      (S.indicator fun y ↦ C_u * gradNormSq u y + C_w * w y ^ 2) volume :=
    (integrable_indicator_iff hS_meas).mpr
      ((((continuous_finsetSum _ fun j _ ↦ (cont_pDeriv hu j).pow 2).const_mul C_u).add
        ((hw_c1.continuous.pow 2).const_mul C_w)).continuousOn.integrableOn_compact hS_comp)
  have hmain := integral_mono (f := fun x ↦ (2 * θ / 3) * (ζ x ^ 2 * gradNormSq w x))
    (g := fun x ↦ L_int x + S.indicator (fun y ↦ C_u * gradNormSq u y + C_w * w y ^ 2) x)
    (h_ζw_int.const_mul (2 * θ / 3)) (h_L_int.add h_ind_int) hpw_lhs
  rw [integral_const_mul, integral_add h_L_int h_ind_int, ← hbilin_ibp, htest,
    integral_indicator hS_meas] at hmain
  have hgu_S_int : IntegrableOn (gradNormSq u) S volume :=
    (continuous_finsetSum _ fun j _ ↦ (cont_pDeriv hu j).pow 2).continuousOn.integrableOn_compact
      hS_comp
  have hw_S_int : IntegrableOn (fun y ↦ w y ^ 2) S volume :=
    (hw_c1.continuous.pow 2).continuousOn.integrableOn_compact hS_comp
  rw [integral_add (hgu_S_int.const_mul C_u) (hw_S_int.const_mul C_w),
    integral_const_mul, integral_const_mul] at hmain
  have hgu_S_le := setIntegral_mono_set hgu_int
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Eventually.of_forall hS_sub_K)
  have hw_S_le := setIntegral_diffQuot_sq_le k hh hS_meas hS_comp hK hK_sub hu hgu_int
  have hhalf : (θ / 2) * (∫ x, ζ x ^ 2 * gradNormSq w x) ≤
      nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in K, gradNormSq u x) +
      (3 / θ) * (∫ x in K, g x ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hgu_S_le (show 0 ≤ C_u by dsimp [C_u]; positivity)
    have h2 := mul_le_mul_of_nonneg_left hw_S_le
      (show 0 ≤ C_w + 2 * θ * M_ζ ^ 2 / 3 by dsimp [C_w]; positivity)
    have hconst : nirenbergInteriorConst θ Λ M_A M_ζ = C_u + (C_w + 2 * θ * M_ζ ^ 2 / 3) := by
      unfold nirenbergInteriorConst; dsimp only [C_u, C_w]; ring
    rw [hconst]; linarith
  have hfin_eq : ∫ x, ζ x ^ 2 * ∑ j : Fin d, (diffQuot k h (pDeriv j u) x) ^ 2 =
      ∫ x, ζ x ^ 2 * gradNormSq w x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      change ζ x ^ 2 * ∑ j : Fin d, (diffQuot k h (pDeriv j u) x) ^ 2 =
        ζ x ^ 2 * ∑ j : Fin d, (pDeriv j w x) ^ 2
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [diffQuot_partialDeriv_comm j k h hu x])
  rw [hfin_eq]
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 / θ by positivity)
  have hl : (2 / θ) * ((θ / 2) * (∫ x, ζ x ^ 2 * gradNormSq w x)) =
      ∫ x, ζ x ^ 2 * gradNormSq w x := by field_simp [hθ.ne']
  linarith

/-- **Evans §6.3.1 Theorem 1 — Interior `H²` Limit Estimate** (`h → 0⁺` via Fatou's lemma,
NO compact support assumed on `u`, arbitrary open `Ω`, arbitrary `V ⊆ {ζ = 1} ⊂⊂ Ω`). -/
@[main_result, cite evans2010 "Section 6.3.1, Theorem 1 (Interior H² regularity)"
  (relation := adapted)]
theorem nirenberg_h2_limit_interior_le {d : ℕ} (k : Fin d) {θ Λ M_A M_ζ : ℝ}
    (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hMA : 0 ≤ M_A) (hMζ : 0 ≤ M_ζ)
    {Ω V : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hV : MeasurableSet V)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_bdd : ∀ x ξ η : Fin d → ℝ,
      |matBilin A x ξ η| ≤ Λ * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    (hA_lip : ∀ h : ℝ, h ≠ 0 → ∀ x ξ η : Fin d → ℝ,
      |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
        M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) (hζ_one : ∀ x ∈ V, ζ x = 1)
    {u g : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hg_cont : Continuous g)
    (hgu_int : IntegrableOn (gradNormSq u) Ω volume)
    (hg_int : IntegrableOn (fun x ↦ g x ^ 2) Ω volume)
    (hweak : ∀ v : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) = ∫ x, g x * v x) :
    ∫ x in V, ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2 ≤
      (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, gradNormSq u x) +
        (3 / θ) * (∫ x in Ω, g x ^ 2)) := by
  have hmargin : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport ζ, ∀ y : Fin d → ℝ, dist y x < δ → y ∈ Ω := by
    have hcover : ∀ x : tsupport ζ, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 (2 * r) ⊆ Ω := fun x ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x.1 (hζ_sub x.2)
      exact ⟨ε / 2, half_pos hε, by rw [show 2 * (ε / 2) = ε by ring]; exact hball⟩
    choose r hr_pos hr_sub using hcover
    obtain ⟨t, ht⟩ := hζ_cs.isCompact.elim_finite_subcover
      (fun x : tsupport ζ ↦ Metric.ball x.1 (r x)) (fun _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
    by_cases hte : t.Nonempty
    · let δ : ℝ := t.inf' hte r
      refine ⟨δ, (Finset.lt_inf'_iff hte).mpr fun x _ ↦ hr_pos x, fun x hx y hy ↦ ?_⟩
      obtain ⟨z, hz_mem, hxz⟩ := mem_iUnion₂.mp (ht hx)
      exact hr_sub z (Metric.mem_ball.mpr (by
        calc dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
          _ < δ + r z := add_lt_add hy (Metric.mem_ball.mp hxz)
          _ ≤ r z + r z := add_le_add (Finset.inf'_le r hz_mem) le_rfl
          _ = 2 * r z := by ring))
    · refine ⟨1, one_pos, fun x hx _ _ ↦ ?_⟩
      obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (ht hx)
      exact absurd ⟨z, hz⟩ hte
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hmargin
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by decide)
  set C : ℝ := (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, gradNormSq u x) +
    (3 / θ) * (∫ x in Ω, g x ^ 2))
  let hseq : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  have hh_ne : ∀ m, hseq m ≠ 0 := fun m ↦ inv_ne_zero (by positivity)
  have hh_ev : ∀ᶠ m in atTop, hseq m < δ :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (gt_mem_nhds hδ_pos)
  have hpd_c1 : ∀ j : Fin d, ContDiff ℝ 1 (pDeriv j u) := fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff).comp (hu.fderiv_right (by decide))
  have hfatou : ∫⁻ x, ENNReal.ofReal
        (ζ x ^ 2 * ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2) ≤ ENNReal.ofReal C := by
    have hm : ∀ m, AEMeasurable (fun x ↦ ENNReal.ofReal
        (ζ x ^ 2 * ∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2)) volume := fun m ↦
      (ENNReal.continuous_ofReal.comp ((hζ.continuous.pow 2).mul (continuous_finsetSum _ fun j _ ↦
        (continuous_diffQuot k (hseq m) (hpd_c1 j).continuous).pow 2))).aemeasurable
    have hlim_e : ∀ x,
        ENNReal.ofReal (ζ x ^ 2 * ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2) =
        liminf (fun m ↦ ENNReal.ofReal
          (ζ x ^ 2 * ∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2)) atTop := fun x ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.mul (tendsto_diffQuot_sq_sum k hu x))).liminf_eq.symm
    calc ∫⁻ x, ENNReal.ofReal (ζ x ^ 2 * ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2)
        = ∫⁻ x, liminf (fun m ↦ ENNReal.ofReal
            (ζ x ^ 2 * ∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2)) atTop :=
          lintegral_congr hlim_e
      _ ≤ liminf (fun m ↦ ∫⁻ x, ENNReal.ofReal
            (ζ x ^ 2 * ∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2)) atTop :=
          lintegral_liminf_le' hm
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (hh_ev.mono fun m hm_lt ↦ ?_).frequently
          have hK_sub : ∀ x ∈ tsupport ζ, ∀ t ∈ Icc (0 : ℝ) 1, shiftDir k (t * hseq m) x ∈ Ω :=
            fun x hx t ht ↦ hδ_sub x hx (shiftDir k (t * hseq m) x) (by
              have hnn : 0 ≤ hseq m := inv_nonneg.mpr (by positivity)
              have hd_eq : dist (shiftDir k (t * hseq m) x) x = t * hseq m := by
                rw [dist_eq_norm, show shiftDir k (t * hseq m) x - x =
                  (t * hseq m) • Pi.single k (1 : ℝ) by unfold shiftDir; abel,
                  norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hnn),
                  Pi.norm_single, norm_one, mul_one]
              rw [hd_eq]; exact lt_of_le_of_lt (mul_le_of_le_one_left hnn ht.2) hm_lt)
          have hbd := nirenberg_h2_interior_le k (hh_ne m) hθ hΛ hMA hMζ hΩ.measurableSet
            hA_cont hA_ell hA_bdd (hA_lip (hseq m) (hh_ne m))
            hζ hζ_cs hζ_nn hζ_le hζ_grad hK_sub hu1 hg_cont hgu_int hg_int hweak
          have hint_d : Integrable (fun x ↦
              ζ x ^ 2 * ∑ j : Fin d, (diffQuot k (hseq m) (pDeriv j u) x) ^ 2) volume :=
            ((hζ.continuous.pow 2).mul (continuous_finsetSum _ fun j _ ↦
              (continuous_diffQuot k (hseq m) (hpd_c1 j).continuous).pow 2)
              ).integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact hζ_cs.isCompact fun _ hx ↦
                  subset_tsupport ζ fun h0 ↦ hx (by simp [h0]))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_d
            (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal hbd
  have hint_lim : Integrable (fun x ↦
      ζ x ^ 2 * ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2) volume :=
    ((hζ.continuous.pow 2).mul (continuous_finsetSum _ fun j _ ↦
      (cont_pDeriv (hpd_c1 j) k).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hζ_cs.isCompact fun _ hx ↦
          subset_tsupport ζ fun h0 ↦ hx (by simp [h0]))
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hθ.le)
    (add_nonneg (mul_nonneg (nirenbergInteriorConst_nonneg hθ)
      (setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hθ.le)
        (setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ sq_nonneg _)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lim
    (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at hfatou
  have hV_le : ∫ x in V, ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2 ≤
      ∫ x, ζ x ^ 2 * ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2 := by
    have heq : ∫ x in V, ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2 =
        ∫ x in V, ζ x ^ 2 * ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2 :=
      setIntegral_congr_fun hV fun x hx ↦ by rw [hζ_one x hx]; ring
    rw [heq]
    exact setIntegral_le_integral hint_lim
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact hV_le.trans ((ENNReal.ofReal_le_ofReal_iff hC_nn).mp hfatou)

/-- **Evans §6.3.1 Theorem 1 — Full Divergence-Form PDE `-div(A(x) ∇u) + c(x) u = f`**:
explicit interior `H²` regularity bound with zero-order reaction term `|c(x)| ≤ M_c`
and no compact support assumption on `u`. -/
@[main_result, cite evans2010 "Section 6.3.1, Theorem 1 (Interior H² regularity)"
  (relation := adapted)]
theorem nirenberg_h2_limit_interior_with_c_le {d : ℕ} (k : Fin d) {θ Λ M_A M_c M_ζ : ℝ}
    (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hMA : 0 ≤ M_A) (hMζ : 0 ≤ M_ζ)
    {Ω V : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hV : MeasurableSet V)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_bdd : ∀ x ξ η : Fin d → ℝ,
      |matBilin A x ξ η| ≤ Λ * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    (hA_lip : ∀ h : ℝ, h ≠ 0 → ∀ x ξ η : Fin d → ℝ,
      |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
        M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) (hζ_one : ∀ x ∈ V, ζ x = 1)
    {u c f : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (hc_cont : Continuous c) (hc_bdd : ∀ x ∈ Ω, |c x| ≤ M_c) (hf_cont : Continuous f)
    (hu_l2 : IntegrableOn (fun x ↦ u x ^ 2) Ω volume)
    (hgu_int : IntegrableOn (gradNormSq u) Ω volume)
    (hf_l2 : IntegrableOn (fun x ↦ f x ^ 2) Ω volume)
    (hweak : ∀ v : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, (matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) + c x * u x * v x) =
        ∫ x, f x * v x) :
    ∫ x in V, ∑ j : Fin d, (pDeriv k (pDeriv j u) x) ^ 2 ≤
      (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, gradNormSq u x) +
        (6 / θ) * ((∫ x in Ω, f x ^ 2) + M_c ^ 2 * (∫ x in Ω, u x ^ 2))) := by
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f x - c x * u x
  have hg_cont : Continuous g := hf_cont.sub (hc_cont.mul hu.continuous)
  have hpw_g : ∀ x ∈ Ω, g x ^ 2 ≤ 2 * f x ^ 2 + 2 * M_c ^ 2 * u x ^ 2 := fun x hx ↦ by
    have hc2 : c x ^ 2 ≤ M_c ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (c x)) (hc_bdd x hx) 2; rwa [sq_abs] at this
    calc g x ^ 2 ≤ 2 * f x ^ 2 + 2 * (c x ^ 2 * u x ^ 2) := by
          dsimp [g]; nlinarith [sq_nonneg (f x + c x * u x)]
      _ ≤ 2 * f x ^ 2 + 2 * (M_c ^ 2 * u x ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)) (by norm_num))
      _ = 2 * f x ^ 2 + 2 * M_c ^ 2 * u x ^ 2 := by ring
  have hg_int : IntegrableOn (fun x ↦ g x ^ 2) Ω volume :=
    Integrable.mono' ((hf_l2.const_mul 2).add (hu_l2.const_mul (2 * M_c ^ 2)))
      (hg_cont.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw_g x hx))
  have hweak' : ∀ v : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) = ∫ x, g x * v x := by
    intro v hv hvs
    have h1 : Integrable (fun x ↦
        matBilin A x (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x)) volume :=
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((hA_cont i j).mul (cont_pDeriv (hu.of_le (by decide)) j)).mul (cont_pDeriv hv i)
        ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hvs.isCompact fun _ hx ↦ by
            by_contra hn
            exact hx (by simp [fun i ↦ pDeriv_zero_of_notMem_tsupport i hn]))
    have h2 : Integrable (fun x ↦ c x * u x * v x) volume :=
      ((hc_cont.mul hu.continuous).mul hv.continuous).integrable_of_hasCompactSupport hvs.mul_left
    have h3 : Integrable (fun x ↦ f x * v x) volume :=
      (hf_cont.mul hv.continuous).integrable_of_hasCompactSupport hvs.mul_left
    have hw := hweak v hv hvs
    rw [integral_add h1 h2] at hw
    have hg_eq : (fun x ↦ g x * v x) = fun x ↦ f x * v x - c x * u x * v x :=
      funext fun x ↦ by dsimp [g]; ring
    rw [hg_eq, integral_sub h3 h2]; linarith
  have hbase := nirenberg_h2_limit_interior_le k hθ hΛ hMA hMζ hΩ hV hA_cont hA_ell hA_bdd hA_lip
    hζ hζ_cs hζ_nn hζ_le hζ_grad hζ_sub hζ_one hu hg_cont hgu_int hg_int hweak'
  have hrhs_int : IntegrableOn (fun x ↦ 2 * f x ^ 2 + 2 * M_c ^ 2 * u x ^ 2) Ω volume :=
    (hf_l2.const_mul 2).add (hu_l2.const_mul (2 * M_c ^ 2))
  have hgb : ∫ x in Ω, g x ^ 2 ≤ 2 * (∫ x in Ω, f x ^ 2) + 2 * M_c ^ 2 * (∫ x in Ω, u x ^ 2) := by
    have hm := setIntegral_mono_on (f := fun x ↦ g x ^ 2)
      (g := fun x ↦ 2 * f x ^ 2 + 2 * M_c ^ 2 * u x ^ 2) hg_int hrhs_int hΩ.measurableSet hpw_g
    rw [integral_add (hf_l2.const_mul 2) (hu_l2.const_mul (2 * M_c ^ 2)),
      integral_const_mul, integral_const_mul] at hm
    exact hm
  have hstep := mul_le_mul_of_nonneg_left
    (add_le_add (le_rfl : nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, gradNormSq u x) ≤ _)
      (mul_le_mul_of_nonneg_left hgb (show 0 ≤ 3 / θ by positivity)))
    (show 0 ≤ 2 / θ by positivity)
  have heq : (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, gradNormSq u x) +
      (3 / θ) * (2 * (∫ x in Ω, f x ^ 2) + 2 * M_c ^ 2 * (∫ x in Ω, u x ^ 2))) =
      (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, gradNormSq u x) +
        (6 / θ) * ((∫ x in Ω, f x ^ 2) + M_c ^ 2 * (∫ x in Ω, u x ^ 2))) := by ring
  exact hbase.trans (hstep.trans_eq heq)

end InteriorH2Regularity

end OptimizationDynamics.PDE.Elliptic.NirenbergH2Regularity
