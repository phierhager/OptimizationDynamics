/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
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
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance

/-!
# Banach-Space Difference Quotients and Nirenberg H² Regularity for Elliptic PDEs

Formalizes Evans §5.8.2 Theorem 3(i)–(ii) and §6.3.1 Theorem 1 (Brezis Theorem 9.25) at maximal
Mathlib generality:

1. **Banach-space / Haar-measure directional difference-quotient calculus (`dirDiffQuot`)**:
   - `dirDiffQuot_smul`, `dirDiffQuot_ibp`, `dirDiffQuot_fderiv_comm`, `dirDiffQuot_lp_le`.
2. **Coordinate difference-quotient specializations on `Fin d → ℝ`** (`shiftDir`, `diffQuot`,
   `pDeriv`, `gradNormSq`, `matBilin`).
3. **Classical `C²` global & interior Nirenberg `H²` regularity** (`nirenberg_h2_global_le`,
   `nirenberg_h2_limit_global_le`, `nirenberg_h2_interior_le`,
   `nirenberg_h2_limit_interior_le`, `nirenberg_h2_limit_interior_with_c_le`).
4. **Full weak `H¹_loc → H²_loc` Nirenberg regularity (Evans §5.8.2 Thm. 3 & §6.3.1 Thm. 1)**:
   - `HasWeakPartialOn`, `HasWeakPartialOn.mollify_pDeriv`, `mollify_l2_setIntegral_le`,
     `mollify_l2_tendsto`.
   - `diffQuot_l2_le_weak` (Evans §5.8.2 Thm. 3(i) for weak `H¹` functions).
   - `exists_weakPartial_of_diffQuot_l2_bound` (Evans §5.8.2 Thm. 3(ii) via `EberleinSmulian`).
   - `nirenberg_h2_weak_interior`: **no `ContDiff` on `u`, `c`, or `f`, no compact support on `u`,
     arbitrary `d ≥ 1`, arbitrary open `Ω`, localized ellipticity/boundedness/Lipschitz `A` on `Ω`,
     bounded measurable `c`, `f ∈ L²(Ω)`** — proves existence of all weak second derivatives
     `H_{j,k} ∈ L²(V)` on any measurable `V ⊆ {ζ = 1} ⊂⊂ Ω` with the explicit `H²(V)` estimate.

Background references: [evans2010] and [brezis2011].
-/

@[expose] public section

set_option linter.style.longFile 4300

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators Convolution Pointwise
open NormedSpace.IsReflexive

namespace OptimizationDynamics.PDE.Elliptic.NirenbergH2Regularity

section BanachDirDiffQuot

/-- General directional difference quotient `D_e^h u(x) := h⁻¹ • (u (x + h • e) - u x)`
for maps between arbitrary real vector spaces. -/
def dirDiffQuot {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E) (h : ℝ) (u : E → F) (x : E) : F :=
  h⁻¹ • (u (x + h • e) - u x)

/-- Discrete Leibniz rule for scalar-vector products in arbitrary real vector spaces.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
right-translation-invariant measure `μ`, `∫ (D_e^h u) v dμ = - ∫ u (D_e^{-h} v) dμ`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
`∫ x, ‖D_e^h u x‖ ^ p dμ ≤ ∫ x, ‖fderiv ℝ u x e‖ ^ p dμ`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.2, Theorem 3(i)" (relation := adapted),
  nolint unusedArguments]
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

/-- Exact discrete product rule: `D_k^h (a · b)(x) = a(x + h e_k) D_k^h b(x) + D_k^h a(x) b(x)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.2, Difference quotients" (relation := adapted)]
theorem diffQuot_mul {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    (a b : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    diffQuot k h (fun y ↦ a y * b y) x =
      a (shiftDir k h x) * diffQuot k h b x + diffQuot k h a x * b x := by
  unfold diffQuot; field_simp [hh]; ring

/-- Exact discrete integration by parts on `ℝ^d`: `∫ (D_k^h u) v = - ∫ u (D_k^{-h} v)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
`h ≠ 0`): `∫ x, |D_k^h u x| ^ p ≤ ∫ x, |∂_k u x| ^ p`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
`∫ x, ∑ j, (D_k^h (∂_j u) x)² ≤ (2 / θ²) * (M_A² * ∫ gradNormSq u + 2 * ∫ g²)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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

/-- **Exact `h → 0` Global Nirenberg `H²` Limit Bound** (via Fatou's lemma for `C²` solutions).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
(ALL `d ≥ 1`, ALL `h ≠ 0`, NO compact support assumed on `u`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
NO compact support assumed on `u`, arbitrary open `Ω`, arbitrary `V ⊆ {ζ = 1} ⊂⊂ Ω`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
and no compact support assumption on `u`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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

/-! ### Section 5: Full Weak `H¹_loc → H²_loc` Nirenberg Regularity (Evans §6.3.1 Thm. 1) -/

section WeakH2Regularity

/-- Weak `j`-th partial derivative of `u` on an open set `Ω ⊆ ℝ^d`:
`u, g ∈ L¹(Ω)` and `∫ u ∂_j φ = - ∫ g φ` for every `φ ∈ C_c¹(Ω)`. -/
def HasWeakPartialOn {d : ℕ} (Ω : Set (Fin d → ℝ)) (j : Fin d)
    (u g : (Fin d → ℝ) → ℝ) : Prop :=
  IntegrableOn u Ω volume ∧
  IntegrableOn g Ω volume ∧
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, u x * pDeriv j φ x = - ∫ x, g x * φ x

/-- Standard symmetric smooth bump on `Fin d → ℝ` with `rIn = δ / 2` and `rOut = δ`. -/
def stdBump {d : ℕ} (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Fin d → ℝ) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Mollification `η_δ ⋆ u` of `u : (Fin d → ℝ) → ℝ` by the normalized bump `(stdBump δ).normed`. -/
def mollifyFn {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (u : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  (stdBump (d := d) δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

lemma mollifyFn_apply {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    mollifyFn δ hδ u x = ∫ y, (stdBump (d := d) δ hδ).normed volume y * u (x - y) := rfl

lemma mollifyFn_contDiff {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrable u volume) : ContDiff ℝ 1 (mollifyFn δ hδ u) :=
  (stdBump (d := d) δ hδ).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (stdBump (d := d) δ hδ).contDiff_normed hu

private lemma stdBump_normed_zero_of_notMem {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {y : Fin d → ℝ}
    (hy : y ∉ Metric.closedBall (0 : Fin d → ℝ) δ) :
    (stdBump (d := d) δ hδ).normed volume y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦
    hy (by
      rw [(stdBump (d := d) δ hδ).tsupport_normed_eq (μ := volume)] at hm
      exact hm)

private lemma memLp_two_int_sq {d : ℕ} {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x ↦ f x ^ 2) μ := by
  have h := hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma memLp_two_iff_int_sq {d : ℕ} {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hfm : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ Integrable (fun x ↦ f x ^ 2) μ := by
  constructor
  · exact memLp_two_int_sq
  · intro hi
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hfm]
    have hlt : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ < ⊤ := by
      have heq : (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal) = fun x ↦ ENNReal.ofReal (f x ^ 2) :=
        funext fun x ↦ by
          rw [ENNReal.toReal_ofNat, Real.enorm_eq_ofReal_abs,
            show ENNReal.ofReal |f x| ^ (2 : ℝ) = ENNReal.ofReal |f x| ^ (2 : ℕ) from
              ENNReal.rpow_two _,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma memLp_two_of_cont_isCompact {d : ℕ} {S : Set (Fin d → ℝ)} (hS : IsCompact S)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f S) :
    MemLp f 2 (volume.restrict S) := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf
  have hm : AEStronglyMeasurable f (volume.restrict S) :=
    hf.aestronglyMeasurable hS.isClosed.measurableSet
  refine (memLp_two_iff_int_sq hm).mpr ?_
  have hdom : IntegrableOn (fun _ : Fin d → ℝ ↦ (max M 0) ^ 2) S volume :=
    integrableOn_const (hs := hS.measure_lt_top.ne)
  exact hdom.mono' (hm.pow 2) ((ae_restrict_iff' hS.isClosed.measurableSet).mpr
    (Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |f x| ≤ max M 0 :=
        (show |f x| ≤ M by simpa [Real.norm_eq_abs] using hM x hx).trans (le_max_left _ _)
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at this))

private lemma memLp_two_of_cont_cs {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) : MemLp f 2 volume := by
  have heq : f = (tsupport f).indicator f := funext fun x ↦ by
    by_cases hx : x ∈ tsupport f <;> simp [hx, image_eq_zero_of_notMem_tsupport]
  rw [heq]
  exact (memLp_indicator_iff_restrict hcs.isCompact.isClosed.measurableSet).mpr
    (memLp_two_of_cont_isCompact hcs.isCompact hf.continuousOn)

private lemma diffQuot_eq_integral_pDeriv {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Fin d → ℝ) :
    diffQuot k h φ x = ∫ t in Icc (0 : ℝ) 1, pDeriv k φ (shiftDir k (t * h) x) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ φ (shiftDir k (s * h) x))
        (h * pDeriv k φ (shiftDir k (t * h) x)) t := fun t _ ↦ by
    have h1 := (hφ.differentiable one_ne_zero (shiftDir k (t * h) x)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ shiftDir k (s * h) x) (h • Pi.single k 1) t := by
      unfold shiftDir
      simpa using (((hasDerivAt_id t).mul_const h).smul_const
        (Pi.single k (1 : ℝ))).const_add x
    have hc := h1.comp_hasDerivAt t h2
    exact hc.congr_deriv (by simp [pDeriv, map_smul, smul_eq_mul])
  have hc : Continuous (fun t : ℝ ↦ h * pDeriv k φ (shiftDir k (t * h) x)) :=
    continuous_const.mul (((cont_pDeriv hφ k).comp (by unfold shiftDir; fun_prop)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at hftc
  have h0 : shiftDir k (0 * h) x = x := by unfold shiftDir; simp
  have h1 : shiftDir k (1 * h) x = shiftDir k h x := by unfold shiftDir; simp
  rw [h0, h1] at hftc
  unfold diffQuot
  rw [← hftc]; field_simp [hh]

private lemma diffQuot_sq_le_integral_sq {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Fin d → ℝ) :
    (diffQuot k h φ x) ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, (pDeriv k φ (shiftDir k (t * h) x)) ^ 2 := by
  have heq := diffQuot_eq_integral_pDeriv k hh hφ x
  have hc : Continuous (fun t : ℝ ↦ pDeriv k φ (shiftDir k (t * h) x)) :=
    (cont_pDeriv hφ k).comp (by unfold shiftDir; fun_prop)
  have hi1 : IntegrableOn (fun t : ℝ ↦ pDeriv k φ (shiftDir k (t * h) x)) (Icc 0 1) volume :=
    hc.continuousOn.integrableOn_Icc
  have hi2 : IntegrableOn (fun t : ℝ ↦ (pDeriv k φ (shiftDir k (t * h) x)) ^ 2)
      (Icc 0 1) volume := (hc.pow 2).continuousOn.integrableOn_Icc
  set c := diffQuot k h φ x
  have hnn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (pDeriv k φ (shiftDir k (t * h) x) - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have h12 : IntegrableOn (fun t : ℝ ↦ (pDeriv k φ (shiftDir k (t * h) x)) ^ 2 -
      (2 * c) * pDeriv k φ (shiftDir k (t * h) x)) (Icc 0 1) volume :=
    hi2.sub (hi1.const_mul (2 * c))
  have h12_eq : ∫ t in Icc (0 : ℝ) 1, (pDeriv k φ (shiftDir k (t * h) x) - c) ^ 2 =
      (∫ t in Icc (0 : ℝ) 1, (pDeriv k φ (shiftDir k (t * h) x)) ^ 2) -
        (2 * c) * (∫ t in Icc (0 : ℝ) 1, pDeriv k φ (shiftDir k (t * h) x)) + c ^ 2 := by
    calc ∫ t in Icc (0 : ℝ) 1, (pDeriv k φ (shiftDir k (t * h) x) - c) ^ 2
        = ∫ t in Icc (0 : ℝ) 1, (((pDeriv k φ (shiftDir k (t * h) x)) ^ 2 -
            (2 * c) * pDeriv k φ (shiftDir k (t * h) x)) + c ^ 2) :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ t in Icc (0 : ℝ) 1, ((pDeriv k φ (shiftDir k (t * h) x)) ^ 2 -
            (2 * c) * pDeriv k φ (shiftDir k (t * h) x))) + ∫ _ in Icc (0 : ℝ) 1, c ^ 2 :=
          integral_add h12 (show IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Icc 0 1) volume from
            continuousOn_const.integrableOn_Icc)
      _ = (∫ t in Icc (0 : ℝ) 1, (pDeriv k φ (shiftDir k (t * h) x)) ^ 2) -
            (2 * c) * (∫ t in Icc (0 : ℝ) 1, pDeriv k φ (shiftDir k (t * h) x)) + c ^ 2 := by
          rw [integral_sub hi2 (hi1.const_mul (2 * c)), integral_const_mul,
            setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]; simp
  rw [h12_eq, ← heq] at hnn
  linarith

private lemma memLp_two_shift_global {d : ℕ} (v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 volume) : MemLp (fun x ↦ f (x + v)) 2 volume := by
  have hmp := MeasureTheory.measurePreserving_add_right volume v
  have hsm : AEStronglyMeasurable (fun x ↦ f (x + v)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  refine (memLp_two_iff_int_sq hsm).mpr ?_
  have hsq : Integrable (fun x ↦ f x ^ 2) volume := memLp_two_int_sq hf
  exact (hmp.integrable_comp_emb (MeasurableEquiv.addRight v).measurableEmbedding).mpr hsq

private lemma memLp_two_shift_restrict {d : ℕ} (k : Fin d) (h : ℝ) {S Ω : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (hΩ : MeasurableSet Ω) (hsub : ∀ x ∈ S, shiftDir k h x ∈ Ω)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ f (shiftDir k h x)) 2 (volume.restrict S) := by
  have hE : MemLp (Ω.indicator f) 2 volume := by
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hΩ]
    exact hf
  have hsh : MemLp (fun x ↦ Ω.indicator f (shiftDir k h x)) 2 volume :=
    memLp_two_shift_global (h • Pi.single k 1) hE
  have hres : MemLp (fun x ↦ Ω.indicator f (shiftDir k h x)) 2 (volume.restrict S) :=
    hsh.mono_measure Measure.restrict_le_self
  exact hres.ae_eq ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun x hx ↦ by
    rw [Set.indicator_of_mem (hsub x hx)]))

lemma mollifyFn_hasCompactSupport {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {u : (Fin d → ℝ) → ℝ}
    (hK : IsCompact (tsupport u)) :
    HasCompactSupport (mollifyFn δ hδ u) := by
  have hcomp_sum : IsCompact (Metric.closedBall (0 : Fin d → ℝ) δ + tsupport u) :=
    (isCompact_closedBall (0 : Fin d → ℝ) δ).add hK
  refine HasCompactSupport.of_support_subset_isCompact hcomp_sum fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [mollifyFn_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : Fin d → ℝ) δ
  · have hu0 : u (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hnot ⟨y, hy, x - y, hm, by abel⟩
    simp [hu0]
  · have hη0 : (stdBump (d := d) δ hδ).normed volume y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hy (by rw [(stdBump (d := d) δ hδ).tsupport_normed_eq (μ := volume)] at hm; exact hm)
    simp [hη0]

lemma mollifyFn_tsupport_subset {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {u : (Fin d → ℝ) → ℝ}
    {Ω : Set (Fin d → ℝ)} (hK : IsCompact (tsupport u))
    (hsub : ∀ x ∈ tsupport u, ∀ y ∈ Metric.closedBall (0 : Fin d → ℝ) δ, x + y ∈ Ω) :
    tsupport (mollifyFn δ hδ u) ⊆ Ω := by
  have hcomp_sum : IsCompact (Metric.closedBall (0 : Fin d → ℝ) δ + tsupport u) :=
    (isCompact_closedBall (0 : Fin d → ℝ) δ).add hK
  have hsup : Function.support (mollifyFn δ hδ u) ⊆
      Metric.closedBall (0 : Fin d → ℝ) δ + tsupport u := fun x hx ↦ by
    by_contra hnot
    apply hx
    rw [mollifyFn_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : Fin d → ℝ) δ
    · have hu0 : u (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hnot ⟨y, hy, x - y, hm, by abel⟩
      simp [hu0]
    · have hη0 : (stdBump (d := d) δ hδ).normed volume y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hy (by rw [(stdBump (d := d) δ hδ).tsupport_normed_eq (μ := volume)] at hm; exact hm)
      simp [hη0]
  refine (closure_minimal hsup hcomp_sum.isClosed).trans ?_
  rintro _ ⟨y, hy, z, hz, rfl⟩
  change y + z ∈ Ω; rw [add_comm]; exact hsub z hz y hy

lemma mollifyFn_congr_on {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {u v : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (h : ∀ z ∈ Metric.closedBall x δ, u z = v z) :
    mollifyFn δ hδ u x = mollifyFn δ hδ v x := by
  rw [mollifyFn_apply, mollifyFn_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : Fin d → ℝ) δ
  · have hxy : x - y ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, show x - y - x = -y by abel, norm_neg]
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    dsimp only; rw [h (x - y) hxy]
  · have hη0 : (stdBump (d := d) δ hδ).normed volume y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hy (by rw [(stdBump (d := d) δ hδ).tsupport_normed_eq (μ := volume)] at hm; exact hm)
    simp [hη0]

/-- Partial derivative commutes with mollification for weak derivatives on `Ω`
at every point `x` with `closedBall x δ ⊆ Ω`. -/
lemma HasWeakPartialOn.mollify_pDeriv {d : ℕ} {Ω : Set (Fin d → ℝ)} {j : Fin d}
    {u g : (Fin d → ℝ) → ℝ} (hweak : HasWeakPartialOn Ω j u g)
    (δ : ℝ) (hδ : 0 < δ) {x : Fin d → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hx : Metric.closedBall x δ ⊆ Ω) :
    pDeriv j (mollifyFn δ hδ u) x = mollifyFn δ hδ g x := by
  let η : (Fin d → ℝ) → ℝ := (stdBump (d := d) δ hδ).normed volume
  have hη_c1 : ContDiff ℝ 1 η := (stdBump (d := d) δ hδ).contDiff_normed
  have hη_cs : HasCompactSupport η := (stdBump (d := d) δ hδ).hasCompactSupport_normed
  have hfd := hη_cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hη_c1 hu_loc x
  have hpd : pDeriv j (mollifyFn δ hδ u) x = ∫ y, pDeriv j η y * u (x - y) := by
    change fderiv ℝ (mollifyFn δ hδ u) x (Pi.single j 1) = _
    unfold mollifyFn; rw [hfd.fderiv]
    have hcont_fd : Continuous (fderiv ℝ η) := hη_c1.continuous_fderiv one_ne_zero
    have hcs_fd : HasCompactSupport (fderiv ℝ η) := hη_cs.fderiv ℝ
    have hint_fd : Integrable (fun y ↦
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)
          (fderiv ℝ η y) (u (x - y))) volume := by
      let Kη := tsupport (fderiv ℝ η)
      have hKη : IsCompact Kη := hcs_fd.isCompact
      have hcomp := (volume.measurePreserving_sub_left x).integrableOn_comp_preimage
        (f := u) (MeasurableEquiv.subLeft x).measurableEmbedding (s := (fun y ↦ x - y) '' Kη)
      have hu_im : IntegrableOn u ((fun y ↦ x - y) '' Kη) volume :=
        hu_loc.integrableOn_isCompact (hKη.image (continuous_const.sub continuous_id))
      have hu_sub : IntegrableOn (fun y ↦ u (x - y)) Kη volume :=
        (hcomp.mpr hu_im).mono_set (subset_preimage_image _ _)
      obtain ⟨M, hM⟩ := hKη.exists_bound_of_continuousOn hcont_fd.continuousOn
      have hdom : Integrable (Kη.indicator fun y ↦ max M 0 * ‖u (x - y)‖) volume :=
        (integrable_indicator_iff hKη.isClosed.measurableSet).mpr
          (hu_sub.norm.const_mul (max M 0))
      refine hdom.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
      · have heq : (fun y ↦ (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)
            (fderiv ℝ η y) (u (x - y))) = fun y ↦ (u (x - y)) • fderiv ℝ η y :=
          funext fun y ↦ by ext v; simp [mul_comm]
        rw [heq]
        exact (hu_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
          (volume.measurePreserving_sub_left x).quasiMeasurePreserving).smul
            hcont_fd.aestronglyMeasurable
      · by_cases hy : y ∈ Kη
        · rw [Set.indicator_of_mem hy]
          have hbd : ‖fderiv ℝ η y‖ ≤ max M 0 := (hM y hy).trans (le_max_left _ _)
          have hop : ‖(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)
              (fderiv ℝ η y) (u (x - y))‖ ≤ ‖fderiv ℝ η y‖ * ‖u (x - y)‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            change ‖fderiv ℝ η y v * u (x - y)‖ ≤ _
            rw [norm_mul]
            calc ‖fderiv ℝ η y v‖ * ‖u (x - y)‖
                ≤ (‖fderiv ℝ η y‖ * ‖v‖) * ‖u (x - y)‖ :=
                  mul_le_mul_of_nonneg_right ((fderiv ℝ η y).le_opNorm v) (norm_nonneg _)
              _ = ‖fderiv ℝ η y‖ * ‖u (x - y)‖ * ‖v‖ := by ring
          exact hop.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
        · rw [Set.indicator_of_notMem hy]
          have hf0 : fderiv ℝ η y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [hf0]
    change (∫ y, (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)
      (fderiv ℝ η y) (u (x - y))) (Pi.single j 1) = _
    rw [ContinuousLinearMap.integral_apply hint_fd]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change fderiv ℝ η y (Pi.single j 1) * u (x - y) = pDeriv j η y * u (x - y)
    rfl
  let φ : (Fin d → ℝ) → ℝ := fun z ↦ η (x - z)
  have hφ_c1 : ContDiff ℝ 1 φ := hη_c1.comp (contDiff_const.sub contDiff_id)
  have hφ_ts : tsupport φ ⊆ Metric.closedBall x δ := by
    have hsup : Function.support φ ⊆ Metric.closedBall x δ := fun z hz ↦ by
      have : x - z ∈ tsupport η := subset_tsupport η hz
      rw [(stdBump (d := d) δ hδ).tsupport_normed_eq (μ := volume)] at this
      simpa [stdBump, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
    exact closure_minimal hsup Metric.isClosed_closedBall
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ)
      (subset_tsupport φ |>.trans hφ_ts)
  have hcov := (volume.measurePreserving_sub_left x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun z ↦ u z * pDeriv j φ z)
  have hpd_φ : ∀ z, pDeriv j φ z = - pDeriv j η (x - z) := fun z ↦ by
    have h1 : HasFDerivAt φ
        ((fderiv ℝ η (x - z)).comp (-ContinuousLinearMap.id ℝ (Fin d → ℝ))) z :=
      (hη_c1.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z) |>.congr_fderiv (by simp))
    change fderiv ℝ φ z (Pi.single j 1) = - fderiv ℝ η (x - z) (Pi.single j 1)
    rw [h1.fderiv]; simp
  have hcov_g := (volume.measurePreserving_sub_left x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun z ↦ g z * φ z)
  calc pDeriv j (mollifyFn δ hδ u) x
      = ∫ y, pDeriv j η y * u (x - y) := hpd
    _ = - ∫ y, u (x - y) * pDeriv j φ (x - y) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [hpd_φ (x - y), sub_sub_cancel]; ring
    _ = - ∫ z, u z * pDeriv j φ z := by rw [hcov]
    _ = ∫ z, g z * φ z := by rw [hweak.2.2 φ hφ_c1 hφ_cs (hφ_ts.trans hx), neg_neg]
    _ = ∫ y, g (x - y) * φ (x - y) := hcov_g.symm
    _ = mollifyFn δ hδ g x := by
        rw [mollifyFn_apply]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp [φ]; rw [sub_sub_cancel, mul_comm]

/-- Global `L²` contraction of mollification: `∫ (η_δ ⋆ g)² ≤ ∫ g²` for every `g ∈ L²(ℝ^d)`. -/
lemma mollifyFn_l2_le {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 volume) :
    MemLp (mollifyFn δ hδ g) 2 volume ∧
      ∫ x, (mollifyFn δ hδ g x) ^ 2 ≤ ∫ x, g x ^ 2 := by
  let η : (Fin d → ℝ) → ℝ := (stdBump (d := d) δ hδ).normed volume
  let gm : (Fin d → ℝ) → ℝ := hg.aestronglyMeasurable.mk g
  have hgm_m : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_ae : g =ᵐ[volume] gm := hg.aestronglyMeasurable.ae_eq_mk
  have hη_nn : ∀ y, 0 ≤ η y := (stdBump (d := d) δ hδ).nonneg_normed
  have hη_int : Integrable η volume := (stdBump (d := d) δ hδ).integrable_normed
  have hη_one : ∫ y, η y = 1 := (stdBump (d := d) δ hδ).integral_normed
  have hη_cont : Continuous η := (stdBump (d := d) δ hδ).continuous_normed
  have hconv_eq : ∀ x, mollifyFn δ hδ g x = mollifyFn δ hδ gm x := fun x ↦ by
    refine integral_congr_ae ?_
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
      hgm_ae] with y hy
    exact congrArg (η y * ·) hy
  have hm_prod : AEMeasurable
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ ENNReal.ofReal (η q.2 * gm (q.1 - q.2) ^ 2))
      (volume.prod volume) :=
    ((hη_cont.comp continuous_snd).measurable.mul
      ((hgm_m.comp (measurable_fst.sub measurable_snd)).pow_const 2)).ennreal_ofReal.aemeasurable
  have htonelli : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (η y * gm (x - y) ^ 2) =
      ∫⁻ z, ENNReal.ofReal (g z ^ 2) := by
    rw [lintegral_lintegral_swap hm_prod]
    calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (η y * gm (x - y) ^ 2)
        = ∫⁻ y, ENNReal.ofReal (η y) * ∫⁻ z, ENNReal.ofReal (gm z ^ 2) :=
          lintegral_congr fun y ↦ by
            have heq : (fun x ↦ ENNReal.ofReal (η y * gm (x - y) ^ 2)) =
                fun x ↦ ENNReal.ofReal (η y) * ENNReal.ofReal (gm (x - y) ^ 2) :=
              funext fun x ↦ ENNReal.ofReal_mul (hη_nn y)
            rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (gm z ^ 2)) y]
      _ = (∫⁻ y, ENNReal.ofReal (η y)) * ∫⁻ z, ENNReal.ofReal (gm z ^ 2) :=
          lintegral_mul_const _ (hη_cont.measurable.ennreal_ofReal)
      _ = ∫⁻ z, ENNReal.ofReal (gm z ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nn),
            hη_one, ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ z, ENNReal.ofReal (g z ^ 2) :=
          lintegral_congr_ae (hgm_ae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have hg_sq : Integrable (fun z ↦ g z ^ 2) volume := memLp_two_int_sq hg
  have hRHS_fin : ∫⁻ z, ENNReal.ofReal (g z ^ 2) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hslice_ae : ∀ᵐ x ∂volume, Integrable (fun y ↦ η y * gm (x - y) ^ 2) volume := by
    have hfin_ae : ∀ᵐ x ∂volume, ∫⁻ y, ENNReal.ofReal (η y * gm (x - y) ^ 2) < ⊤ :=
      ae_lt_top' hm_prod.lintegral_prod_right' (htonelli ▸ hRHS_fin.ne)
    filter_upwards [hfin_ae] with x hx
    have hsm : AEStronglyMeasurable (fun y ↦ η y * gm (x - y) ^ 2) volume :=
      (hη_cont.measurable.mul
        ((hgm_m.comp (measurable_const.sub measurable_id)).pow_const 2)).aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    change ∫⁻ y, ‖η y * gm (x - y) ^ 2‖ₑ < ⊤
    have heq : (fun y ↦ ‖η y * gm (x - y) ^ 2‖ₑ) =
        fun y ↦ ENNReal.ofReal (η y * gm (x - y) ^ 2) :=
      funext fun y ↦ Real.enorm_eq_ofReal (mul_nonneg (hη_nn y) (sq_nonneg _))
    rwa [heq]
  have hpt : ∀ᵐ x ∂volume, (mollifyFn δ hδ g x) ^ 2 ≤ ∫ y, η y * gm (x - y) ^ 2 := by
    filter_upwards [hslice_ae] with x hint
    have hint1 : Integrable (fun y ↦ η y * gm (x - y)) volume := by
      refine (hη_int.add hint).mono'
        (hη_cont.measurable.mul
          (hgm_m.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn y)]
      have h1 : |gm (x - y)| ≤ 1 + gm (x - y) ^ 2 := by
        nlinarith [sq_nonneg (|gm (x - y)| - 1), sq_abs (gm (x - y))]
      calc η y * |gm (x - y)| ≤ η y * (1 + gm (x - y) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (hη_nn y)
        _ = η y + η y * gm (x - y) ^ 2 := by ring
    set c := mollifyFn δ hδ gm x
    have hnn : 0 ≤ ∫ y, η y * (gm (x - y) - c) ^ 2 :=
      integral_nonneg fun y ↦ mul_nonneg (hη_nn y) (sq_nonneg _)
    have h12 : Integrable (fun y ↦ η y * gm (x - y) ^ 2 - (2 * c) * (η y * gm (x - y))) volume :=
      hint.sub (hint1.const_mul (2 * c))
    have heq_nn : ∫ y, η y * (gm (x - y) - c) ^ 2 =
        (∫ y, η y * gm (x - y) ^ 2) - (2 * c) * (∫ y, η y * gm (x - y)) + c ^ 2 := by
      calc ∫ y, η y * (gm (x - y) - c) ^ 2
          = ∫ y, ((η y * gm (x - y) ^ 2 - (2 * c) * (η y * gm (x - y))) + c ^ 2 * η y) :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
        _ = (∫ y, (η y * gm (x - y) ^ 2 - (2 * c) * (η y * gm (x - y)))) +
              ∫ y, c ^ 2 * η y := integral_add h12 (hη_int.const_mul (c ^ 2))
        _ = (∫ y, η y * gm (x - y) ^ 2) - (2 * c) * (∫ y, η y * gm (x - y)) + c ^ 2 := by
            rw [integral_sub hint (hint1.const_mul (2 * c)), integral_const_mul,
              integral_const_mul, hη_one, mul_one]
    rw [heq_nn] at hnn
    have hcg : ∫ y, η y * gm (x - y) = c := rfl
    rw [hcg] at hnn
    have hce : mollifyFn δ hδ g x = c := hconv_eq x
    rw [hce]; linarith
  have hm_moll : AEStronglyMeasurable (mollifyFn δ hδ g) volume :=
    (mollifyFn_contDiff δ hδ (hg.locallyIntegrable one_le_two)).continuous.aestronglyMeasurable
  have hlint_le : ∫⁻ x, ENNReal.ofReal ((mollifyFn δ hδ g x) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (g z ^ 2) := by
    refine (lintegral_mono_ae ?_).trans htonelli.le
    filter_upwards [hpt, hslice_ae] with x hx hint
    calc ENNReal.ofReal ((mollifyFn δ hδ g x) ^ 2)
        ≤ ENNReal.ofReal (∫ y, η y * gm (x - y) ^ 2) := ENNReal.ofReal_le_ofReal hx
      _ = ∫⁻ y, ENNReal.ofReal (η y * gm (x - y) ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun y ↦ mul_nonneg (hη_nn y) (sq_nonneg _))
  have hmoll_sq : Integrable (fun x ↦ (mollifyFn δ hδ g x) ^ 2) volume := by
    refine ⟨hm_moll.pow 2, ?_⟩
    change ∫⁻ x, ‖(mollifyFn δ hδ g x) ^ 2‖ₑ < ⊤
    have heq : (fun x ↦ ‖(mollifyFn δ hδ g x) ^ 2‖ₑ) =
        fun x ↦ ENNReal.ofReal ((mollifyFn δ hδ g x) ^ 2) :=
      funext fun x ↦ Real.enorm_eq_ofReal (sq_nonneg _)
    rw [heq]; exact lt_of_le_of_lt hlint_le hRHS_fin
  have hmoll_mem : MemLp (mollifyFn δ hδ g) 2 volume := (memLp_two_iff_int_sq hm_moll).mpr hmoll_sq
  refine ⟨hmoll_mem, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hmoll_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hg_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hlint_le

/-- `L²` convergence of mollification `η_{δ_m} ⋆ g → g` on `ℝ^d` as `δ_m ↓ 0`. -/
lemma mollifyFn_l2_tendsto {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 volume)
    {δ : ℕ → ℝ} (hδ_pos : ∀ m, 0 < δ m) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, (mollifyFn (δ m) (hδ_pos m) g x - g x) ^ 2) atTop (𝓝 0) := by
  have hsub_l2 : ∀ m, MemLp (fun x ↦ mollifyFn (δ m) (hδ_pos m) g x - g x) 2 volume := fun m ↦
    (mollifyFn_l2_le (δ m) (hδ_pos m) hg).1.sub hg
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  set η₀ : ℝ := Real.sqrt ε / 4
  have hη₀_pos : 0 < η₀ := by positivity
  obtain ⟨g₀, hg₀_cs, hg₀_err, hg₀_cont, hg₀_mem⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ENNReal.ofReal_ne_zero_iff.mpr hη₀_pos)
  have hg₀_sq : ∫ x, (g x - g₀ x) ^ 2 ≤ η₀ ^ 2 := by
    have hsq := MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (f := g - g₀) (μ := volume) (hg.sub hg₀_mem).aestronglyMeasurable
    have h2 : ∫⁻ x, ENNReal.ofReal ((g x - g₀ x) ^ 2) ≤ ENNReal.ofReal (η₀ ^ 2) := by
      have hp := ENNReal.rpow_le_rpow hg₀_err (by norm_num : (0 : ℝ) ≤ 2)
      rw [hsq, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
        show ENNReal.ofReal η₀ ^ (2 : ℝ) = ENNReal.ofReal (η₀ ^ 2) from by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hη₀_pos.le]] at hp
      refine (lintegral_congr fun x ↦ ?_).trans_le hp
      change ENNReal.ofReal ((g x - g₀ x) ^ 2) = ‖g x - g₀ x‖ₑ ^ (2 : ℝ)
      rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun x ↦ (g x - g₀ x) ^ 2) volume from memLp_two_int_sq (hg.sub hg₀_mem))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h2
  -- Uniform continuity of `g₀` controls `mollifyFn δ g₀ - g₀` on the 1-thickening of `tsupport g₀`.
  let K₁ : Set (Fin d → ℝ) := Metric.closedBall 0 1 + tsupport g₀
  have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : Fin d → ℝ) 1).add hg₀_cs.isCompact
  have hvol_pos : 0 < volume.real K₁ + 1 := by positivity
  set γ : ℝ := η₀ / Real.sqrt (volume.real K₁ + 1)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hg₀_cs.uniformContinuous_of_continuous hg₀_cont) γ hγ_pos
  have hev : ∀ᶠ m in atTop, δ m < min r₀ 1 :=
    hδ_lim.eventually (gt_mem_nhds (lt_min hr₀_pos zero_lt_one))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hdm_lt : δ m < min r₀ 1 := hN m hm
  have hdm_r₀ : δ m < r₀ := lt_of_lt_of_le hdm_lt (min_le_left _ _)
  have hdm_1 : δ m < 1 := lt_of_lt_of_le hdm_lt (min_le_right _ _)
  have hlin : ∀ x, mollifyFn (δ m) (hδ_pos m) g x - g x =
      mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x +
      (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) + (g₀ x - g x) := by
    intro x
    have hi1 : Integrable (fun y ↦ (stdBump (d := d) (δ m) (hδ_pos m)).normed volume y *
        g (x - y)) volume := by
      let η := (stdBump (d := d) (δ m) (hδ_pos m)).normed volume
      have hK :=
        ((stdBump (d := d) (δ m) (hδ_pos m)).hasCompactSupport_normed (μ := volume)).isCompact
      have hg_sub : IntegrableOn (fun y ↦ g (x - y)) (tsupport η) volume := by
        have hcomp := (volume.measurePreserving_sub_left x).integrableOn_comp_preimage
          (f := g) (MeasurableEquiv.subLeft x).measurableEmbedding
          (s := (fun y ↦ x - y) '' tsupport η)
        have hgi : IntegrableOn g ((fun y ↦ x - y) '' tsupport η) volume :=
          (hg.locallyIntegrable one_le_two).integrableOn_isCompact
            (hK.image (continuous_const.sub continuous_id))
        exact (hcomp.mpr hgi).mono_set (subset_preimage_image _ _)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (stdBump (d := d) (δ m) (hδ_pos m)).continuous_normed.continuousOn
      refine ((integrable_indicator_iff hK.isClosed.measurableSet).mpr
        (hg_sub.norm.const_mul (max M 0))).mono'
        ((stdBump (d := d) (δ m) (hδ_pos m)).continuous_normed.aestronglyMeasurable.mul
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            (volume.measurePreserving_sub_left x).quasiMeasurePreserving))
        (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport η
      · rw [Set.indicator_of_mem hy, norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
      rw [Set.indicator_of_notMem hy]
      change ‖η y * g (x - y)‖ ≤ 0
      rw [image_eq_zero_of_notMem_tsupport hy]; simp
    have hi2 : Integrable (fun y ↦ (stdBump (d := d) (δ m) (hδ_pos m)).normed volume y *
        g₀ (x - y)) volume := by
      let η := (stdBump (d := d) (δ m) (hδ_pos m)).normed volume
      exact ((stdBump (d := d) (δ m) (hδ_pos m)).continuous_normed.mul
        (hg₀_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          ((stdBump (d := d) (δ m) (hδ_pos m)).hasCompactSupport_normed.mul_right)
    have hsub_eq : mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x =
        mollifyFn (δ m) (hδ_pos m) g x - mollifyFn (δ m) (hδ_pos m) g₀ x := by
      rw [mollifyFn_apply, mollifyFn_apply, mollifyFn_apply, ← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [hsub_eq]; ring
  have h1_le : ∫ x, (mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x) ^ 2 ≤ η₀ ^ 2 :=
    (mollifyFn_l2_le (δ m) (hδ_pos m) (hg.sub hg₀_mem)).2.trans hg₀_sq
  have h3_le : ∫ x, (g₀ x - g x) ^ 2 ≤ η₀ ^ 2 := by
    have : (fun x ↦ (g₀ x - g x) ^ 2) = fun x ↦ (g x - g₀ x) ^ 2 := funext fun x ↦ by ring
    rwa [this]
  have h2_le : ∫ x, (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2 ≤ η₀ ^ 2 := by
    have hpt : ∀ x, (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2 ≤
        K₁.indicator (fun _ ↦ γ ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ K₁
      · rw [Set.indicator_of_mem hx]
        let η := (stdBump (d := d) (δ m) (hδ_pos m)).normed volume
        have hη_nn : ∀ y, 0 ≤ η y := (stdBump (d := d) (δ m) (hδ_pos m)).nonneg_normed
        have hη_int : Integrable η volume := (stdBump (d := d) (δ m) (hδ_pos m)).integrable_normed
        have hη_one : ∫ y, η y = 1 := (stdBump (d := d) (δ m) (hδ_pos m)).integral_normed
        have heq_sub : mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x =
            ∫ y, η y * (g₀ (x - y) - g₀ x) := by
          have hi : Integrable (fun y ↦ η y * g₀ (x - y)) volume :=
            ((stdBump (d := d) (δ m) (hδ_pos m)).continuous_normed.mul
              (hg₀_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
                ((stdBump (d := d) (δ m) (hδ_pos m)).hasCompactSupport_normed.mul_right)
          rw [mollifyFn_apply]
          conv_lhs =>
            rw [← show ∫ y, η y * g₀ x = g₀ x by rw [integral_mul_const, hη_one, one_mul]]
          rw [← integral_sub hi (hη_int.mul_const _)]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
        have habs : |mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x| ≤ γ := by
          rw [heq_sub]
          calc |∫ y, η y * (g₀ (x - y) - g₀ x)|
              ≤ ∫ y, |η y * (g₀ (x - y) - g₀ x)| := abs_integral_le_integral_abs
            _ ≤ ∫ y, η y * γ := by
                refine integral_mono ?_ (hη_int.mul_const γ) fun y ↦ ?_
                · exact ((stdBump (d := d) (δ m) (hδ_pos m)).continuous_normed.mul
                    ((hg₀_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)
                    |>.abs).integrable_of_hasCompactSupport
                      (((stdBump (d := d) (δ m) (hδ_pos m)).hasCompactSupport_normed.mul_right).abs)
                · rw [abs_mul, abs_of_nonneg (hη_nn y)]
                  by_cases hy : y ∈ Metric.ball (0 : Fin d → ℝ) (δ m)
                  · refine mul_le_mul_of_nonneg_left ?_ (hη_nn y)
                    have hd : dist (x - y) x < r₀ := by
                      rw [dist_eq_norm, show x - y - x = -y by abel, norm_neg]
                      exact lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hy) hdm_r₀
                    exact (by simpa [Real.dist_eq] using (hr₀_uc hd).le)
                  · have hη0 : η y = 0 := by
                      by_contra hne
                      have hmem : y ∈ Function.support η := hne
                      rw [(stdBump (d := d) (δ m) (hδ_pos m)).support_normed_eq
                        (μ := volume)] at hmem
                      exact hy hmem
                    simp [hη0]
            _ = γ := by rw [integral_mul_const, hη_one, one_mul]
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs] at this
      · rw [Set.indicator_of_notMem hx]
        have hg₀_x : g₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx ⟨0, Metric.mem_closedBall_self zero_le_one, x, hm, by abel⟩
        have hmoll_x : mollifyFn (δ m) (hδ_pos m) g₀ x = 0 := by
          rw [mollifyFn_apply]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ Metric.closedBall (0 : Fin d → ℝ) (δ m)
          · have h1 : y ∈ Metric.closedBall (0 : Fin d → ℝ) 1 :=
              Metric.closedBall_subset_closedBall hdm_1.le hy
            have hg0y : g₀ (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
              hx ⟨y, h1, x - y, hm, by abel⟩
            simp [hg0y]
          · have hη0 : (stdBump (d := d) (δ m) (hδ_pos m)).normed volume y = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦
                hy (by rw [(stdBump (d := d) (δ m) (hδ_pos m)).tsupport_normed_eq
                  (μ := volume)] at hm; exact hm)
            simp [hη0]
        simp [hg₀_x, hmoll_x]
    have hint_rhs : Integrable (K₁.indicator fun _ ↦ γ ^ 2) volume :=
      (integrable_indicator_iff hK₁.isClosed.measurableSet).mpr
        (integrableOn_const (hs := hK₁.measure_lt_top.ne))
    have hm := integral_mono
      (memLp_two_int_sq ((mollifyFn_l2_le (δ m) (hδ_pos m) hg₀_mem).1.sub hg₀_mem))
      hint_rhs hpt
    rw [integral_indicator hK₁.isClosed.measurableSet, setIntegral_const, smul_eq_mul] at hm
    calc ∫ x, (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2
        ≤ volume.real K₁ * γ ^ 2 := hm
      _ ≤ (volume.real K₁ + 1) * γ ^ 2 := by nlinarith [sq_nonneg γ]
      _ = η₀ ^ 2 := by
          dsimp [γ]; rw [div_pow, Real.sq_sqrt hvol_pos.le, mul_div_cancel₀ _ hvol_pos.ne']
  have htri : ∫ x, (mollifyFn (δ m) (hδ_pos m) g x - g x) ^ 2 ≤
      3 * (∫ x, (mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x) ^ 2) +
      3 * (∫ x, (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2) +
      3 * (∫ x, (g₀ x - g x) ^ 2) := by
    have hi1 := (memLp_two_int_sq (mollifyFn_l2_le (δ m) (hδ_pos m) (hg.sub hg₀_mem)).1)
    have hi2 := (memLp_two_int_sq ((mollifyFn_l2_le (δ m) (hδ_pos m) hg₀_mem).1.sub hg₀_mem))
    have hi3 := (memLp_two_int_sq (hg₀_mem.sub hg))
    have hm := integral_mono (memLp_two_int_sq (hsub_l2 m))
      (((hi1.const_mul 3).add (hi2.const_mul 3)).add (hi3.const_mul 3)) fun x ↦ by
      rw [hlin x]
      change (mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x +
          (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) + (g₀ x - g x)) ^ 2 ≤
        3 * mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x ^ 2 +
          3 * (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2 + 3 * (g₀ x - g x) ^ 2
      nlinarith [sq_nonneg (mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x -
          (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x)),
        sq_nonneg (mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x - (g₀ x - g x)),
        sq_nonneg ((mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) - (g₀ x - g x))]
    have h12 : Integrable (fun x ↦
        3 * mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x ^ 2 +
        3 * (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2) volume :=
      (hi1.const_mul 3).add (hi2.const_mul 3)
    calc ∫ x, (mollifyFn (δ m) (hδ_pos m) g x - g x) ^ 2
        ≤ ∫ x, ((3 * mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x ^ 2 +
            3 * (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2) + 3 * (g₀ x - g x) ^ 2) := hm
      _ = (∫ x, (3 * mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x ^ 2 +
            3 * (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2)) +
            ∫ x, 3 * (g₀ x - g x) ^ 2 := integral_add h12 (hi3.const_mul 3)
      _ = 3 * (∫ x, mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x ^ 2) +
            3 * (∫ x, (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2) +
            3 * (∫ x, (g₀ x - g x) ^ 2) := by
          have h12_eq := integral_add (μ := volume)
            (f := fun x ↦ 3 * mollifyFn (δ m) (hδ_pos m) (fun z ↦ g z - g₀ z) x ^ 2)
            (g := fun x ↦ 3 * (mollifyFn (δ m) (hδ_pos m) g₀ x - g₀ x) ^ 2)
            (hi1.const_mul 3) (hi2.const_mul 3)
          rw [h12_eq, integral_const_mul, integral_const_mul, integral_const_mul]
  have hη₀_sq : 9 * η₀ ^ 2 < ε := by
    dsimp [η₀]; rw [div_pow, Real.sq_sqrt hε.le]; norm_num; linarith
  have hswap : ∫ x, (g₀ x - g x) ^ 2 = ∫ x, (g x - g₀ x) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith [htri, hswap, hη₀_sq]

/-- **Evans §5.8.2 Theorem 3(i) for Weak `H¹` Functions**:
if `u` has weak `k`-th partial derivative `g` on an open set `Ω` with `u, g ∈ L²(Ω)`,
then for every compact `K ⊂ Ω` and `h ≠ 0` such that the segment `K + [0, h] e_k ⊆ Ω`,
`∫_K (D_k^h u)² ≤ ∫_Ω g²`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.2, Theorem 3(i)" (relation := adapted)]
theorem diffQuot_l2_le_weak {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {Ω K : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hK_sub : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, shiftDir k (t * h) x ∈ Ω)
    {u g : (Fin d → ℝ) → ℝ} (hweak : HasWeakPartialOn Ω k u g)
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ (diffQuot k h u x) ^ 2) K volume ∧
      ∫ x in K, (diffQuot k h u x) ^ 2 ≤ ∫ y in Ω, g y ^ 2 := by
  let S_seg : Set (Fin d → ℝ) := (fun p : (Fin d → ℝ) × ℝ ↦ shiftDir k (p.2 * h) p.1) ''
    (K ×ˢ Icc (0 : ℝ) 1)
  have hS_comp : IsCompact S_seg :=
    (hK.prod isCompact_Icc).image (by unfold shiftDir; fun_prop)
  have hS_sub : S_seg ⊆ Ω := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact hK_sub x hx t ht
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hS_comp.exists_thickening_subset_open hΩ hS_sub
  let uE : (Fin d → ℝ) → ℝ := Ω.indicator u
  let gE : (Fin d → ℝ) → ℝ := Ω.indicator g
  have huE_mem : MemLp uE 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hu
  have hgE_mem : MemLp gE 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hg
  have hweak_E : HasWeakPartialOn Ω k uE gE :=
    ⟨(integrable_indicator_iff hΩ.measurableSet).mpr hweak.1 |>.integrableOn,
     (integrable_indicator_iff hΩ.measurableSet).mpr hweak.2.1 |>.integrableOn,
     fun φ hφ hφcs hφsub ↦ by
       rw [show (fun x ↦ uE x * pDeriv k φ x) = fun x ↦ u x * pDeriv k φ x from funext fun x ↦ by
           by_cases hx : x ∈ Ω
           · simp [uE, hx]
           · have h0 : pDeriv k φ x = 0 := pDeriv_zero_of_notMem_tsupport k fun hm ↦ hx (hφsub hm)
             simp [uE, hx, h0],
           show (fun x ↦ gE x * φ x) = fun x ↦ g x * φ x from funext fun x ↦ by
           by_cases hx : x ∈ Ω
           · simp [gE, hx]
           · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφsub hm)
             simp [gE, hx, h0]]
       exact hweak.2.2 φ hφ hφcs hφsub⟩
  let δ : ℕ → ℝ := fun m ↦ (δ₀ / 2) * ((m : ℝ) + 1)⁻¹
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hδ_lt : ∀ m, δ m < δ₀ := fun m ↦ by
    dsimp [δ]
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        |>.congr fun m ↦ by simp
    simpa [δ] using ht.const_mul (δ₀ / 2)
  have hK_dq_mem : MemLp (diffQuot k h u) 2 (volume.restrict K) := by
    have h1 : MemLp u 2 (volume.restrict K) :=
      hu.mono_measure (Measure.restrict_mono (fun x hx ↦ by
        simpa [shiftDir] using hK_sub x hx 0 ⟨le_rfl, zero_le_one⟩) le_rfl)
    have h2 : MemLp (fun x ↦ u (shiftDir k h x)) 2 (volume.restrict K) :=
      memLp_two_shift_restrict k h hK.isClosed.measurableSet hΩ.measurableSet
        (fun x hx ↦ by simpa using hK_sub x hx 1 ⟨zero_le_one, le_rfl⟩) hu
    have heq : diffQuot k h u = fun x ↦ h⁻¹ * (u (shiftDir k h x) - u x) :=
      funext fun x ↦ by simp [diffQuot, div_eq_inv_mul]
    rw [heq]; exact (h2.sub h1).const_mul h⁻¹
  refine ⟨(memLp_two_int_sq hK_dq_mem), ?_⟩
  -- For each `m`, smooth `u_m` satisfies `∫_K (D_k^h u_m)² ≤ ∫_Ω g²`.
  have hbd_m : ∀ m : ℕ, ∫ x in K, (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE) x) ^ 2 ≤
      ∫ y in Ω, g y ^ 2 := fun m ↦ by
    let um := mollifyFn (δ m) (hδ_pos m) uE
    have hum_c1 : ContDiff ℝ 1 um :=
      mollifyFn_contDiff (δ m) (hδ_pos m) (huE_mem.locallyIntegrable one_le_two)
    have hpt_m : ∀ x ∈ K, (diffQuot k h um x) ^ 2 ≤
        ∫ t in Icc (0 : ℝ) 1, (mollifyFn (δ m) (hδ_pos m) gE (shiftDir k (t * h) x)) ^ 2 := by
      intro x hx
      have hftc := diffQuot_eq_integral_pDeriv k hh hum_c1 x
      have hpd_eq : ∀ t ∈ Icc (0 : ℝ) 1,
          pDeriv k um (shiftDir k (t * h) x) =
            mollifyFn (δ m) (hδ_pos m) gE (shiftDir k (t * h) x) := fun t ht ↦ by
        refine hweak_E.mollify_pDeriv (δ m) (hδ_pos m) (huE_mem.locallyIntegrable one_le_two) ?_
        intro z hz
        exact hδ₀_sub (Metric.mem_thickening_iff.mpr
          ⟨shiftDir k (t * h) x, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩,
            lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hz) (hδ_lt m)⟩)
      have hj := diffQuot_sq_le_integral_sq k hh hum_c1 x
      refine hj.trans_eq ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      conv_rhs => rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [hpd_eq t ht]
    have hgm_c : Continuous (mollifyFn (δ m) (hδ_pos m) gE) :=
      (mollifyFn_contDiff (δ m) (hδ_pos m) (hgE_mem.locallyIntegrable one_le_two)).continuous
    have hlhs_i : IntegrableOn (fun x ↦ (diffQuot k h um x) ^ 2) K volume :=
      ((continuous_diffQuot k h hum_c1.continuous).pow 2).continuousOn.integrableOn_compact hK
    have hrhs_i : Integrable (fun p : (Fin d → ℝ) × ℝ ↦
        (mollifyFn (δ m) (hδ_pos m) gE (shiftDir k (p.2 * h) p.1)) ^ 2)
        ((volume.restrict K).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      have hsc : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ shiftDir k (p.2 * h) p.1) := by
        unfold shiftDir; fun_prop
      have hi : IntegrableOn (fun p : (Fin d → ℝ) × ℝ ↦
          (mollifyFn (δ m) (hδ_pos m) gE (shiftDir k (p.2 * h) p.1)) ^ 2)
          (K ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
        ContinuousOn.integrableOn_compact (μ := volume.prod volume) (hK.prod isCompact_Icc)
          ((hgm_c.comp hsc).pow 2).continuousOn
      exact (Measure.prod_restrict (μ := volume) (ν := volume) K (Icc (0 : ℝ) 1)) ▸ hi
    calc ∫ x in K, (diffQuot k h um x) ^ 2
        ≤ ∫ x in K, ∫ t in Icc (0 : ℝ) 1,
            (mollifyFn (δ m) (hδ_pos m) gE (shiftDir k (t * h) x)) ^ 2 :=
          setIntegral_mono_on hlhs_i hrhs_i.integral_prod_left hK.isClosed.measurableSet hpt_m
      _ = ∫ t in Icc (0 : ℝ) 1, ∫ x in K,
            (mollifyFn (δ m) (hδ_pos m) gE (shiftDir k (t * h) x)) ^ 2 :=
          MeasureTheory.integral_integral_swap hrhs_i
      _ ≤ ∫ _ in Icc (0 : ℝ) 1, ∫ z, (mollifyFn (δ m) (hδ_pos m) gE z) ^ 2 := by
          refine setIntegral_mono_on hrhs_i.integral_prod_right
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t _ ↦ ?_
          have hcov : ∫ x in K, (mollifyFn (δ m) (hδ_pos m) gE (shiftDir k (t * h) x)) ^ 2 =
              ∫ z in (fun x ↦ shiftDir k (t * h) x) '' K,
                (mollifyFn (δ m) (hδ_pos m) gE z) ^ 2 := by
            have hmp := MeasureTheory.measurePreserving_add_right volume
              ((t * h) • Pi.single k (1 : ℝ))
            have hS_m : MeasurableSet ((fun x ↦ shiftDir k (t * h) x) '' K) :=
              (hK.image (by unfold shiftDir; fun_prop)).isClosed.measurableSet
            rw [← integral_indicator hK.isClosed.measurableSet, ← integral_indicator hS_m]
            have hshift := integral_add_right_eq_self (μ := volume)
              (f := ((fun x ↦ shiftDir k (t * h) x) '' K).indicator
                fun z ↦ (mollifyFn (δ m) (hδ_pos m) gE z) ^ 2)
              ((t * h) • Pi.single k (1 : ℝ))
            rw [← hshift]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by
              by_cases hx : x ∈ K
              · have hxm : shiftDir k (t * h) x ∈ (fun y ↦ shiftDir k (t * h) y) '' K :=
                  ⟨x, hx, rfl⟩
                simp [shiftDir, hx]
              · have hxm : shiftDir k (t * h) x ∉ (fun y ↦ shiftDir k (t * h) y) '' K := by
                  rintro ⟨y, hy, hyx⟩
                  have : y = x := by
                    have := congrArg (fun z : Fin d → ℝ ↦ z - (t * h) • Pi.single k (1 : ℝ)) hyx
                    simpa [shiftDir] using this
                  exact hx (this ▸ hy)
                simp [shiftDir, hx])
          rw [hcov]
          exact setIntegral_le_integral
            (memLp_two_int_sq (mollifyFn_l2_le (δ m) (hδ_pos m) hgE_mem).1)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ∫ z, (mollifyFn (δ m) (hδ_pos m) gE z) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; ring
      _ ≤ ∫ z, gE z ^ 2 := (mollifyFn_l2_le (δ m) (hδ_pos m) hgE_mem).2
      _ = ∫ y in Ω, g y ^ 2 := by
          have : (fun z ↦ gE z ^ 2) = Ω.indicator (fun z ↦ g z ^ 2) := funext fun z ↦ by
            by_cases hz : z ∈ Ω <;> simp [gE, hz]
          rw [this, integral_indicator hΩ.measurableSet]
  -- Pass `m → ∞` using `mollifyFn_l2_tendsto` on `uE`.
  have hlim_dq : Tendsto (fun m ↦ ∫ x in K, (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE) x) ^ 2)
      atTop (𝓝 (∫ x in K, (diffQuot k h u x) ^ 2)) := by
    have hdiff_zero : Tendsto (fun m ↦
        ∫ x in K, (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE) x - diffQuot k h u x) ^ 2)
        atTop (𝓝 0) := by
      have hu_t := mollifyFn_l2_tendsto huE_mem hδ_pos hδ_lim
      have hdom_t : Tendsto (fun m ↦ (4 * h⁻¹ ^ 2) *
          ∫ z, (mollifyFn (δ m) (hδ_pos m) uE z - uE z) ^ 2) atTop (𝓝 0) := by
        have ht := hu_t.const_mul (4 * h⁻¹ ^ 2)
        rwa [mul_zero] at ht
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hdom_t
      have h1i : Integrable (fun x ↦ (mollifyFn (δ m) (hδ_pos m) uE x - uE x) ^ 2) volume :=
        (memLp_two_int_sq ((mollifyFn_l2_le (δ m) (hδ_pos m) huE_mem).1.sub huE_mem))
      have h2i : Integrable (fun x ↦
          (mollifyFn (δ m) (hδ_pos m) uE (shiftDir k h x) - uE (shiftDir k h x)) ^ 2) volume := by
        have hmp := MeasureTheory.measurePreserving_add_right volume (h • Pi.single k (1 : ℝ))
        exact (hmp.integrable_comp_emb
          (g := fun z ↦ (mollifyFn (δ m) (hδ_pos m) uE z - uE z) ^ 2)
          (MeasurableEquiv.addRight (h • Pi.single k (1 : ℝ))).measurableEmbedding).mpr h1i
      have hpw : ∀ x ∈ K,
          (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE) x - diffQuot k h u x) ^ 2 ≤
          2 * h⁻¹ ^ 2 *
            (mollifyFn (δ m) (hδ_pos m) uE (shiftDir k h x) - uE (shiftDir k h x)) ^ 2 +
          2 * h⁻¹ ^ 2 * (mollifyFn (δ m) (hδ_pos m) uE x - uE x) ^ 2 := fun x hx ↦ by
        have h0 : uE x = u x := Set.indicator_of_mem
          (by simpa [shiftDir] using hK_sub x hx 0 ⟨le_rfl, zero_le_one⟩) u
        have h1 : uE (shiftDir k h x) = u (shiftDir k h x) := Set.indicator_of_mem
          (by simpa using hK_sub x hx 1 ⟨zero_le_one, le_rfl⟩) u
        unfold diffQuot
        rw [← h0, ← h1]
        set a := mollifyFn (δ m) (hδ_pos m) uE (shiftDir k h x) - uE (shiftDir k h x)
        set b := mollifyFn (δ m) (hδ_pos m) uE x - uE x
        have heq : (mollifyFn (δ m) (hδ_pos m) uE (shiftDir k h x) -
              mollifyFn (δ m) (hδ_pos m) uE x) / h -
            (uE (shiftDir k h x) - uE x) / h = h⁻¹ * (a - b) := by
          simp only [div_eq_inv_mul]; dsimp [a, b]; ring
        rw [heq, mul_pow]
        nlinarith [sq_nonneg (a + b), sq_nonneg h⁻¹]
      have hlhs_i : IntegrableOn (fun x ↦
          (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE) x - diffQuot k h u x) ^ 2) K volume :=
        memLp_two_int_sq ((memLp_two_of_cont_isCompact hK
          (continuous_diffQuot k h
            (mollifyFn_contDiff (δ m) (hδ_pos m)
              (huE_mem.locallyIntegrable one_le_two)).continuous).continuousOn).sub hK_dq_mem)
      calc ∫ x in K, (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE) x - diffQuot k h u x) ^ 2
          ≤ ∫ x in K, (2 * h⁻¹ ^ 2 *
              (mollifyFn (δ m) (hδ_pos m) uE (shiftDir k h x) - uE (shiftDir k h x)) ^ 2 +
            2 * h⁻¹ ^ 2 * (mollifyFn (δ m) (hδ_pos m) uE x - uE x) ^ 2) :=
            setIntegral_mono_on hlhs_i
              (((h2i.const_mul _).add (h1i.const_mul _)).integrableOn) hK.isClosed.measurableSet hpw
        _ ≤ ∫ x, (2 * h⁻¹ ^ 2 *
              (mollifyFn (δ m) (hδ_pos m) uE (shiftDir k h x) - uE (shiftDir k h x)) ^ 2 +
            2 * h⁻¹ ^ 2 * (mollifyFn (δ m) (hδ_pos m) uE x - uE x) ^ 2) :=
            setIntegral_le_integral ((h2i.const_mul _).add (h1i.const_mul _))
              (Eventually.of_forall fun _ ↦ by positivity)
        _ = (4 * h⁻¹ ^ 2) * ∫ z, (mollifyFn (δ m) (hδ_pos m) uE z - uE z) ^ 2 := by
            rw [integral_add (h2i.const_mul _) (h1i.const_mul _),
              integral_const_mul, integral_const_mul]
            have hsh_eq : ∫ a, (mollifyFn (δ m) (hδ_pos m) uE (shiftDir k h a) -
                uE (shiftDir k h a)) ^ 2 =
                ∫ z, (mollifyFn (δ m) (hδ_pos m) uE z - uE z) ^ 2 := by
              have h0 := integral_add_right_eq_self (μ := volume)
                (fun z ↦ (mollifyFn (δ m) (hδ_pos m) uE z - uE z) ^ 2)
                (h • Pi.single k (1 : ℝ))
              exact h0
            rw [hsh_eq]; ring
    -- From `‖f_m - f‖_{L²(K)} → 0`, deduce `∫_K f_m² → ∫_K f²`.
    have hnorm_eq : ∀ (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (volume.restrict K)),
        ‖hf.toLp f‖ ^ 2 = ∫ x in K, f x ^ 2 := fun f hf ↦ by
      have h := L2.inner_def (𝕜 := ℝ) (hf.toLp f) (hf.toLp f)
      simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, ← sq] at h
      rw [h]
      exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have htoLp_t : Tendsto (fun m ↦
        (memLp_two_of_cont_isCompact hK (continuous_diffQuot k h
          (mollifyFn_contDiff (δ m) (hδ_pos m)
            (huE_mem.locallyIntegrable one_le_two)).continuous).continuousOn).toLp
          (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE)))
        atTop (𝓝 (hK_dq_mem.toLp (diffQuot k h u))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_zero (ε ^ 2) (by positivity)
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_eq_norm]
      set fm := memLp_two_of_cont_isCompact hK (continuous_diffQuot k h
        (mollifyFn_contDiff (δ m) (hδ_pos m)
          (huE_mem.locallyIntegrable one_le_two)).continuous).continuousOn
      have hnsq : ‖fm.toLp _ - hK_dq_mem.toLp _‖ ^ 2 =
          ∫ x in K, (diffQuot k h (mollifyFn (δ m) (hδ_pos m) uE) x - diffQuot k h u x) ^ 2 := by
        have h := L2.inner_def (𝕜 := ℝ) (fm.toLp _ - hK_dq_mem.toLp _)
          (fm.toLp _ - hK_dq_mem.toLp _)
        simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, ← sq] at h
        rw [h]
        exact integral_congr_ae
          (((fm.coeFn_toLp.and hK_dq_mem.coeFn_toLp).and
            (Lp.coeFn_sub (fm.toLp _) (hK_dq_mem.toLp _))).mono fun x ⟨⟨h1, h2⟩, hs⟩ ↦ by
            change ((fm.toLp _ - hK_dq_mem.toLp _) x) ^ 2 = _
            rw [hs, Pi.sub_apply, h1, h2])
      have hlt : ‖fm.toLp _ - hK_dq_mem.toLp _‖ ^ 2 < ε ^ 2 := by
        rw [hnsq]
        have := hN m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at this
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
    exact (htoLp_t.norm.pow 2).congr' (Eventually.of_forall fun m ↦ hnorm_eq _ _)
      |>.trans_eq (by rw [hnorm_eq _ hK_dq_mem])
  exact le_of_tendsto hlim_dq (Eventually.of_forall hbd_m)

/-- **Evans §5.8.2 Theorem 3(ii) (Weak Derivative from Uniform `L²` Difference Quotients)**:
if `v ∈ L²(Ω)` and `∫_V (D_k^{h_n} v)² ≤ C` along a sequence `h_n → 0` (`h_n ≠ 0`) on a
finite-measure measurable set `V ⊂ Ω`, then `v` possesses a weak `k`-th partial derivative
`w ∈ L²(V)` satisfying `∫_V w² ≤ C`. Proved via `EberleinSmulian`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.2, Theorem 3(ii)" (relation := adapted)]
theorem exists_weakPartial_of_diffQuot_l2_bound {d : ℕ} (k : Fin d)
    {Ω V : Set (Fin d → ℝ)} (hV : MeasurableSet V) (hV_sub : V ⊆ Ω) (hV_fin : volume V < ⊤)
    {v : (Fin d → ℝ) → ℝ} (hv : MemLp v 2 (volume.restrict Ω))
    {hseq : ℕ → ℝ} (hh_ne : ∀ n, hseq n ≠ 0) (hh_lim : Tendsto hseq atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hshift_mem : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ᶠ n in atTop, ∀ x ∈ tsupport φ, shiftDir k (hseq n) x ∈ V ∧ shiftDir k (-hseq n) x ∈ V)
    (hbound : ∀ n, MemLp (diffQuot k (hseq n) v) 2 (volume.restrict V) ∧
      ∫ x in V, (diffQuot k (hseq n) v x) ^ 2 ≤ C) :
    ∃ w : (Fin d → ℝ) → ℝ,
      MemLp w 2 (volume.restrict V) ∧
      (∫ x in V, w x ^ 2 ≤ C) ∧
      HasWeakPartialOn V k v w := by
  let μV : Measure (Fin d → ℝ) := volume.restrict V
  have : IsFiniteMeasure μV := ⟨by simpa [μV] using hV_fin⟩
  let f : ℕ → Lp ℝ 2 μV := fun n ↦ (hbound n).1.toLp (diffQuot k (hseq n) v)
  have hf_norm_sq : ∀ n, ‖f n‖ ^ 2 = ∫ x in V, (diffQuot k (hseq n) v x) ^ 2 := fun n ↦ by
    have h := L2.inner_def (𝕜 := ℝ) (f n) (f n)
    simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, ← sq] at h
    rw [h]
    exact integral_congr_ae ((hbound n).1.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hf_bdd : Bornology.IsBounded (range f) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ 2 μV)]
    refine ⟨Real.sqrt C, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [hf_norm_sq n, Real.sq_sqrt hC]; exact (hbound n).2)
  obtain ⟨w_lp, σ, hσ_mono, hw_lim⟩ := boundedSequence_weakly_convergent_subsequence hf_bdd
  have hinner_lim : ∀ g : Lp ℝ 2 μV,
      Tendsto (fun m ↦ ∫ x in V, (diffQuot k (hseq (σ m)) v x) * g x)
        atTop (𝓝 (∫ x in V, w_lp x * g x)) := fun g ↦ by
    let Λ : StrongDual ℝ (Lp ℝ 2 μV) := innerSL ℝ g
    have ht := ((WeakBilin.eval_continuous _ Λ).tendsto _).comp hw_lim
    have hlim_eq : ∫ x in V, w_lp x * g x = ∫ x in V, g x * w_lp x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [hlim_eq]
    have hcongr_m : (fun m ↦ Λ (f (σ m))) =
        fun m ↦ ∫ x in V, diffQuot k (hseq (σ m)) v x * g x := funext fun m ↦ by
      change @inner ℝ _ _ g (f (σ m)) = _
      rw [L2.inner_def (𝕜 := ℝ)]
      exact integral_congr_ae ((hbound (σ m)).1.coeFn_toLp.mono fun x hx ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_comm])
    have ht' : Tendsto (fun m ↦ Λ (f (σ m))) atTop (𝓝 (Λ w_lp)) := ht
    have hlim_v : Λ w_lp = ∫ x in V, g x * w_lp x := by
      change @inner ℝ _ _ g w_lp = _
      rw [L2.inner_def (𝕜 := ℝ)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])
    rwa [hcongr_m, hlim_v] at ht'
  have hw_norm_le : ‖w_lp‖ ≤ Real.sqrt C := by
    have hsq : ‖w_lp‖ ^ 2 ≤ Real.sqrt C * ‖w_lp‖ := by
      have ht := hinner_lim w_lp
      have hlhs : ∫ x in V, w_lp x * w_lp x = ‖w_lp‖ ^ 2 := by
        have h := L2.inner_def (𝕜 := ℝ) w_lp w_lp
        simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial] at h
        exact h.symm
      rw [hlhs] at ht
      refine le_of_tendsto ht (Eventually.of_forall fun m ↦ ?_)
      have hcs : ∫ x in V, (diffQuot k (hseq (σ m)) v x) * w_lp x =
          @inner ℝ _ _ (f (σ m)) w_lp := by
        rw [L2.inner_def (𝕜 := ℝ)]
        exact integral_congr_ae ((hbound (σ m)).1.coeFn_toLp.symm.mono fun x hx ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_comm])
      rw [hcs]
      calc @inner ℝ _ _ (f (σ m)) w_lp
          ≤ ‖f (σ m)‖ * ‖w_lp‖ := real_inner_le_norm _ _
        _ ≤ Real.sqrt C * ‖w_lp‖ :=
            mul_le_mul_of_nonneg_right
              ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
                (by rw [hf_norm_sq, Real.sq_sqrt hC]; exact (hbound (σ m)).2)) (norm_nonneg _)
    by_cases hw0 : ‖w_lp‖ = 0
    · rw [hw0]; exact Real.sqrt_nonneg C
    · exact le_of_mul_le_mul_right (by linarith [sq ‖w_lp‖])
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0))
  have hw_sq_le : ∫ x in V, (w_lp x) ^ 2 ≤ C := by
    have hnorm_sq : ‖w_lp‖ ^ 2 = ∫ x in V, (w_lp x) ^ 2 := by
      have h := L2.inner_def (𝕜 := ℝ) w_lp w_lp
      simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, ← sq] at h
      exact h
    rw [← hnorm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hw_norm_le 2).trans_eq (Real.sq_sqrt hC)
  have hw_mem : MemLp (w_lp : (Fin d → ℝ) → ℝ) 2 μV := Lp.memLp w_lp
  have hv_V : MemLp v 2 μV := hv.mono_measure (Measure.restrict_mono hV_sub le_rfl)
  let vE : (Fin d → ℝ) → ℝ := V.indicator v
  have hvE_int : Integrable vE volume :=
    (integrable_indicator_iff hV).mpr (hv_V.integrable one_le_two)
  refine ⟨w_lp, hw_mem, hw_sq_le, hv_V.integrable one_le_two, hw_mem.integrable one_le_two, ?_⟩
  intro φ hφ_c1 hφ_cs hφ_sub
  have hφ_mem : MemLp φ 2 μV := by
    have heq : φ = (tsupport φ).indicator φ := funext fun x ↦ by
      by_cases hx : x ∈ tsupport φ <;> simp [hx, image_eq_zero_of_notMem_tsupport]
    rw [heq]
    exact ((memLp_indicator_iff_restrict hφ_cs.isCompact.isClosed.measurableSet).mpr
      (memLp_two_of_cont_isCompact hφ_cs.isCompact
        hφ_c1.continuous.continuousOn)).mono_measure Measure.restrict_le_self
  have hφ_lim_lhs : Tendsto (fun m ↦ ∫ x in V, diffQuot k (hseq (σ m)) v x * φ x)
      atTop (𝓝 (∫ x, w_lp x * φ x)) := by
    have ht := hinner_lim (hφ_mem.toLp φ)
    have hrhs_eq : ∫ x in V, w_lp x * (hφ_mem.toLp φ) x = ∫ x, w_lp x * φ x := by
      have hcon : ∫ x in V, w_lp x * (hφ_mem.toLp φ) x = ∫ x in V, w_lp x * φ x :=
        integral_congr_ae (hφ_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hcon, ← integral_indicator hV]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ V
        · simp [hx]
        · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)
          simp [hx, h0])
    rw [hrhs_eq] at ht
    exact ht.congr fun m ↦
      integral_congr_ae (hφ_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hφ_lim_rhs : Tendsto (fun m ↦ ∫ x in V, diffQuot k (hseq (σ m)) v x * φ x)
      atTop (𝓝 (- ∫ x, v x * pDeriv k φ x)) := by
    have hshift_ev : ∀ᶠ m in atTop,
        ∀ x ∈ tsupport φ, shiftDir k (hseq (σ m)) x ∈ V ∧ shiftDir k (-hseq (σ m)) x ∈ V :=
      hσ_mono.tendsto_atTop.eventually (hshift_mem φ hφ_c1 hφ_cs hφ_sub)
    obtain ⟨M_bd, hM_bd⟩ :=
      hφ_cs.isCompact.exists_bound_of_continuousOn hφ_c1.continuous.continuousOn
    have hφ_le : ∀ x, ‖φ x‖ ≤ max M_bd 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · exact (hM_bd x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    have hibp_ev : ∀ᶠ m in atTop, ∫ x in V, diffQuot k (hseq (σ m)) v x * φ x =
        - ∫ x, vE x * diffQuot k (-hseq (σ m)) φ x := by
      filter_upwards [hshift_ev] with m hm_sh
      have hset_eq : ∫ x in V, diffQuot k (hseq (σ m)) v x * φ x =
          ∫ x, diffQuot k (hseq (σ m)) vE x * φ x := by
        rw [← integral_indicator hV]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ V
        · rw [Set.indicator_of_mem hx]
          by_cases hφx : x ∈ tsupport φ
          · have hsh : shiftDir k (hseq (σ m)) x ∈ V := (hm_sh x hφx).1
            simp [diffQuot, vE, hx, hsh]
          · simp [image_eq_zero_of_notMem_tsupport hφx]
        · rw [Set.indicator_of_notMem hx]
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)]
      rw [hset_eq]
      have hi1 : Integrable (fun x ↦ vE (shiftDir k (hseq (σ m)) x) * φ x) volume := by
        have hsh_int : Integrable (fun x ↦ vE (shiftDir k (hseq (σ m)) x)) volume := by
          have hmp := MeasureTheory.measurePreserving_add_right volume
            (hseq (σ m) • Pi.single k (1 : ℝ))
          exact (hmp.integrable_comp_emb (g := vE)
            (MeasurableEquiv.addRight _).measurableEmbedding).mpr hvE_int
        exact (hsh_int.norm.const_mul (max M_bd 0)).mono'
          (hsh_int.aestronglyMeasurable.mul hφ_c1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _))
      have hi2 : Integrable (fun x ↦ vE x * φ x) volume :=
        (hvE_int.norm.const_mul (max M_bd 0)).mono'
          (hvE_int.aestronglyMeasurable.mul hφ_c1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _))
      exact diffQuot_ibp k (hh_ne (σ m)) hi1 hi2
    have hve_eq : ∫ x, vE x * pDeriv k φ x = ∫ x, v x * pDeriv k φ x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ V
        · simp [vE, hx]
        · have h0 : pDeriv k φ x = 0 := pDeriv_zero_of_notMem_tsupport k fun hm ↦ hx (hφ_sub hm)
          simp [vE, hx, h0])
    have hdct : Tendsto (fun m ↦ ∫ x, vE x * diffQuot k (-hseq (σ m)) φ x)
        atTop (𝓝 (∫ x, vE x * pDeriv k φ x)) := by
      let Kφ := (Metric.closedBall (0 : Fin d → ℝ) 1) + tsupport φ
      have hKφ : IsCompact Kφ := (isCompact_closedBall (0 : Fin d → ℝ) 1).add hφ_cs.isCompact
      obtain ⟨Mφ, hMφ⟩ := hKφ.exists_bound_of_continuousOn (cont_pDeriv hφ_c1 k).continuousOn
      have hlim_h : Tendsto (fun m ↦ -hseq (σ m)) atTop (𝓝 0) := by
        simpa using (hh_lim.comp hσ_mono.tendsto_atTop).neg
      refine tendsto_integral_of_dominated_convergence (fun x ↦ max Mφ 0 * ‖vE x‖)
        (fun m ↦ hvE_int.aestronglyMeasurable.mul
          (continuous_diffQuot k (-hseq (σ m)) hφ_c1.continuous).aestronglyMeasurable)
        (hvE_int.norm.const_mul _) ?_ ?_
      · intro m
        refine Eventually.of_forall fun x ↦ ?_
        rw [norm_mul]
        have hftc := diffQuot_eq_integral_pDeriv k (neg_ne_zero.mpr (hh_ne (σ m))) hφ_c1 x
        have hbd : ‖diffQuot k (-hseq (σ m)) φ x‖ ≤ max Mφ 0 := by
          rw [hftc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          calc ‖∫ t in (0 : ℝ)..1, pDeriv k φ (shiftDir k (t * (-hseq (σ m))) x)‖
              ≤ ∫ t in (0 : ℝ)..1, ‖pDeriv k φ (shiftDir k (t * (-hseq (σ m))) x)‖ :=
                intervalIntegral.norm_integral_le_integral_norm zero_le_one
            _ ≤ ∫ _ in (0 : ℝ)..1, max Mφ 0 := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  ((cont_pDeriv hφ_c1 k).comp (by unfold shiftDir; fun_prop) |>.norm
                    |>.intervalIntegrable _ _)
                  intervalIntegrable_const fun t _ ↦ ?_
                by_cases hmem : shiftDir k (t * (-hseq (σ m))) x ∈ tsupport φ
                · exact (hMφ _ ⟨0, Metric.mem_closedBall_self zero_le_one, _, hmem, by abel⟩).trans
                    (le_max_left _ _)
                · rw [pDeriv_zero_of_notMem_tsupport k hmem, norm_zero]; exact le_max_right _ _
            _ = max Mφ 0 := by simp
        linarith [mul_le_mul_of_nonneg_right hbd (norm_nonneg (vE x))]
      · refine Eventually.of_forall fun x ↦ ?_
        refine Tendsto.const_mul (vE x) ?_
        have hd : HasDerivAt (fun t : ℝ ↦ φ (shiftDir k t x)) (pDeriv k φ x) 0 := by
          have h1 : HasFDerivAt φ (fderiv ℝ φ x) x :=
            (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
          have h2 : HasDerivAt (fun t : ℝ ↦ shiftDir k t x) (Pi.single k 1) 0 := by
            unfold shiftDir
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ)) |>.const_add x
          have h1' : HasFDerivAt φ (fderiv ℝ φ x) (shiftDir k 0 x) := by
            simpa [shiftDir] using h1
          exact (h1'.comp_hasDerivAt 0 h2).congr_deriv (by simp [pDeriv])
        have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hlim_h,
            Eventually.of_forall fun m ↦ neg_ne_zero.mpr (hh_ne (σ m))⟩)
        exact ht.congr fun m ↦ by
          simp [diffQuot, shiftDir, inv_mul_eq_div]
    rw [hve_eq] at hdct
    exact hdct.neg.congr' (hibp_ev.mono fun m hm ↦ hm.symm)
  have heq := tendsto_nhds_unique hφ_lim_lhs hφ_lim_rhs
  linarith

/-- Weak PDE holds for any compactly supported `H¹(ℝ^d)` test function `φ` with `tsupport φ ⊂ Ω`,
by mollification density of `C_c¹(Ω)` in `H¹₀(Ω)`. -/
lemma weak_pde_test_h1 {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ A x i j) (volume.restrict Ω))
    (hA_bdd : ∀ x ∈ Ω, ∀ ξ η : Fin d → ℝ,
      |matBilin A x ξ η| ≤ Λ * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {f : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω))
    (hweak : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x) = ∫ x, f x * ψ x)
    {φ : (Fin d → ℝ) → ℝ} {gφ : Fin d → (Fin d → ℝ) → ℝ}
    (hφ_cs : IsCompact (tsupport φ)) (hφ_sub : tsupport φ ⊆ Ω)
    (hφ_mem : MemLp φ 2 volume) (hgφ_mem : ∀ i, MemLp (gφ i) 2 volume)
    (hgφ_supp : ∀ i x, x ∉ Ω → gφ i x = 0)
    (hφ_weak : ∀ i, HasWeakPartialOn univ i φ (gφ i)) :
    ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ gφ i x) = ∫ x, f x * φ x := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hφ_cs.exists_thickening_subset_open hΩ hφ_sub
  let δ : ℕ → ℝ := fun m ↦ (δ₀ / 2) * ((m : ℝ) + 1)⁻¹
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hδ_lt : ∀ m, δ m < δ₀ := fun m ↦ by
    dsimp [δ]
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        |>.congr fun m ↦ by simp
    simpa [δ] using ht.const_mul (δ₀ / 2)
  have hstep : ∀ m : ℕ,
      ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ mollifyFn (δ m) (hδ_pos m) (gφ i) x) =
        ∫ x, f x * mollifyFn (δ m) (hδ_pos m) φ x := fun m ↦ by
    let ψ := mollifyFn (δ m) (hδ_pos m) φ
    have hψ_c1 : ContDiff ℝ 1 ψ :=
      mollifyFn_contDiff (δ m) (hδ_pos m) (hφ_mem.locallyIntegrable one_le_two)
    have hψ_cs : HasCompactSupport ψ := mollifyFn_hasCompactSupport (δ m) (hδ_pos m) hφ_cs
    have hψ_sub : tsupport ψ ⊆ Ω := mollifyFn_tsupport_subset (δ m) (hδ_pos m) hφ_cs
      fun x hx y hy ↦ hδ₀_sub (Metric.mem_thickening_iff.mpr
        ⟨x, hx, by
          rw [dist_eq_norm, show x + y - x = y by abel]
          exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
            (hδ_lt m)⟩)
    have hpd_eq : ∀ i x, pDeriv i ψ x = mollifyFn (δ m) (hδ_pos m) (gφ i) x := fun i x ↦
      (hφ_weak i).mollify_pDeriv (δ m) (hδ_pos m) (hφ_mem.locallyIntegrable one_le_two)
        (subset_univ _)
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
      congr 1; funext i; exact (hpd_eq i x).symm)).trans (hweak ψ hψ_c1 hψ_cs hψ_sub)
  have hcs_l2 : ∀ {a b : (Fin d → ℝ) → ℝ}, MemLp a 2 volume → MemLp b 2 volume →
      |∫ x, a x * b x| ≤ Real.sqrt (∫ x, a x ^ 2) * Real.sqrt (∫ x, b x ^ 2) :=
    fun {a b} ha hb ↦ by
      have hi : Integrable (fun x ↦ a x * b x) volume :=
        ((memLp_two_int_sq ha).add (memLp_two_int_sq hb)).mono'
          (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)])
      have hsq : (∫ x, a x * b x) ^ 2 ≤ (∫ x, a x ^ 2) * (∫ x, b x ^ 2) := by
        set A0 := ∫ x, a x ^ 2
        set B0 := ∫ x, b x ^ 2
        set C0 := ∫ x, a x * b x
        have hnn : ∀ t : ℝ, 0 ≤ A0 * t ^ 2 + 2 * C0 * t + B0 := fun t ↦ by
          have : 0 ≤ ∫ x, (t * a x + b x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
          have h12 : Integrable (fun x ↦ t ^ 2 * a x ^ 2 + (2 * t) * (a x * b x)) volume :=
            ((memLp_two_int_sq ha).const_mul _).add (hi.const_mul _)
          have hlin : ∫ x, (t * a x + b x) ^ 2 = A0 * t ^ 2 + 2 * C0 * t + B0 := by
            calc ∫ x, (t * a x + b x) ^ 2
                = ∫ x, ((t ^ 2 * a x ^ 2 + (2 * t) * (a x * b x)) + b x ^ 2) :=
                  integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
              _ = (∫ x, (t ^ 2 * a x ^ 2 + (2 * t) * (a x * b x))) + ∫ x, b x ^ 2 :=
                  integral_add h12 (memLp_two_int_sq hb)
              _ = (∫ x, t ^ 2 * a x ^ 2) + (∫ x, (2 * t) * (a x * b x)) + ∫ x, b x ^ 2 := by
                  rw [integral_add ((memLp_two_int_sq ha).const_mul _) (hi.const_mul _)]
              _ = A0 * t ^ 2 + 2 * C0 * t + B0 := by
                  rw [integral_const_mul, integral_const_mul]; ring
          rw [hlin] at this
          linarith
        by_cases hA0 : A0 = 0
        · have hC0 : C0 = 0 := by
            by_contra hne
            have := hnn (-(B0 + 1) / (2 * C0))
            rw [hA0, zero_mul, zero_add] at this
            have hsimp : 2 * C0 * (-(B0 + 1) / (2 * C0)) = -(B0 + 1) := by field_simp [hne]
            linarith
          simp [hA0, hC0]
        · have hA0p : 0 < A0 := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA0)
          have := hnn (-C0 / A0)
          have hsimp : A0 * (-C0 / A0) ^ 2 + 2 * C0 * (-C0 / A0) + B0 =
              (A0 * B0 - C0 ^ 2) / A0 := by field_simp [hA0p.ne']; ring
          rw [hsimp, div_nonneg_iff] at this
          rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at this
  have hf_E : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hf
  have hφ_sub_zero : ∀ x ∉ Ω, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)
  have hrhs_lim : Tendsto (fun m ↦ ∫ x, f x * mollifyFn (δ m) (hδ_pos m) φ x)
      atTop (𝓝 (∫ x, f x * φ x)) := by
    have hft := mollifyFn_l2_tendsto hφ_mem hδ_pos hδ_lim
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    set cf : ℝ := Real.sqrt (∫ x, Ω.indicator f x ^ 2) + 1
    have hcf_pos : 0 < cf := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hft ((ε / cf) ^ 2) (by positivity)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    have hψ_sub : tsupport (mollifyFn (δ m) (hδ_pos m) φ) ⊆ Ω :=
      mollifyFn_tsupport_subset (δ m) (hδ_pos m) hφ_cs fun x hx y hy ↦
        hδ₀_sub (Metric.mem_thickening_iff.mpr
          ⟨x, hx, by
            rw [dist_eq_norm, show x + y - x = y by abel]
            exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
              (hδ_lt m)⟩)
    have hsub_eq : (∫ x, f x * mollifyFn (δ m) (hδ_pos m) φ x) - (∫ x, f x * φ x) =
        ∫ x, Ω.indicator f x * (mollifyFn (δ m) (hδ_pos m) φ x - φ x) := by
      have hi1 : Integrable (fun x ↦ Ω.indicator f x * mollifyFn (δ m) (hδ_pos m) φ x) volume :=
        ((memLp_two_int_sq hf_E).add
          (memLp_two_int_sq (mollifyFn_l2_le (δ m) (hδ_pos m) hφ_mem).1)).mono'
          (hf_E.aestronglyMeasurable.mul
            (mollifyFn_l2_le (δ m) (hδ_pos m) hφ_mem).1.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|Ω.indicator f x| - |mollifyFn (δ m) (hδ_pos m) φ x|),
              sq_abs (Ω.indicator f x), sq_abs (mollifyFn (δ m) (hδ_pos m) φ x)])
      have hi2 : Integrable (fun x ↦ Ω.indicator f x * φ x) volume :=
        ((memLp_two_int_sq hf_E).add (memLp_two_int_sq hφ_mem)).mono'
          (hf_E.aestronglyMeasurable.mul hφ_mem.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|Ω.indicator f x| - |φ x|),
              sq_abs (Ω.indicator f x), sq_abs (φ x)])
      have he1 : (fun x ↦ f x * mollifyFn (δ m) (hδ_pos m) φ x) =
            fun x ↦ Ω.indicator f x * mollifyFn (δ m) (hδ_pos m) φ x := funext fun x ↦ by
              by_cases hx : x ∈ Ω
              · simp [hx]
              · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_sub hm)]
      have he2 : (fun x ↦ f x * φ x) = fun x ↦ Ω.indicator f x * φ x := funext fun x ↦ by
        by_cases hx : x ∈ Ω
        · simp [hx]
        · simp [hx, hφ_sub_zero x hx]
      rw [he1, he2]
      exact (integral_sub hi1 hi2).symm.trans
        (integral_congr_ae (Eventually.of_forall fun x ↦ by ring))
    rw [hsub_eq]
    have hbd := hcs_l2 hf_E ((mollifyFn_l2_le (δ m) (hδ_pos m) hφ_mem).1.sub hφ_mem)
    have hlt : ∫ x, (mollifyFn (δ m) (hδ_pos m) φ x - φ x) ^ 2 < (ε / cf) ^ 2 := by
      have := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at this
    have hsqrt_lt : Real.sqrt (∫ x, (mollifyFn (δ m) (hδ_pos m) φ x - φ x) ^ 2) < ε / cf := by
      have := Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hlt
      rwa [Real.sqrt_sq (by positivity)] at this
    calc |∫ x, Ω.indicator f x * (mollifyFn (δ m) (hδ_pos m) φ x - φ x)|
        ≤ Real.sqrt (∫ x, Ω.indicator f x ^ 2) *
            Real.sqrt (∫ x, (mollifyFn (δ m) (hδ_pos m) φ x - φ x) ^ 2) := hbd
      _ ≤ cf * Real.sqrt (∫ x, (mollifyFn (δ m) (hδ_pos m) φ x - φ x) ^ 2) :=
          mul_le_mul_of_nonneg_right (by dsimp [cf]; linarith) (Real.sqrt_nonneg _)
      _ < cf * (ε / cf) := mul_lt_mul_of_pos_left hsqrt_lt hcf_pos
      _ = ε := mul_div_cancel₀ ε hcf_pos.ne'
  have hbilin_int : ∀ {η : Fin d → (Fin d → ℝ) → ℝ},
      (∀ i, MemLp (η i) 2 (volume.restrict Ω)) →
      IntegrableOn (fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ η i x)) Ω volume :=
    fun {η} hη ↦ by
      have hdom : IntegrableOn (fun x ↦
          Λ * ((∑ j : Fin d, g j x ^ 2) + ∑ i : Fin d, η i x ^ 2)) Ω volume :=
        ((integrable_finsetSum _ fun j _ ↦ (memLp_two_int_sq (hg j))).add
          (integrable_finsetSum _ fun i _ ↦ (memLp_two_int_sq (hη i)))).const_mul Λ
      have hmeas : AEStronglyMeasurable
          (fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ η i x)) (volume.restrict Ω) :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            ((hA_meas i j).mul (hg j).aestronglyMeasurable).mul (hη i).aestronglyMeasurable
      refine hdom.mono' hmeas ((ae_restrict_iff' hΩ.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ ?_))
      rw [Real.norm_eq_abs]
      refine (hA_bdd x hx _ _).trans ?_
      have hs1 := Real.sqrt_nonneg (∑ j : Fin d, g j x ^ 2)
      have hs2 := Real.sqrt_nonneg (∑ i : Fin d, η i x ^ 2)
      have hsq1 :=
        Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun (j : Fin d) _ ↦ sq_nonneg (g j x))
      have hsq2 :=
        Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ ↦ sq_nonneg (η i x))
      nlinarith [sq_nonneg (Real.sqrt (∑ j : Fin d, g j x ^ 2) -
        Real.sqrt (∑ i : Fin d, η i x ^ 2))]
  have hlhs_lim : Tendsto (fun m ↦
      ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ mollifyFn (δ m) (hδ_pos m) (gφ i) x))
      atTop (𝓝 (∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ gφ i x))) := by
    have hsum_t : Tendsto (fun m ↦
        ∑ i : Fin d, ∫ x, (mollifyFn (δ m) (hδ_pos m) (gφ i) x - gφ i x) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        mollifyFn_l2_tendsto (hgφ_mem i) hδ_pos hδ_lim
    have hrad_t : Tendsto (fun m ↦
        Λ * Real.sqrt (∫ x in Ω, ∑ j : Fin d, g j x ^ 2) *
          Real.sqrt (∑ i : Fin d, ∫ x, (mollifyFn (δ m) (hδ_pos m) (gφ i) x - gφ i x) ^ 2))
        atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hsum_t).const_mul
        (Λ * Real.sqrt (∫ x in Ω, ∑ j : Fin d, g j x ^ 2))
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrad_t ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    let ψ := mollifyFn (δ m) (hδ_pos m) φ
    have hψ_sub : tsupport ψ ⊆ Ω := mollifyFn_tsupport_subset (δ m) (hδ_pos m) hφ_cs
      fun x hx y hy ↦ hδ₀_sub (Metric.mem_thickening_iff.mpr
        ⟨x, hx, by
          rw [dist_eq_norm, show x + y - x = y by abel]
          exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
            (hδ_lt m)⟩)
    have hpd_m : ∀ i x, x ∉ Ω → mollifyFn (δ m) (hδ_pos m) (gφ i) x = 0 := fun i x hx ↦ by
      rw [← (hφ_weak i).mollify_pDeriv (δ m) (hδ_pos m) (hφ_mem.locallyIntegrable one_le_two)
        (subset_univ _)]
      exact pDeriv_zero_of_notMem_tsupport i fun hm ↦ hx (hψ_sub hm)
    have hm_int := hbilin_int (fun i ↦
      (mollifyFn_l2_le (δ m) (hδ_pos m) (hgφ_mem i)).1.mono_measure Measure.restrict_le_self)
    have hg_int := hbilin_int (fun i ↦ (hgφ_mem i).mono_measure Measure.restrict_le_self)
    have hbilin_diff : (∫ x, matBilin A x (fun j ↦ g j x)
          (fun i ↦ mollifyFn (δ m) (hδ_pos m) (gφ i) x)) -
        (∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ gφ i x)) =
        ∫ x in Ω, matBilin A x (fun j ↦ g j x)
          (fun i ↦ mollifyFn (δ m) (hδ_pos m) (gφ i) x - gφ i x) := by
      have heq1 : (fun x ↦ matBilin A x (fun j ↦ g j x)
            (fun i ↦ mollifyFn (δ m) (hδ_pos m) (gφ i) x)) =
          Ω.indicator fun x ↦ matBilin A x (fun j ↦ g j x)
            (fun i ↦ mollifyFn (δ m) (hδ_pos m) (gφ i) x) := funext fun x ↦ by
        by_cases hx : x ∈ Ω
        · simp [hx]
        · simp [hx, matBilin, hpd_m _ x hx]
      have heq2 : (fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ gφ i x)) =
          Ω.indicator fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ gφ i x) := funext fun x ↦ by
        by_cases hx : x ∈ Ω
        · simp [hx]
        · simp [hx, matBilin, hgφ_supp _ x hx]
      rw [heq1, heq2, integral_indicator hΩ.measurableSet, integral_indicator hΩ.measurableSet,
        ← integral_sub hm_int hg_int]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
        simp [matBilin, mul_sub, Finset.sum_sub_distrib]
    rw [Real.dist_eq, hbilin_diff]
    let dφ : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ mollifyFn (δ m) (hδ_pos m) (gφ i) x - gφ i x
    have hdφ_mem : ∀ i, MemLp (dφ i) 2 volume := fun i ↦
      (mollifyFn_l2_le (δ m) (hδ_pos m) (hgφ_mem i)).1.sub (hgφ_mem i)
    have hbd_m : |∫ x in Ω, matBilin A x (fun j ↦ g j x) (fun i ↦ dφ i x)| ≤
        Λ * Real.sqrt (∫ x in Ω, ∑ j : Fin d, g j x ^ 2) *
          Real.sqrt (∑ i : Fin d, ∫ x, dφ i x ^ 2) := by
      have hG_m : MemLp (fun x ↦ Real.sqrt (∑ j : Fin d, g j x ^ 2)) 2 (volume.restrict Ω) :=
        (memLp_two_iff_int_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hg j).aestronglyMeasurable.pow 2))).mpr
          ((integrable_finsetSum _ fun j _ ↦ (memLp_two_int_sq (hg j))).congr
            (Eventually.of_forall fun x ↦
              (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (g j x))).symm))
      have hD_m : MemLp (fun x ↦ Real.sqrt (∑ i : Fin d, dφ i x ^ 2)) 2 volume :=
        (memLp_two_iff_int_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
            (hdφ_mem i).aestronglyMeasurable.pow 2))).mpr
          ((integrable_finsetSum _ fun i _ ↦ (memLp_two_int_sq (hdφ_mem i))).congr
            (Eventually.of_forall fun x ↦
              (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (dφ i x))).symm))
      have hG_E := (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hG_m
      have h1 : |∫ x in Ω, matBilin A x (fun j ↦ g j x) (fun i ↦ dφ i x)| ≤
          Λ * ∫ x, Ω.indicator (fun y ↦ Real.sqrt (∑ j : Fin d, g j y ^ 2)) x *
            Real.sqrt (∑ i : Fin d, dφ i x ^ 2) := by
        calc |∫ x in Ω, matBilin A x (fun j ↦ g j x) (fun i ↦ dφ i x)|
            ≤ ∫ x in Ω, |matBilin A x (fun j ↦ g j x) (fun i ↦ dφ i x)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in Ω, Λ * (Real.sqrt (∑ j : Fin d, g j x ^ 2) *
                Real.sqrt (∑ i : Fin d, dφ i x ^ 2)) := by
              have hprod_i : IntegrableOn (fun x ↦
                  Real.sqrt (∑ j : Fin d, g j x ^ 2) *
                    Real.sqrt (∑ i : Fin d, dφ i x ^ 2)) Ω volume :=
                ((memLp_two_int_sq hG_m).add
                  (memLp_two_int_sq (hD_m.mono_measure Measure.restrict_le_self))).mono'
                  (hG_m.aestronglyMeasurable.mul
                    (hD_m.mono_measure Measure.restrict_le_self).aestronglyMeasurable)
                  (Eventually.of_forall fun x ↦ by
                    rw [Real.norm_of_nonneg
                      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
                    dsimp only [Pi.add_apply]
                    nlinarith [sq_nonneg (Real.sqrt (∑ j : Fin d, g j x ^ 2) -
                      Real.sqrt (∑ i : Fin d, dφ i x ^ 2)),
                      Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
                        fun (j : Fin d) _ ↦ sq_nonneg (g j x)),
                      Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
                        fun (i : Fin d) _ ↦ sq_nonneg (dφ i x))])
              exact setIntegral_mono_on
                ((hbilin_int (η := dφ)
                  (fun i ↦ (hdφ_mem i).mono_measure Measure.restrict_le_self)).abs)
                (hprod_i.const_mul Λ)
                hΩ.measurableSet fun x hx ↦ by rw [← mul_assoc]; exact hA_bdd x hx _ _
          _ = Λ * ∫ x in Ω, Real.sqrt (∑ j : Fin d, g j x ^ 2) *
                Real.sqrt (∑ i : Fin d, dφ i x ^ 2) := integral_const_mul _ _
          _ = Λ * ∫ x, Ω.indicator (fun y ↦ Real.sqrt (∑ j : Fin d, g j y ^ 2)) x *
                Real.sqrt (∑ i : Fin d, dφ i x ^ 2) := by
              congr 1; rw [← integral_indicator hΩ.measurableSet]
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              by_cases hx : x ∈ Ω <;> simp [hx]
      have h2 := hcs_l2 hG_E hD_m
      have hsqG : ∫ x, (Ω.indicator (fun y ↦ Real.sqrt (∑ j : Fin d, g j y ^ 2)) x) ^ 2 =
          ∫ x in Ω, ∑ j : Fin d, g j x ^ 2 := by
        rw [show (fun x ↦ (Ω.indicator (fun y ↦ Real.sqrt (∑ j : Fin d, g j y ^ 2)) x) ^ 2) =
            Ω.indicator (fun y ↦ ∑ j : Fin d, g j y ^ 2) from funext fun x ↦ by
              by_cases hx : x ∈ Ω
              · simp [hx, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (g j x))]
              · simp [hx], integral_indicator hΩ.measurableSet]
      have hsqD : ∫ x, (Real.sqrt (∑ i : Fin d, dφ i x ^ 2)) ^ 2 =
          ∑ i : Fin d, ∫ x, dφ i x ^ 2 := by
        rw [show (fun x ↦ (Real.sqrt (∑ i : Fin d, dφ i x ^ 2)) ^ 2) =
            fun x ↦ ∑ i : Fin d, dφ i x ^ 2 from funext fun x ↦
              Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (dφ i x)),
          integral_finsetSum _ fun i _ ↦ (memLp_two_int_sq (hdφ_mem i))]
      rw [hsqG, hsqD] at h2
      calc |∫ x in Ω, matBilin A x (fun j ↦ g j x) (fun i ↦ dφ i x)|
          ≤ Λ * _ := h1
        _ ≤ Λ * (Real.sqrt (∫ x in Ω, ∑ j : Fin d, g j x ^ 2) *
              Real.sqrt (∑ i : Fin d, ∫ x, dφ i x ^ 2)) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hΛ
        _ = _ := by ring
    refine hbd_m.trans_lt ?_
    have := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  exact tendsto_nhds_unique (hlhs_lim.congr fun m ↦ hstep m) hrhs_lim

private lemma nirenberg_weak_ptwise {d : ℕ} {θ Λ M_A M_ζ h : ℝ}
    (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hMA : 0 ≤ M_A) (_hMζ : 0 ≤ M_ζ) (hh : h ≠ 0)
    (k : Fin d) {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_bdd : ∀ x ∈ Ω, ∀ ξ η : Fin d → ℝ,
      |matBilin A x ξ η| ≤ Λ * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    (hA_lip : ∀ k : Fin d, ∀ h : ℝ, h ≠ 0 → ∀ x ∈ Ω, shiftDir k h x ∈ Ω →
      ∀ ξ η : Fin d → ℝ,
        |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
          M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {ζ : (Fin d → ℝ) → ℝ} (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (g : Fin d → (Fin d → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hxΩ : x ∈ Ω) (hxhΩ : shiftDir k h x ∈ Ω) :
    (2 * θ / 3) * (ζ x ^ 2 * ∑ j : Fin d, (diffQuot k h (g j) x) ^ 2) ≤
      (∑ i : Fin d, diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x *
        (ζ x ^ 2 * diffQuot k h (g i) x + 2 * ζ x * pDeriv i ζ x * w x)) +
      ((3 * M_A ^ 2 / (2 * θ) + M_A ^ 2) * (∑ j : Fin d, g j x ^ 2) +
        (6 * Λ ^ 2 * M_ζ ^ 2 / θ + M_ζ ^ 2) * w x ^ 2) := by
  let gw : Fin d → ℝ := fun j ↦ diffQuot k h (g j) x
  have hsplit :
      (∑ i : Fin d, diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x *
        (ζ x ^ 2 * gw i + 2 * ζ x * pDeriv i ζ x * w x)) =
      ζ x ^ 2 * matBilin A (shiftDir k h x) gw gw +
      2 * ζ x * w x * matBilin A (shiftDir k h x) gw (fun i ↦ pDeriv i ζ x) +
      ζ x ^ 2 * (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * gw i) +
      2 * ζ x * w x *
        (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * pDeriv i ζ x) := by
    have hdm : ∀ i j, diffQuot k h (fun y ↦ A y i j * g j y) x =
        A (shiftDir k h x) i j * gw j + diffQuot k h (fun y ↦ A y i j) x * g j x :=
      fun i j ↦ diffQuot_mul k hh (fun y ↦ A y i j) (g j) x
    dsimp [matBilin]
    simp_rw [show ∀ i, diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x =
      ∑ j : Fin d, diffQuot k h (fun y ↦ A y i j * g j y) x from fun i ↦ by
        unfold diffQuot; rw [← Finset.sum_sub_distrib, Finset.sum_div], hdm]
    simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, add_mul, mul_add]
    have h4sum : ∀ (a b c e : Fin d → Fin d → ℝ),
        ∑ i, ∑ j, (a i j + b i j + (c i j + e i j)) =
          (∑ i, ∑ j, a i j) + (∑ i, ∑ j, b i j) +
          (∑ i, ∑ j, c i j) + (∑ i, ∑ j, e i j) := by
      intro a b c e; simp [Finset.sum_add_distrib]; ring
    simp only [show ∀ (i j : Fin d),
      A (shiftDir k h x) i j * gw j * (ζ x ^ 2 * gw i) =
        ζ x ^ 2 * (A (shiftDir k h x) i j * gw j * gw i) from fun _ _ ↦ by ring,
      show ∀ (i j : Fin d),
      A (shiftDir k h x) i j * gw j * (2 * ζ x * pDeriv i ζ x * w x) =
        2 * ζ x * w x * (A (shiftDir k h x) i j * gw j * pDeriv i ζ x) from fun _ _ ↦ by ring,
      show ∀ (i j : Fin d),
      diffQuot k h (fun y ↦ A y i j) x * g j x * (ζ x ^ 2 * gw i) =
        ζ x ^ 2 * (diffQuot k h (fun y ↦ A y i j) x * g j x * gw i) from fun _ _ ↦ by ring,
      show ∀ (i j : Fin d),
      diffQuot k h (fun y ↦ A y i j) x * g j x * (2 * ζ x * pDeriv i ζ x * w x) =
        2 * ζ x * w x * (diffQuot k h (fun y ↦ A y i j) x * g j x * pDeriv i ζ x) from
        fun _ _ ↦ by ring,
      ← Finset.mul_sum]
    ring
  rw [hsplit]
  set nw := Real.sqrt (∑ j : Fin d, gw j ^ 2)
  set nu := Real.sqrt (∑ j : Fin d, g j x ^ 2)
  have hnw2 : nw ^ 2 = ∑ j : Fin d, gw j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnu2 : nu ^ 2 = ∑ j : Fin d, g j x ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hζ2_le : ζ x ^ 2 ≤ 1 := by nlinarith [hζ_nn x, hζ_le x]
  have hT1 : θ * (ζ x ^ 2 * ∑ j : Fin d, gw j ^ 2) ≤
      ζ x ^ 2 * matBilin A (shiftDir k h x) gw gw := by
    have := mul_le_mul_of_nonneg_left (hA_ell (shiftDir k h x) hxhΩ gw) (sq_nonneg (ζ x))
    linarith
  have hcomm_bd : ∀ ξ η : Fin d → ℝ,
      |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * ξ j * η i| ≤
        M_A * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2) := fun ξ η ↦ by
    have heq : (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * ξ j * η i) =
        h⁻¹ * (∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i) := by
      unfold diffQuot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, abs_mul, abs_inv]
    calc |h|⁻¹ * |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i|
        ≤ |h|⁻¹ * (M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2)) :=
          mul_le_mul_of_nonneg_left (hA_lip k h hh x hxΩ hxhΩ ξ η) (by positivity)
      _ = M_A * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2) := by
          field_simp [abs_ne_zero.mpr hh]
  have hζg : Real.sqrt (∑ i : Fin d, pDeriv i ζ x ^ 2) ≤ M_ζ := hζ_grad x
  have hT2 : |2 * ζ x * w x * matBilin A (shiftDir k h x) gw (fun i ↦ pDeriv i ζ x)| ≤
      (θ / 6) * (ζ x ^ 2 * ∑ j : Fin d, gw j ^ 2) +
        (6 * Λ ^ 2 * M_ζ ^ 2 / θ) * w x ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hζ_nn x),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb : |matBilin A (shiftDir k h x) gw (fun i ↦ pDeriv i ζ x)| ≤ Λ * nw * M_ζ :=
      (hA_bdd (shiftDir k h x) hxhΩ _ _).trans
        (mul_le_mul_of_nonneg_left hζg (by positivity))
    have hs1 : 2 * ζ x * |w x| * |matBilin A (shiftDir k h x) gw (fun i ↦ pDeriv i ζ x)| ≤
        2 * (ζ x * nw) * (Λ * M_ζ * |w x|) := by
      calc 2 * ζ x * |w x| * |matBilin A (shiftDir k h x) gw (fun i ↦ pDeriv i ζ x)|
          ≤ 2 * ζ x * |w x| * (Λ * nw * M_ζ) :=
            mul_le_mul_of_nonneg_left hb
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
    refine hs1.trans (hy.trans_eq ?_)
    rw [mul_pow, hnw2, mul_pow, mul_pow, sq_abs]; ring
  have hT3 : |ζ x ^ 2 * (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * gw i)| ≤
      (θ / 6) * (ζ x ^ 2 * ∑ j : Fin d, gw j ^ 2) +
        (3 * M_A ^ 2 / (2 * θ)) * (∑ j : Fin d, g j x ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ζ x))]
    have hstep1 : ζ x ^ 2 * |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * gw i| ≤
        (ζ x * nw) * (M_A * ζ x * nu) := by
      calc ζ x ^ 2 * |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * gw i|
          ≤ ζ x ^ 2 * (M_A * nu * nw) :=
            mul_le_mul_of_nonneg_left (hcomm_bd _ _) (sq_nonneg _)
        _ = (ζ x * nw) * (M_A * ζ x * nu) := by ring
    have hr : (ζ x * nw) * (M_A * ζ x * nu) ≤
        (θ / 6) * (ζ x * nw) ^ 2 + (3 / (2 * θ)) * (M_A * ζ x * nu) ^ 2 := by
      have hpos : 0 < 6 * θ := by linarith
      have heq_f : (θ / 6) * (ζ x * nw) ^ 2 + (3 / (2 * θ)) * (M_A * ζ x * nu) ^ 2 =
          (θ ^ 2 * (ζ x * nw) ^ 2 + 9 * (M_A * ζ x * nu) ^ 2) / (6 * θ) := by
        field_simp [hθ.ne']; ring
      rw [heq_f, le_div_iff₀ hpos]
      nlinarith [sq_nonneg (θ * (ζ x * nw) - 3 * (M_A * ζ x * nu))]
    refine hstep1.trans (hr.trans ?_)
    rw [mul_pow, hnw2, mul_pow, mul_pow, hnu2]
    have hle1 : ζ x ^ 2 * ∑ j : Fin d, g j x ^ 2 ≤ ∑ j : Fin d, g j x ^ 2 :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hζ2_le
    have hcf : 0 ≤ 3 * M_A ^ 2 / (2 * θ) := div_nonneg (by positivity) (by linarith)
    have hrew : (3 / (2 * θ)) * (M_A ^ 2 * ζ x ^ 2 * ∑ j : Fin d, g j x ^ 2) =
        (3 * M_A ^ 2 / (2 * θ)) * (ζ x ^ 2 * ∑ j : Fin d, g j x ^ 2) := by ring
    rw [hrew]; nlinarith
  have hT4 : |2 * ζ x * w x *
        (∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * pDeriv i ζ x)| ≤
      M_A ^ 2 * (∑ j : Fin d, g j x ^ 2) + M_ζ ^ 2 * w x ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hζ_nn x),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hc : |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * pDeriv i ζ x| ≤
        M_A * nu * M_ζ :=
      (hcomm_bd _ _).trans (mul_le_mul_of_nonneg_left hζg (by positivity))
    have hs1 : 2 * ζ x * |w x| *
          |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * pDeriv i ζ x| ≤
        2 * (M_A * nu) * (M_ζ * |w x|) := by
      calc 2 * ζ x * |w x| *
            |∑ i, ∑ j, diffQuot k h (fun y ↦ A y i j) x * g j x * pDeriv i ζ x|
          ≤ 2 * 1 * |w x| * (M_A * nu * M_ζ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hζ_le x) (by norm_num)) (abs_nonneg _))
              hc (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = 2 * (M_A * nu) * (M_ζ * |w x|) := by ring
    have hy : 2 * (M_A * nu) * (M_ζ * |w x|) ≤ (M_A * nu) ^ 2 + (M_ζ * |w x|) ^ 2 := by
      nlinarith [sq_nonneg (M_A * nu - M_ζ * |w x|)]
    exact hs1.trans (hy.trans_eq (by rw [mul_pow, hnu2, mul_pow, sq_abs]))
  have h2 := neg_le_of_abs_le hT2
  have h3 := neg_le_of_abs_le hT3
  have h4 := neg_le_of_abs_le hT4
  linarith

private lemma setIntegral_mul_le_young {d : ℕ} {θ : ℝ} (hθ : 0 < θ) {K : Set (Fin d → ℝ)}
    (hK_meas : MeasurableSet K) {a b : (Fin d → ℝ) → ℝ}
    (ha : MemLp a 2 (volume.restrict K)) (hb : MemLp b 2 (volume.restrict K)) :
    ∫ x in K, a x * b x ≤ (θ / 12) * (∫ x in K, b x ^ 2) + (3 / θ) * (∫ x in K, a x ^ 2) := by
  have hi : IntegrableOn (fun x ↦ a x * b x) K volume :=
    ((memLp_two_int_sq ha).add (memLp_two_int_sq hb)).mono'
      (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)])
  have hbd : IntegrableOn (fun x ↦ (θ / 12) * b x ^ 2 + (3 / θ) * a x ^ 2) K volume :=
    ((memLp_two_int_sq hb).const_mul (θ / 12)).add ((memLp_two_int_sq ha).const_mul (3 / θ))
  have hm := setIntegral_mono_on hi hbd hK_meas fun x _ ↦ by
    have hpos : 0 < 12 * θ := by linarith
    have heq_f : (θ / 12) * b x ^ 2 + (3 / θ) * a x ^ 2 =
        (θ ^ 2 * b x ^ 2 + 36 * a x ^ 2) / (12 * θ) := by field_simp [hθ.ne']; ring
    rw [heq_f, le_div_iff₀ hpos]
    nlinarith [sq_nonneg (θ * b x - 6 * a x)]
  refine hm.trans_eq ?_
  rw [integral_add ((memLp_two_int_sq hb).const_mul _) ((memLp_two_int_sq ha).const_mul _),
    integral_const_mul, integral_const_mul]

private lemma nirenberg_weak_stepA_unif {d : ℕ} {θ Λ M_A M_c M_ζ δ₀ h : ℝ}
    (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hMA : 0 ≤ M_A) (hMζ : 0 ≤ M_ζ)
    (hδ₀_pos : 0 < δ₀) (hh_p : 0 < h) (hh_lt : h < δ₀ / 2)
    {Ω V : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hV : MeasurableSet V)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ A x i j) (volume.restrict Ω))
    (hA_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_bdd : ∀ x ∈ Ω, ∀ ξ η : Fin d → ℝ,
      |matBilin A x ξ η| ≤ Λ * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    (hA_lip : ∀ k : Fin d, ∀ h : ℝ, h ≠ 0 → ∀ x ∈ Ω, shiftDir k h x ∈ Ω →
      ∀ ξ η : Fin d → ℝ,
        |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
          M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_nn : ∀ x, 0 ≤ ζ x)
    (hζ_le : ∀ x, ζ x ≤ 1) (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) (hζ_one : ∀ x ∈ V, ζ x = 1)
    {K : Set (Fin d → ℝ)}
    (hS_comp : IsCompact (tsupport ζ)) (hS_meas : MeasurableSet (tsupport ζ))
    (hK_eq : K = Metric.closedBall (0 : Fin d → ℝ) (δ₀ / 2) + tsupport ζ)
    (hK_comp : IsCompact K) (hK_meas : MeasurableSet K) (hK_sub : K ⊆ Ω)
    {u f grhs : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu_mem : MemLp u 2 (volume.restrict Ω))
    (hg_mem : ∀ j, MemLp (g j) 2 (volume.restrict Ω))
    (hu_weak : ∀ j, HasWeakPartialOn Ω j u (g j))
    (_hf_mem : MemLp f 2 (volume.restrict Ω))
    (hgrhs_mem : MemLp grhs 2 (volume.restrict Ω))
    (hgrhs_sq_le : ∫ x in Ω, grhs x ^ 2 ≤
      2 * (∫ x in Ω, f x ^ 2) + 2 * M_c ^ 2 * (∫ x in Ω, u x ^ 2))
    (hweak_rhs : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x) = ∫ x, grhs x * ψ x)
    (k : Fin d) :
    ∫ x in V, ∑ j : Fin d, (diffQuot k h (g j) x) ^ 2 ≤
      (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, ∑ j : Fin d, g j x ^ 2) +
        (6 / θ) * ((∫ x in Ω, f x ^ 2) + M_c ^ 2 * (∫ x in Ω, u x ^ 2))) := by
  let S : Set (Fin d → ℝ) := tsupport ζ
  have hh : h ≠ 0 := hh_p.ne'
  have hS_sub_K : S ⊆ K := fun x hx ↦
    hK_eq ▸ ⟨0, Metric.mem_closedBall_self (by positivity), x, hx, by abel⟩
  have hS_seg : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, shiftDir k (t * h) x ∈ K :=
    fun x hx t ht ↦ hK_eq ▸ ⟨(t * h) • Pi.single k 1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Pi.norm_single, norm_one,
        mul_one, Real.norm_of_nonneg (mul_nonneg ht.1 hh_p.le)]
      exact (mul_le_of_le_one_left hh_p.le ht.2).trans hh_lt.le, x, hx,
      by unfold shiftDir; abel⟩
  have hS_neg_seg : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, shiftDir k (t * (-h)) x ∈ K :=
    fun x hx t ht ↦ hK_eq ▸ ⟨(t * (-h)) • Pi.single k 1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Pi.norm_single, norm_one,
        mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1, abs_neg,
        abs_of_pos hh_p]
      exact (mul_le_of_le_one_left hh_p.le ht.2).trans hh_lt.le, x, hx,
      by unfold shiftDir; abel⟩
  let w : (Fin d → ℝ) → ℝ := diffQuot k h u
  let gw : Fin d → (Fin d → ℝ) → ℝ := fun j ↦ diffQuot k h (g j)
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * w x
  let gφ : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    ζ x ^ 2 * gw i x + 2 * ζ x * pDeriv i ζ x * w x
  let v : (Fin d → ℝ) → ℝ := fun x ↦ - diffQuot k (-h) φ x
  let gv : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ - diffQuot k (-h) (gφ i) x
  have hφ_ts : tsupport φ ⊆ S := closure_minimal
    (fun x hx ↦ subset_tsupport ζ fun h0 ↦ hx (by dsimp [φ]; simp [h0])) hS_comp.isClosed
  have hφ_cs : IsCompact (tsupport φ) := hS_comp.of_isClosed_subset isClosed_closure hφ_ts
  have hv_ts : tsupport v ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK_comp.isClosed
    by_contra hnot
    apply hx; dsimp [v, diffQuot]
    have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hnot (hS_sub_K (hφ_ts hm))
    have h2 : φ (shiftDir k (-h) x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hs := hS_seg (shiftDir k (-h) x) (hφ_ts hm) 1 ⟨zero_le_one, le_rfl⟩
      have : shiftDir k (1 * h) (shiftDir k (-h) x) = x := by
        unfold shiftDir; simp [add_assoc]
      rw [this] at hs; exact hnot hs
    simp [h1, h2]
  have hv_cs : IsCompact (tsupport v) := hK_comp.of_isClosed_subset isClosed_closure hv_ts
  have hgφ_zero : ∀ i x, x ∉ S → gφ i x = 0 := fun i x hx ↦ by
    simp [gφ, image_eq_zero_of_notMem_tsupport hx]
  have hgv_zero : ∀ i x, x ∉ K → gv i x = 0 := fun i x hx ↦ by
    have h1 : gφ i x = 0 := hgφ_zero i x fun hm ↦ hx (hS_sub_K hm)
    have h2 : gφ i (shiftDir k (-h) x) = 0 := hgφ_zero i _ fun hm ↦ by
      have hs := hS_seg (shiftDir k (-h) x) hm 1 ⟨zero_le_one, le_rfl⟩
      have : shiftDir k (1 * h) (shiftDir k (-h) x) = x := by
        unfold shiftDir; simp [add_assoc]
      rw [this] at hs; exact hx hs
    simp [gv, diffQuot, h1, h2]
  -- Membership in `L²(ℝ^d)` for `φ`, `gφ i`, `v`, `gv i`.
  have hS_w_mem : MemLp w 2 (volume.restrict S) := by
    have h1 := hu_mem.mono_measure (Measure.restrict_mono hζ_sub le_rfl)
    have h2 : MemLp (fun x ↦ u (shiftDir k h x)) 2 (volume.restrict S) :=
      memLp_two_shift_restrict k h hS_meas hΩ.measurableSet
        (fun x hx ↦ hK_sub (by simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩)) hu_mem
    have heq : w = fun x ↦ h⁻¹ * (u (shiftDir k h x) - u x) :=
      funext fun x ↦ by simp [w, diffQuot, div_eq_inv_mul]
    rw [heq]; exact (h2.sub h1).const_mul h⁻¹
  have hS_gw_mem : ∀ j, MemLp (gw j) 2 (volume.restrict S) := fun j ↦ by
    have h1 := (hg_mem j).mono_measure (Measure.restrict_mono hζ_sub le_rfl)
    have h2 : MemLp (fun x ↦ g j (shiftDir k h x)) 2 (volume.restrict S) :=
      memLp_two_shift_restrict k h hS_meas hΩ.measurableSet
        (fun x hx ↦ hK_sub (by simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩)) (hg_mem j)
    have heq : gw j = fun x ↦ h⁻¹ * (g j (shiftDir k h x) - g j x) :=
      funext fun x ↦ by simp [gw, diffQuot, div_eq_inv_mul]
    rw [heq]; exact (h2.sub h1).const_mul h⁻¹
  have hφ_mem : MemLp φ 2 volume := by
    rw [show φ = S.indicator φ from funext fun x ↦ by
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, φ, image_eq_zero_of_notMem_tsupport hx]]
    exact (memLp_indicator_iff_restrict hS_meas).mpr <|
      hS_w_mem.norm.mono' ((hζ.continuous.pow 2).aestronglyMeasurable.mul
        hS_w_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg (hζ_nn x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hζ_nn x, hζ_le x]))
  have hgφ_mem : ∀ i, MemLp (gφ i) 2 volume := fun i ↦ by
    rw [show gφ i = S.indicator (gφ i) from funext fun x ↦ by
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, hgφ_zero i x hx]]
    refine (memLp_indicator_iff_restrict hS_meas).mpr ?_
    have ha : MemLp (fun x ↦ ζ x ^ 2 * gw i x) 2 (volume.restrict S) :=
      (hS_gw_mem i).norm.mono' ((hζ.continuous.pow 2).aestronglyMeasurable.mul
        (hS_gw_mem i).aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg (hζ_nn x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hζ_nn x, hζ_le x]))
    have hb : MemLp (fun x ↦ 2 * ζ x * pDeriv i ζ x * w x) 2 (volume.restrict S) :=
      (hS_w_mem.norm.const_mul (2 * M_ζ)).mono'
        ((((continuous_const.mul hζ.continuous).mul
          (cont_pDeriv hζ i)).aestronglyMeasurable).mul hS_w_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_of_nonneg (hζ_nn x)]
        have hpζ : |pDeriv i ζ x| ≤ M_ζ := by
          have h1 := Finset.single_le_sum (f := fun j : Fin d ↦ pDeriv j ζ x ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hζ_grad x) 2
          dsimp [gradNormSq] at h2
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
          exact (sq_le_sq₀ (abs_nonneg _) hMζ).mp (by rw [sq_abs]; exact h1.trans h2)
        rw [Real.norm_eq_abs (pDeriv i ζ x)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        nlinarith [hζ_nn x, hζ_le x, abs_nonneg (pDeriv i ζ x)])
    exact ha.add hb
  have hv_mem : MemLp v 2 volume := by
    have hsh : MemLp (fun x ↦ φ (shiftDir k (-h) x)) 2 volume :=
      memLp_two_shift_global ((-h) • Pi.single k 1) hφ_mem
    have heq : v = fun x ↦ h⁻¹ * (φ (shiftDir k (-h) x) - φ x) :=
      funext fun x ↦ by simp [v, diffQuot, div_eq_inv_mul]
    rw [heq]; exact (hsh.sub hφ_mem).const_mul h⁻¹
  have hgv_mem : ∀ i, MemLp (gv i) 2 volume := fun i ↦ by
    have hsh : MemLp (fun x ↦ gφ i (shiftDir k (-h) x)) 2 volume :=
      memLp_two_shift_global ((-h) • Pi.single k 1) (hgφ_mem i)
    have heq : gv i = fun x ↦ h⁻¹ * (gφ i (shiftDir k (-h) x) - gφ i x) :=
      funext fun x ↦ by simp [gv, diffQuot, div_eq_inv_mul]
    rw [heq]; exact (hsh.sub (hgφ_mem i)).const_mul h⁻¹
  -- Verify `HasWeakPartialOn univ i v (gv i)`.
  have hφ_weak_univ : ∀ i, HasWeakPartialOn univ i φ (gφ i) := fun i ↦ by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_comp.measure_lt_top⟩
    have hφ_i : Integrable φ volume := by
      rw [show φ = S.indicator φ from funext fun x ↦ by
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, φ, image_eq_zero_of_notMem_tsupport hx]]
      exact (integrable_indicator_iff hS_meas).mpr
        ((hφ_mem.mono_measure Measure.restrict_le_self).integrable one_le_two)
    have hgφ_i : Integrable (gφ i) volume := by
      rw [show gφ i = S.indicator (gφ i) from funext fun x ↦ by
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, hgφ_zero i x hx]]
      exact (integrable_indicator_iff hS_meas).mpr
        (((hgφ_mem i).mono_measure Measure.restrict_le_self).integrable one_le_two)
    refine ⟨hφ_i.integrableOn, hgφ_i.integrableOn, fun ψ hψ hψcs _ ↦ ?_⟩
    -- Product rule with `ζ² ∈ C_c¹(Ω)` reduces `∫ (ζ² w) ∂_i ψ` to `hu_weak i`.
    let η : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * ψ x
    have hη_c1 : ContDiff ℝ 1 η := (hζ.pow 2).mul hψ
    have hη_ts : tsupport η ⊆ S := closure_minimal
      (fun x hx ↦ subset_tsupport ζ fun h0 ↦ hx (by dsimp [η]; rw [h0]; simp)) hS_comp.isClosed
    have hη_cs : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact hS_comp
        ((subset_tsupport η).trans hη_ts)
    have hpd_η : ∀ x, pDeriv i η x = ζ x ^ 2 * pDeriv i ψ x + 2 * ζ x * pDeriv i ζ x * ψ x :=
      fun x ↦ by
        have h1 : HasFDerivAt (fun y ↦ ζ y ^ 2) ((2 * ζ x) • fderiv ℝ ζ x) x := by
          have h := ((hζ.differentiable one_ne_zero x).hasFDerivAt).pow 2
          simpa [Nat.cast_ofNat, pow_one, mul_smul] using h
        have h2 := h1.mul (hψ.differentiable one_ne_zero x).hasFDerivAt
        change fderiv ℝ ((fun y ↦ ζ y ^ 2) * ψ) x (Pi.single i 1) = _
        rw [h2.fderiv]; simp [pDeriv]; ring
    let χ : (Fin d → ℝ) → ℝ := fun x ↦ - diffQuot k (-h) η x
    have hχ_c1 : ContDiff ℝ 1 χ := by
      unfold χ diffQuot shiftDir
      exact (((hη_c1.comp (contDiff_id.add contDiff_const)).sub hη_c1).div_const (-h)).neg
    have hχ_ts : tsupport χ ⊆ K := closure_minimal (fun x hx ↦ by
      by_contra hnot; apply hx; dsimp [χ, diffQuot]
      have h1 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hnot (hS_sub_K (hη_ts hm))
      have h2 : η (shiftDir k (-h) x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have hs := hS_seg (shiftDir k (-h) x) (hη_ts hm) 1 ⟨zero_le_one, le_rfl⟩
        have : shiftDir k (1 * h) (shiftDir k (-h) x) = x := by
          unfold shiftDir; simp [add_assoc]
        rw [this] at hs; exact hnot hs
      simp [h1, h2]) hK_comp.isClosed
    have hχ_cs : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact hK_comp ((subset_tsupport χ).trans hχ_ts)
    have hpd_χ : ∀ x, pDeriv i χ x = - diffQuot k (-h) (pDeriv i η) x := fun x ↦ by
      have := diffQuot_partialDeriv_comm i k (-h) hη_c1 x
      have h1 : pDeriv i (fun y ↦ - diffQuot k (-h) η y) x =
          - pDeriv i (diffQuot k (-h) η) x := by
        change fderiv ℝ (-(diffQuot k (-h) η)) x (Pi.single i 1) = _
        rw [fderiv_neg]; rfl
      change pDeriv i (fun y ↦ - diffQuot k (-h) η y) x = _
      rw [h1, this]
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_comp.measure_lt_top⟩
    have huE_i : Integrable (K.indicator u) volume :=
      (integrable_indicator_iff hK_meas).mpr
        ((hu_mem.mono_measure (Measure.restrict_mono hK_sub le_rfl)).integrable one_le_two)
    have hgE_i : Integrable (K.indicator (g i)) volume :=
      (integrable_indicator_iff hK_meas).mpr
        (((hg_mem i).mono_measure (Measure.restrict_mono hK_sub le_rfl)).integrable one_le_two)
    have hstep1 : ∫ x, φ x * pDeriv i ψ x =
        (∫ x, w x * pDeriv i η x) - (∫ x, w x * (2 * ζ x * pDeriv i ζ x * ψ x)) := by
      have h1 : Integrable (fun x ↦ w x * pDeriv i η x) volume := by
        rw [show (fun x ↦ w x * pDeriv i η x) = S.indicator fun x ↦ w x * pDeriv i η x from
          funext fun x ↦ by
            by_cases hx : x ∈ S
            · simp [hx]
            · simp [hx, pDeriv_zero_of_notMem_tsupport i fun hm ↦ hx (hη_ts hm)]]
        have hpη_m : MemLp (pDeriv i η) 2 (volume.restrict S) :=
          memLp_two_of_cont_isCompact hS_comp (cont_pDeriv hη_c1 i).continuousOn
        exact (integrable_indicator_iff hS_meas).mpr <|
          ((memLp_two_int_sq hS_w_mem).add (memLp_two_int_sq hpη_m)).mono'
            (hS_w_mem.aestronglyMeasurable.mul hpη_m.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (|w x| - |pDeriv i η x|),
                sq_abs (w x), sq_abs (pDeriv i η x)])
      have h2 : Integrable (fun x ↦ w x * (2 * ζ x * pDeriv i ζ x * ψ x)) volume := by
        rw [show (fun x ↦ w x * (2 * ζ x * pDeriv i ζ x * ψ x)) =
            S.indicator fun x ↦ w x * (2 * ζ x * pDeriv i ζ x * ψ x) from funext fun x ↦ by
              by_cases hx : x ∈ S
              · simp [hx]
              · simp [hx, image_eq_zero_of_notMem_tsupport hx]]
        have hcm : MemLp (fun x ↦ 2 * ζ x * pDeriv i ζ x * ψ x) 2 (volume.restrict S) :=
          memLp_two_of_cont_isCompact hS_comp
            ((((continuous_const.mul hζ.continuous).mul (cont_pDeriv hζ i)).mul
              hψ.continuous).continuousOn)
        exact (integrable_indicator_iff hS_meas).mpr <|
          ((memLp_two_int_sq hS_w_mem).add (memLp_two_int_sq hcm)).mono'
            (hS_w_mem.aestronglyMeasurable.mul hcm.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (|w x| - |2 * ζ x * pDeriv i ζ x * ψ x|),
                sq_abs (w x), sq_abs (2 * ζ x * pDeriv i ζ x * ψ x)])
      calc ∫ x, φ x * pDeriv i ψ x
          = ∫ x, (w x * pDeriv i η x - w x * (2 * ζ x * pDeriv i ζ x * ψ x)) :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by
              dsimp [φ]; rw [hpd_η x]; ring)
        _ = (∫ x, w x * pDeriv i η x) - (∫ x, w x * (2 * ζ x * pDeriv i ζ x * ψ x)) :=
            integral_sub h1 h2
    have hstep2 : ∫ x, w x * pDeriv i η x = - ∫ x, gw i x * η x := by
      obtain ⟨Mη, hMη⟩ :=
        hS_comp.exists_bound_of_continuousOn (cont_pDeriv hη_c1 i).continuousOn
      have hMη_le : ∀ x, ‖pDeriv i η x‖ ≤ max Mη 0 := fun x ↦ by
        by_cases hx : x ∈ S
        · exact (hMη x hx).trans (le_max_left _ _)
        · rw [pDeriv_zero_of_notMem_tsupport i fun hm ↦ hx (hη_ts hm), norm_zero]
          exact le_max_right _ _
      have hsh_eq : ∫ x, w x * pDeriv i η x =
          ∫ x, diffQuot k h (K.indicator u) x * pDeriv i η x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ S
          · have h0 : x ∈ K := hS_sub_K hx
            have h1 : shiftDir k h x ∈ K := by
              simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩
            simp [w, diffQuot, h0, h1]
          · simp [pDeriv_zero_of_notMem_tsupport i fun hm ↦ hx (hη_ts hm)])
      have hsh_g : ∫ x, gw i x * η x =
          ∫ x, diffQuot k h (K.indicator (g i)) x * η x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ S
          · have h0 : x ∈ K := hS_sub_K hx
            have h1 : shiftDir k h x ∈ K := by
              simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩
            simp [gw, diffQuot, h0, h1]
          · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_ts hm)])
      have hsh_u : Integrable (fun x ↦ K.indicator u (shiftDir k h x)) volume := by
        have hmp := MeasureTheory.measurePreserving_add_right volume (h • Pi.single k (1 : ℝ))
        exact (hmp.integrable_comp_emb (g := K.indicator u)
          (MeasurableEquiv.addRight _).measurableEmbedding).mpr huE_i
      have hi_a : Integrable (fun x ↦ K.indicator u (shiftDir k h x) * pDeriv i η x) volume :=
        (hsh_u.norm.const_mul (max Mη 0)).mono'
          (hsh_u.aestronglyMeasurable.mul (cont_pDeriv hη_c1 i).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMη_le x) (norm_nonneg _))
      have hi_b : Integrable (fun x ↦ K.indicator u x * pDeriv i η x) volume :=
        (huE_i.norm.const_mul (max Mη 0)).mono'
          (huE_i.aestronglyMeasurable.mul (cont_pDeriv hη_c1 i).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMη_le x) (norm_nonneg _))
      obtain ⟨Mη0, hMη0⟩ := hS_comp.exists_bound_of_continuousOn hη_c1.continuous.continuousOn
      have hMη0_le : ∀ x, ‖η x‖ ≤ max Mη0 0 := fun x ↦ by
        by_cases hx : x ∈ S
        · exact (hMη0 x hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_ts hm), norm_zero]
          exact le_max_right _ _
      have hsh_g_i : Integrable (fun x ↦ K.indicator (g i) (shiftDir k h x)) volume := by
        have hmp := MeasureTheory.measurePreserving_add_right volume (h • Pi.single k (1 : ℝ))
        exact (hmp.integrable_comp_emb (g := K.indicator (g i))
          (MeasurableEquiv.addRight _).measurableEmbedding).mpr hgE_i
      have hi_c : Integrable (fun x ↦ K.indicator (g i) (shiftDir k h x) * η x) volume :=
        (hsh_g_i.norm.const_mul (max Mη0 0)).mono'
          (hsh_g_i.aestronglyMeasurable.mul hη_c1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMη0_le x) (norm_nonneg _))
      have hi_d : Integrable (fun x ↦ K.indicator (g i) x * η x) volume :=
        (hgE_i.norm.const_mul (max Mη0 0)).mono'
          (hgE_i.aestronglyMeasurable.mul hη_c1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMη0_le x) (norm_nonneg _))
      rw [hsh_eq, diffQuot_ibp k hh hi_a hi_b, hsh_g, diffQuot_ibp k hh hi_c hi_d, neg_neg]
      rw [show (fun x ↦ K.indicator u x * diffQuot k (-h) (pDeriv i η) x) =
          fun x ↦ - (u x * pDeriv i χ x) from funext fun x ↦ by
            by_cases hx : x ∈ K
            · rw [Set.indicator_of_mem hx, hpd_χ x]; ring
            · have h1 : pDeriv i η x = 0 :=
                pDeriv_zero_of_notMem_tsupport i fun hm ↦ hx (hS_sub_K (hη_ts hm))
              have h2 : pDeriv i η (shiftDir k (-h) x) = 0 :=
                pDeriv_zero_of_notMem_tsupport i fun hm ↦ by
                  have hs := hS_seg (shiftDir k (-h) x) (hη_ts hm) 1 ⟨zero_le_one, le_rfl⟩
                  have : shiftDir k (1 * h) (shiftDir k (-h) x) = x := by
                    unfold shiftDir; simp [add_assoc]
                  rw [this] at hs; exact hx hs
              rw [Set.indicator_of_notMem hx, hpd_χ x]
              simp [diffQuot, h1, h2],
          integral_neg, neg_neg,
          (hu_weak i).2.2 χ hχ_c1 hχ_cs (hχ_ts.trans hK_sub)]
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K
        · simp [χ, Set.indicator_of_mem hx]
        · dsimp only
          have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχ_ts hm)
          have hd0 : diffQuot k (-h) η x = 0 := by dsimp [χ] at h0; linarith
          rw [h0, hd0]; simp)
    have hstep3 : ∫ x, gφ i x * ψ x =
        (∫ x, gw i x * η x) + (∫ x, w x * (2 * ζ x * pDeriv i ζ x * ψ x)) := by
      have h1 : Integrable (fun x ↦ gw i x * η x) volume := by
        rw [show (fun x ↦ gw i x * η x) = S.indicator fun x ↦ gw i x * η x from
          funext fun x ↦ by
            by_cases hx : x ∈ S
            · simp [hx]
            · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_ts hm)]]
        have hη_m : MemLp η 2 (volume.restrict S) :=
          (memLp_two_of_cont_isCompact hS_comp hη_c1.continuous.continuousOn)
        exact (integrable_indicator_iff hS_meas).mpr <|
          ((memLp_two_int_sq (hS_gw_mem i)).add (memLp_two_int_sq hη_m)).mono'
            ((hS_gw_mem i).aestronglyMeasurable.mul hη_m.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (|gw i x| - |η x|), sq_abs (gw i x), sq_abs (η x)])
      have h2 : Integrable (fun x ↦ w x * (2 * ζ x * pDeriv i ζ x * ψ x)) volume := by
        rw [show (fun x ↦ w x * (2 * ζ x * pDeriv i ζ x * ψ x)) =
            S.indicator fun x ↦ w x * (2 * ζ x * pDeriv i ζ x * ψ x) from funext fun x ↦ by
              by_cases hx : x ∈ S
              · simp [hx]
              · simp [hx, image_eq_zero_of_notMem_tsupport hx]]
        have hcm : MemLp (fun x ↦ 2 * ζ x * pDeriv i ζ x * ψ x) 2 (volume.restrict S) :=
          memLp_two_of_cont_isCompact hS_comp
            ((((continuous_const.mul hζ.continuous).mul (cont_pDeriv hζ i)).mul
              hψ.continuous).continuousOn)
        exact (integrable_indicator_iff hS_meas).mpr <|
          ((memLp_two_int_sq hS_w_mem).add (memLp_two_int_sq hcm)).mono'
            (hS_w_mem.aestronglyMeasurable.mul hcm.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (|w x| - |2 * ζ x * pDeriv i ζ x * ψ x|),
                sq_abs (w x), sq_abs (2 * ζ x * pDeriv i ζ x * ψ x)])
      calc ∫ x, gφ i x * ψ x
          = ∫ x, (gw i x * η x + w x * (2 * ζ x * pDeriv i ζ x * ψ x)) :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [gφ, η]; ring)
        _ = (∫ x, gw i x * η x) + (∫ x, w x * (2 * ζ x * pDeriv i ζ x * ψ x)) :=
            integral_add h1 h2
    linarith
  have hv_weak_univ : ∀ i, HasWeakPartialOn univ i v (gv i) := fun i ↦ by
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK_comp.measure_lt_top⟩
    have hv_i : Integrable v volume := by
      rw [show v = K.indicator v from funext fun x ↦ by
        by_cases hx : x ∈ K
        · simp [hx]
        · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hv_ts hm)]]
      exact (integrable_indicator_iff hK_meas).mpr
        ((hv_mem.mono_measure Measure.restrict_le_self).integrable one_le_two)
    have hgv_i : Integrable (gv i) volume := by
      rw [show gv i = K.indicator (gv i) from funext fun x ↦ by
        by_cases hx : x ∈ K
        · simp [hx]
        · simp [hx, hgv_zero i x hx]]
      exact (integrable_indicator_iff hK_meas).mpr
        (((hgv_mem i).mono_measure Measure.restrict_le_self).integrable one_le_two)
    refine ⟨hv_i.integrableOn, hgv_i.integrableOn, fun ψ hψ hψcs _ ↦ ?_⟩
    obtain ⟨M1, hM1⟩ := hψcs.isCompact.exists_bound_of_continuousOn hψ.continuous.continuousOn
    obtain ⟨M2, hM2⟩ :=
      hψcs.isCompact.exists_bound_of_continuousOn (cont_pDeriv hψ i).continuousOn
    have h1_le : ∀ x, ‖ψ x‖ ≤ max M1 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · exact (hM1 x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    have h2_le : ∀ x, ‖pDeriv i ψ x‖ ≤ max M2 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · exact (hM2 x hx).trans (le_max_left _ _)
      · rw [pDeriv_zero_of_notMem_tsupport i hx, norm_zero]; exact le_max_right _ _
    have hφ_int : Integrable φ volume := integrableOn_univ.mp (hφ_weak_univ i).1
    have hgφ_int : Integrable (gφ i) volume := integrableOn_univ.mp (hφ_weak_univ i).2.1
    have hsh_φ : Integrable (fun x ↦ φ (shiftDir k (-h) x)) volume := by
      have hmp := MeasureTheory.measurePreserving_add_right volume ((-h) • Pi.single k (1 : ℝ))
      exact (hmp.integrable_comp_emb (g := φ)
        (MeasurableEquiv.addRight _).measurableEmbedding).mpr hφ_int
    have hsh_gφ : Integrable (fun x ↦ gφ i (shiftDir k (-h) x)) volume := by
      have hmp := MeasureTheory.measurePreserving_add_right volume ((-h) • Pi.single k (1 : ℝ))
      exact (hmp.integrable_comp_emb (g := gφ i)
        (MeasurableEquiv.addRight _).measurableEmbedding).mpr hgφ_int
    have hl : ∫ x, v x * pDeriv i ψ x = ∫ x, φ x * diffQuot k h (pDeriv i ψ) x := by
      rw [show (fun x ↦ v x * pDeriv i ψ x) = fun x ↦ - (diffQuot k (-h) φ x * pDeriv i ψ x)
        from funext fun x ↦ by dsimp [v]; ring, integral_neg,
        diffQuot_ibp k (neg_ne_zero.mpr hh)
          ((hsh_φ.norm.const_mul (max M2 0)).mono'
            (hsh_φ.aestronglyMeasurable.mul (cont_pDeriv hψ i).aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (h2_le x) (norm_nonneg _)))
          ((hφ_int.norm.const_mul (max M2 0)).mono'
            (hφ_int.aestronglyMeasurable.mul (cont_pDeriv hψ i).aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (h2_le x) (norm_nonneg _))), neg_neg, neg_neg]
    have hr : - ∫ x, gv i x * ψ x = - ∫ x, gφ i x * diffQuot k h ψ x := by
      congr 1
      rw [show (fun x ↦ gv i x * ψ x) = fun x ↦ - (diffQuot k (-h) (gφ i) x * ψ x)
        from funext fun x ↦ by dsimp [gv]; ring, integral_neg,
        diffQuot_ibp k (neg_ne_zero.mpr hh)
          ((hsh_gφ.norm.const_mul (max M1 0)).mono'
            (hsh_gφ.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (h1_le x) (norm_nonneg _)))
          ((hgφ_int.norm.const_mul (max M1 0)).mono'
            (hgφ_int.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (h1_le x) (norm_nonneg _))), neg_neg]
      simp only [neg_neg]
    have hd_c1 : ContDiff ℝ 1 (diffQuot k h ψ) := by
      unfold diffQuot shiftDir
      exact ((hψ.comp (contDiff_id.add contDiff_const)).sub hψ).div_const h
    have hd_cs : HasCompactSupport (diffQuot k h ψ) :=
      HasCompactSupport.of_support_subset_isCompact
        ((Metric.closedBall (0 : Fin d → ℝ) |h| + tsupport ψ) |> fun _ ↦
          (isCompact_closedBall (0 : Fin d → ℝ) |h|).add hψcs.isCompact)
        fun x hx ↦ by
          by_contra hnot; apply hx; dsimp [diffQuot]
          have h1 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot ⟨0, Metric.mem_closedBall_self (abs_nonneg h), x, hm, by abel⟩
          have h2 : ψ (shiftDir k h x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot ⟨-(h • Pi.single k 1), by
              rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
                Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs],
              shiftDir k h x, hm, by unfold shiftDir; abel⟩
          simp [h1, h2]
    rw [hl, hr, show diffQuot k h (pDeriv i ψ) = pDeriv i (diffQuot k h ψ) from
      funext fun x ↦ (diffQuot_partialDeriv_comm i k h hψ x).symm]
    exact (hφ_weak_univ i).2.2 (diffQuot k h ψ) hd_c1 hd_cs (subset_univ _)
  -- Apply the weak PDE to `v ∈ H¹₀(Ω)` via `weak_pde_test_h1`.
  have htest : ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ gv i x) = ∫ x, grhs x * v x :=
    weak_pde_test_h1 hΩ hΛ hA_meas hA_bdd hg_mem hgrhs_mem hweak_rhs hv_cs
      (hv_ts.trans hK_sub) hv_mem hgv_mem (fun i x hx ↦ hgv_zero i x fun hm ↦ hx (hK_sub hm))
      hv_weak_univ
  -- Discrete IBP on the bilinear form: `∫ A g · gv = ∫ D_k^h (A g) · gφ`.
  let L_int : (Fin d → ℝ) → ℝ := fun x ↦
    ∑ i : Fin d, diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x * gφ i x
  have hFi_Ω : ∀ i : Fin d,
      MemLp (fun y ↦ ∑ j : Fin d, A y i j * g j y) 2 (volume.restrict Ω) := fun i ↦ by
    have hsm : AEStronglyMeasurable (fun y ↦ ∑ j : Fin d, A y i j * g j y)
        (volume.restrict Ω) :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (hA_meas i j).mul (hg_mem j).aestronglyMeasurable
    have hdom : IntegrableOn (fun x ↦
        Λ ^ 2 * ∑ j : Fin d, g j x ^ 2) Ω volume :=
      (integrable_finsetSum _ fun j _ ↦ memLp_two_int_sq (hg_mem j)).const_mul (Λ ^ 2)
    refine (memLp_two_iff_int_sq hsm).mpr (hdom.mono' (hsm.pow 2)
      ((ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hbd := hA_bdd x hx (fun j ↦ g j x) (Pi.single i 1)
        have heq : matBilin A x (fun j ↦ g j x) (Pi.single i 1) =
            ∑ j : Fin d, A x i j * g j x := by simp [matBilin, Pi.single_apply]
        have hn : Real.sqrt (∑ l : Fin d,
            (Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) l) ^ 2) = 1 := by
          rw [show (∑ l : Fin d,
              (Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) l) ^ 2) = 1 by
            simp [Pi.single_apply]]
          exact Real.sqrt_one
        rw [heq, hn, mul_one] at hbd
        have h2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
        rwa [sq_abs, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (g j x))] at h2)))
  have hFi_dq_S : ∀ i : Fin d,
      MemLp (diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y)) 2
        (volume.restrict S) := fun i ↦ by
    have h1 := (hFi_Ω i).mono_measure (Measure.restrict_mono hζ_sub le_rfl)
    have h2 := memLp_two_shift_restrict k h hS_meas hΩ.measurableSet
      (fun x hx ↦ hK_sub (by simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩)) (hFi_Ω i)
    have heq : diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) =
        fun x ↦ h⁻¹ * ((∑ j : Fin d, A (shiftDir k h x) i j * g j (shiftDir k h x)) -
          (∑ j : Fin d, A x i j * g j x)) :=
      funext fun x ↦ by simp [diffQuot, div_eq_inv_mul]
    rw [heq]; exact (h2.sub h1).const_mul h⁻¹
  have hbilin_ibp : ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ gv i x) = ∫ x, L_int x := by
    have hterm : ∀ i : Fin d,
        ∫ x, (∑ j : Fin d, A x i j * g j x) * gv i x =
          ∫ x, diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x * gφ i x := fun i ↦ by
      let Fi : (Fin d → ℝ) → ℝ := fun y ↦ ∑ j : Fin d, A y i j * g j y
      have hFi_K : MemLp Fi 2 (volume.restrict K) :=
        (hFi_Ω i).mono_measure (Measure.restrict_mono hK_sub le_rfl)
      have hgφ_sh :
          Integrable (fun x ↦ K.indicator Fi x * gφ i (shiftDir k (-h) x)) volume := by
        have hsh := memLp_two_shift_global ((-h) • Pi.single k 1) (hgφ_mem i)
        have hFiE := (memLp_indicator_iff_restrict hK_meas).mpr hFi_K
        exact ((memLp_two_int_sq hFiE).add (memLp_two_int_sq hsh)).mono'
          (hFiE.aestronglyMeasurable.mul hsh.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply, shiftDir]
            nlinarith [sq_nonneg (|K.indicator Fi x| - |gφ i (x + (-h) • Pi.single k 1)|),
              sq_abs (K.indicator Fi x), sq_abs (gφ i (x + (-h) • Pi.single k 1))])
      have hgφ_0 : Integrable (fun x ↦ K.indicator Fi x * gφ i x) volume := by
        have hFiE := (memLp_indicator_iff_restrict hK_meas).mpr hFi_K
        exact ((memLp_two_int_sq hFiE).add (memLp_two_int_sq (hgφ_mem i))).mono'
          (hFiE.aestronglyMeasurable.mul (hgφ_mem i).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|K.indicator Fi x| - |gφ i x|),
              sq_abs (K.indicator Fi x), sq_abs (gφ i x)])
      have h1 : ∫ x, Fi x * gv i x = - ∫ x, K.indicator Fi x * diffQuot k (-h) (gφ i) x := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ K
          · simp [hx, gv]
          · simp [hx, hgv_zero i x hx])
      have h2 : ∫ x, diffQuot k h Fi x * gφ i x =
          ∫ x, diffQuot k h (K.indicator Fi) x * gφ i x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ S
          · have h0 : x ∈ K := hS_sub_K hx
            have h1' : shiftDir k h x ∈ K := by
              simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩
            simp [diffQuot, h0, h1']
          · simp [hgφ_zero i x hx])
      rw [h1, h2]
      have hsh_pair := (MeasureTheory.measurePreserving_add_right volume
        (h • Pi.single k (1 : ℝ))).integrable_comp_emb
        (g := fun x ↦ K.indicator Fi x * gφ i (shiftDir k (-h) x))
        (MeasurableEquiv.addRight _).measurableEmbedding |>.mpr hgφ_sh
      have hi_a : Integrable (fun x ↦ K.indicator Fi (shiftDir k h x) * gφ i x) volume :=
        hsh_pair.congr (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply, MeasurableEquiv.coe_addRight, shiftDir]
          congr 2; simp [add_assoc])
      exact (diffQuot_ibp k hh hi_a hgφ_0).symm
    have hsum_l : ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ gv i x) =
        ∑ i : Fin d, ∫ x, (∑ j : Fin d, A x i j * g j x) * gv i x := by
      rw [show (fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ gv i x)) =
        fun x ↦ ∑ i : Fin d, (∑ j : Fin d, A x i j * g j x) * gv i x from
          funext fun x ↦ by simp [matBilin, Finset.sum_mul]]
      refine integral_finsetSum _ fun i _ ↦ ?_
      rw [show (fun x ↦ (∑ j : Fin d, A x i j * g j x) * gv i x) =
        K.indicator fun x ↦ (∑ j : Fin d, A x i j * g j x) * gv i x from
          funext fun x ↦ by by_cases hx : x ∈ K <;> simp [hx, hgv_zero i x]]
      refine (integrable_indicator_iff hK_meas).mpr ?_
      have hFi_K := (hFi_Ω i).mono_measure (Measure.restrict_mono hK_sub le_rfl)
      have hgvi : MemLp (gv i) 2 (volume.restrict K) :=
        (hgv_mem i).mono_measure Measure.restrict_le_self
      exact ((memLp_two_int_sq hFi_K).add (memLp_two_int_sq hgvi)).mono'
        (hFi_K.aestronglyMeasurable.mul hgvi.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|∑ j, A x i j * g j x| - |gv i x|),
            sq_abs (∑ j, A x i j * g j x), sq_abs (gv i x)])
    have hsum_r : ∫ x, L_int x =
        ∑ i : Fin d, ∫ x, diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x * gφ i x := by
      refine integral_finsetSum _ fun i _ ↦ ?_
      rw [show (fun x ↦ diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x * gφ i x) =
        S.indicator fun x ↦ diffQuot k h (fun y ↦ ∑ j : Fin d, A y i j * g j y) x * gφ i x from
          funext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hgφ_zero i x]]
      refine (integrable_indicator_iff hS_meas).mpr ?_
      have hFi_S := hFi_dq_S i
      have hgφi : MemLp (gφ i) 2 (volume.restrict S) :=
        (hgφ_mem i).mono_measure Measure.restrict_le_self
      exact ((memLp_two_int_sq hFi_S).add (memLp_two_int_sq hgφi)).mono'
        (hFi_S.aestronglyMeasurable.mul hgφi.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|diffQuot k h (fun y ↦ ∑ j, A y i j * g j y) x| - |gφ i x|),
            sq_abs (diffQuot k h (fun y ↦ ∑ j, A y i j * g j y) x), sq_abs (gφ i x)])
    rw [hsum_l, hsum_r]; exact Finset.sum_congr rfl fun i _ ↦ hterm i
  -- Same pointwise ellipticity + Cauchy–Schwarz + Young estimate as `nirenberg_h2_interior_le`.
  set C_u : ℝ := 3 * M_A ^ 2 / (2 * θ) + M_A ^ 2
  set C_w : ℝ := 6 * Λ ^ 2 * M_ζ ^ 2 / θ + M_ζ ^ 2
  have hpw_lhs : ∀ x,
      (2 * θ / 3) * (ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) ≤
        L_int x + S.indicator (fun y ↦ C_u * (∑ j : Fin d, g j y ^ 2) + C_w * w y ^ 2) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hxΩ : x ∈ Ω := hζ_sub hx
      have hxhΩ : shiftDir k h x ∈ Ω :=
        hK_sub (by simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩)
      exact nirenberg_weak_ptwise hθ hΛ hMA hMζ hh k hA_ell hA_bdd hA_lip
        hζ_nn hζ_le hζ_grad g w x hxΩ hxhΩ
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
      dsimp [L_int]; simp [hζ0, hgφ_zero _ x hx]
  -- Bound `∫ grhs * v` via Young + `diffQuot_l2_le_weak` on `φ`.
  have h_ζw_int : Integrable (fun x ↦ ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) volume := by
    rw [show (fun x ↦ ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) =
      S.indicator fun x ↦ ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2 from funext fun x ↦ by
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, image_eq_zero_of_notMem_tsupport hx]]
    refine (integrable_indicator_iff hS_meas).mpr ?_
    refine (integrable_finsetSum _ fun j _ ↦ (memLp_two_int_sq (hS_gw_mem j))).mono'
      ((hζ.continuous.pow 2).aestronglyMeasurable.mul
        (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
          (hS_gw_mem j).aestronglyMeasurable.pow 2))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by nlinarith [hζ_nn x, hζ_le x]))
  have h_gv_le : ∫ x, grhs x * v x ≤
      (θ / 6) * (∫ x, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) +
      (2 * θ * M_ζ ^ 2 / 3) * (∫ x in S, w x ^ 2) +
      (3 / θ) * (∫ x in K, grhs x ^ 2) := by
    have hv_eq_K : ∫ x, grhs x * v x = ∫ x in K, grhs x * v x := by
      rw [← integral_indicator hK_meas]; congr 1; funext x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hv_ts hm), mul_zero]
    have hgrhs_K := hgrhs_mem.mono_measure (Measure.restrict_mono hK_sub le_rfl)
    have hv_K : MemLp v 2 (volume.restrict K) :=
      hv_mem.mono_measure Measure.restrict_le_self
    have hK_bd : ∫ x in K, grhs x * v x ≤
        (θ / 12) * (∫ x, v x ^ 2) + (3 / θ) * (∫ x in K, grhs x ^ 2) :=
      (setIntegral_mul_le_young hθ hK_meas hgrhs_K hv_K).trans
        (add_le_add (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (memLp_two_int_sq hv_mem)
            (Eventually.of_forall fun _ ↦ sq_nonneg _))
          (show 0 ≤ θ / 12 by linarith)) le_rfl)
    -- Apply `diffQuot_l2_le_weak` to `φ` on `K`.
    have hv_l2 : ∫ x, v x ^ 2 ≤ ∫ x, gφ k x ^ 2 := by
      have hveq : ∫ x, v x ^ 2 = ∫ x in K, (diffQuot k (-h) φ x) ^ 2 := by
        rw [← integral_indicator hK_meas]; congr 1; funext x
        by_cases hx : x ∈ K
        · simp [hx, v]
        · have h0 : v x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hv_ts hm)
          simp [hx, h0]
      rw [hveq]
      exact (diffQuot_l2_le_weak k (neg_ne_zero.mpr hh) isOpen_univ hK_comp
        (fun _ _ _ _ ↦ trivial) (hφ_weak_univ k)
        (hφ_mem.mono_measure (by simp)) ((hgφ_mem k).mono_measure (by simp))).2.trans_eq
        (by simp)
    have hgφ_bd : ∫ x, gφ k x ^ 2 ≤
        2 * (∫ x, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) +
        (8 * M_ζ ^ 2) * (∫ x in S, w x ^ 2) := by
      have h_ind_int : Integrable (S.indicator fun y ↦ 8 * M_ζ ^ 2 * w y ^ 2) volume :=
        (integrable_indicator_iff hS_meas).mpr ((memLp_two_int_sq hS_w_mem).const_mul _)
      have hm := integral_mono (memLp_two_int_sq (hgφ_mem k))
        ((h_ζw_int.const_mul 2).add h_ind_int) fun x ↦ by
        dsimp only [Pi.add_apply]
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          have hζ2_le : ζ x ^ 2 ≤ 1 := by nlinarith [hζ_nn x, hζ_le x]
          have h1 : (ζ x ^ 2 * gw k x) ^ 2 ≤ ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2 := by
            have ha : gw k x ^ 2 ≤ ∑ j : Fin d, gw j x ^ 2 :=
              Finset.single_le_sum (f := fun j : Fin d ↦ gw j x ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
            calc (ζ x ^ 2 * gw k x) ^ 2
                = ζ x ^ 2 * (ζ x ^ 2 * gw k x ^ 2) := by ring
              _ ≤ ζ x ^ 2 * (1 * ∑ j : Fin d, gw j x ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hζ2_le ha (sq_nonneg _) zero_le_one) (sq_nonneg _)
              _ = ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2 := by ring
          have h2 : (2 * ζ x * pDeriv k ζ x * w x) ^ 2 ≤ 4 * M_ζ ^ 2 * w x ^ 2 := by
            have hns : gradNormSq ζ x ≤ M_ζ ^ 2 := by
              have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hζ_grad x) 2
              dsimp [gradNormSq] at hsq
              rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
            have hb : pDeriv k ζ x ^ 2 ≤ M_ζ ^ 2 :=
              (Finset.single_le_sum (f := fun j : Fin d ↦ pDeriv j ζ x ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans hns
            calc (2 * ζ x * pDeriv k ζ x * w x) ^ 2
                = 4 * ζ x ^ 2 * pDeriv k ζ x ^ 2 * w x ^ 2 := by ring
              _ ≤ 4 * 1 * M_ζ ^ 2 * w x ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (mul_le_mul_of_nonneg_left hζ2_le (by norm_num))
                      hb (sq_nonneg _) (by norm_num)) (sq_nonneg _)
              _ = 4 * M_ζ ^ 2 * w x ^ 2 := by ring
          dsimp [gφ]
          have hab : (ζ x ^ 2 * gw k x + 2 * ζ x * pDeriv k ζ x * w x) ^ 2 ≤
              2 * (ζ x ^ 2 * gw k x) ^ 2 + 2 * (2 * ζ x * pDeriv k ζ x * w x) ^ 2 := by
            linarith only [sq_nonneg (ζ x ^ 2 * gw k x - 2 * ζ x * pDeriv k ζ x * w x)]
          linarith only [hab, h1, h2]
        · rw [Set.indicator_of_notMem hx, add_zero, hgφ_zero k x hx]
          exact (zero_pow two_ne_zero).le.trans
            (mul_nonneg (by norm_num)
              (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      have hsum_eq : ∫ x, (2 * (ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) +
            S.indicator (fun y ↦ 8 * M_ζ ^ 2 * w y ^ 2) x) =
          2 * (∫ x, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) +
          (8 * M_ζ ^ 2) * (∫ x in S, w x ^ 2) := by
        rw [integral_add (h_ζw_int.const_mul 2) h_ind_int, integral_const_mul,
          integral_indicator hS_meas, integral_const_mul]
      exact hm.trans_eq hsum_eq
    rw [hv_eq_K]
    have hθ12 : 0 ≤ θ / 12 := div_nonneg hθ.le (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (hv_l2.trans hgφ_bd) hθ12
    have h1 := hK_bd.trans (add_le_add hmul le_rfl)
    refine h1.trans_eq ?_; ring
  -- Combine pointwise bound + `hbilin_ibp` + `htest` + `h_gv_le` + `diffQuot_l2_le_weak`.
  have h_L_int : Integrable L_int volume := by
    rw [show L_int = S.indicator L_int from funext fun x ↦ by
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, L_int, hgφ_zero _ x hx]]
    exact (integrable_indicator_iff hS_meas).mpr <|
      integrable_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦ by
        have hFi_S := hFi_dq_S i
        have hgφi : MemLp (gφ i) 2 (volume.restrict S) :=
          (hgφ_mem i).mono_measure Measure.restrict_le_self
        exact ((memLp_two_int_sq hFi_S).add (memLp_two_int_sq hgφi)).mono'
          (hFi_S.aestronglyMeasurable.mul hgφi.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|diffQuot k h (fun y ↦ ∑ j, A y i j * g j y) x| - |gφ i x|),
              sq_abs (diffQuot k h (fun y ↦ ∑ j, A y i j * g j y) x), sq_abs (gφ i x)])
  have hgu_S_int : IntegrableOn (fun y ↦ ∑ j : Fin d, g j y ^ 2) S volume :=
    integrable_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
      (memLp_two_int_sq ((hg_mem j).mono_measure (Measure.restrict_mono hζ_sub le_rfl)))
  have h_ind_int : Integrable
      (S.indicator fun y ↦ C_u * (∑ j : Fin d, g j y ^ 2) + C_w * w y ^ 2) volume :=
    (integrable_indicator_iff hS_meas).mpr
      ((hgu_S_int.const_mul C_u).add ((memLp_two_int_sq hS_w_mem).const_mul C_w))
  have hmain := integral_mono (h_ζw_int.const_mul (2 * θ / 3)) (h_L_int.add h_ind_int) hpw_lhs
  dsimp only [Pi.add_apply] at hmain
  rw [integral_const_mul, integral_add h_L_int h_ind_int, ← hbilin_ibp, htest,
    integral_indicator hS_meas,
    integral_add (hgu_S_int.const_mul C_u) ((memLp_two_int_sq hS_w_mem).const_mul C_w),
    integral_const_mul, integral_const_mul] at hmain
  have hgu_S_le : ∫ y in S, ∑ j : Fin d, g j y ^ 2 ≤ ∫ y in Ω, ∑ j : Fin d, g j y ^ 2 :=
    setIntegral_mono_set (integrable_finsetSum _ fun j _ ↦ (memLp_two_int_sq (hg_mem j)))
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Eventually.of_forall hζ_sub)
  have hw_S_le : ∫ y in S, w y ^ 2 ≤ ∫ y in Ω, ∑ j : Fin d, g j y ^ 2 :=
    (diffQuot_l2_le_weak k hh hΩ hS_comp (fun x hx t ht ↦ hK_sub (hS_seg x hx t ht))
      (hu_weak k) hu_mem (hg_mem k)).2.trans
      (setIntegral_mono_on (memLp_two_int_sq (hg_mem k))
        (integrable_finsetSum _ fun j _ ↦ (memLp_two_int_sq (hg_mem j)))
        hΩ.measurableSet fun x _ ↦
          Finset.single_le_sum (f := fun j : Fin d ↦ g j x ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
  have hgrhs_K_le : ∫ y in K, grhs y ^ 2 ≤
      2 * (∫ y in Ω, f y ^ 2) + 2 * M_c ^ 2 * (∫ y in Ω, u y ^ 2) :=
    (setIntegral_mono_set (memLp_two_int_sq hgrhs_mem)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hK_sub)).trans hgrhs_sq_le
  have hhalf : (θ / 2) * (∫ x, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2) ≤
      nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, ∑ j : Fin d, g j x ^ 2) +
      (6 / θ) * ((∫ x in Ω, f x ^ 2) + M_c ^ 2 * (∫ x in Ω, u x ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hgu_S_le (show 0 ≤ C_u by dsimp [C_u]; positivity)
    have h2 := mul_le_mul_of_nonneg_left hw_S_le
      (show 0 ≤ C_w + 2 * θ * M_ζ ^ 2 / 3 by dsimp [C_w]; positivity)
    have h3 := mul_le_mul_of_nonneg_left hgrhs_K_le (show 0 ≤ 3 / θ by positivity)
    rw [show 3 / θ * (2 * (∫ y in Ω, f y ^ 2) + 2 * M_c ^ 2 * (∫ y in Ω, u y ^ 2)) =
      6 / θ * ((∫ y in Ω, f y ^ 2) + M_c ^ 2 * (∫ y in Ω, u y ^ 2)) by ring] at h3
    have hconst : nirenbergInteriorConst θ Λ M_A M_ζ = C_u + (C_w + 2 * θ * M_ζ ^ 2 / 3) := by
      unfold nirenbergInteriorConst; dsimp only [C_u, C_w]; ring
    rw [hconst]; linarith
  have hV_le : ∫ x in V, ∑ j : Fin d, gw j x ^ 2 ≤
      ∫ x, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2 := by
    have heq : ∫ x in V, ∑ j : Fin d, gw j x ^ 2 =
        ∫ x in V, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2 :=
      setIntegral_congr_fun hV fun x hx ↦ by rw [hζ_one x hx]; ring
    rw [heq]
    exact setIntegral_le_integral h_ζw_int
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 / θ by positivity)
  have hl : (2 / θ) * ((θ / 2) * (∫ x, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2)) =
      ∫ x, ζ x ^ 2 * ∑ j : Fin d, gw j x ^ 2 := by field_simp [hθ.ne']
  exact hV_le.trans (by linarith)

/-- **Evans §6.3.1 Theorem 1 / Brezis Theorem 9.25 — Full Weak `H¹_loc → H²_loc` Nirenberg
Regularity**: for any dimension `d ≥ 1`, any open `Ω ⊆ ℝ^d`, any finite-measure open
`V ⊆ {ζ = 1}` with `ζ ∈ C_c¹(Ω)`, any uniformly elliptic bounded Lipschitz matrix `A(x)`
(localized to `Ω`), any bounded measurable `c(x)` (`|c| ≤ M_c` on `Ω`), any `f ∈ L²(Ω)`, and any
**weak `H¹(Ω)` solution `u`** (NO `ContDiff` on `u`, `c`, or `f`; NO compact support on `u`),
all weak second partial derivatives `H_{j,k} ∈ L²(V)` exist and obey the explicit Nirenberg
`H²(V)` bound. Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3.1, Theorem 1 (Interior H² regularity)"
  (relation := adapted)]
theorem nirenberg_h2_weak_interior {d : ℕ} {θ Λ M_A M_c M_ζ : ℝ}
    (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hMA : 0 ≤ M_A) (hMζ : 0 ≤ M_ζ)
    {Ω V : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hV : MeasurableSet V)
    (hV_sub : V ⊆ Ω) (hV_fin : volume V < ⊤)
    (hV_open : IsOpen V)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ A x i j) (volume.restrict Ω))
    (hA_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, θ * ∑ j, ξ j ^ 2 ≤ matBilin A x ξ ξ)
    (hA_bdd : ∀ x ∈ Ω, ∀ ξ η : Fin d → ℝ,
      |matBilin A x ξ η| ≤ Λ * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    (hA_lip : ∀ k : Fin d, ∀ h : ℝ, h ≠ 0 → ∀ x ∈ Ω, shiftDir k h x ∈ Ω →
      ∀ ξ η : Fin d → ℝ,
        |∑ i, ∑ j, (A (shiftDir k h x) i j - A x i j) * ξ j * η i| ≤
          M_A * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2))
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) (hζ_one : ∀ x ∈ V, ζ x = 1)
    {u c f : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu_mem : MemLp u 2 (volume.restrict Ω))
    (hg_mem : ∀ j, MemLp (g j) 2 (volume.restrict Ω))
    (hu_weak : ∀ j, HasWeakPartialOn Ω j u (g j))
    (hc_meas : AEStronglyMeasurable c (volume.restrict Ω))
    (hc_bdd : ∀ x ∈ Ω, |c x| ≤ M_c)
    (hf_mem : MemLp f 2 (volume.restrict Ω))
    (hweak : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, (matBilin A x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x) + c x * u x * ψ x) =
        ∫ x, f x * ψ x) :
    ∃ H : Fin d → Fin d → (Fin d → ℝ) → ℝ,
      (∀ j k, MemLp (H j k) 2 (volume.restrict V) ∧ HasWeakPartialOn V k (g j) (H j k)) ∧
      ∀ k : Fin d, ∫ x in V, ∑ j : Fin d, (H j k x) ^ 2 ≤
        (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ * (∫ x in Ω, ∑ j : Fin d, g j x ^ 2) +
          (6 / θ) * ((∫ x in Ω, f x ^ 2) + M_c ^ 2 * (∫ x in Ω, u x ^ 2))) := by
  let S : Set (Fin d → ℝ) := tsupport ζ
  have hS_comp : IsCompact S := hζ_cs.isCompact
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hS_comp.exists_thickening_subset_open hΩ hζ_sub
  let K : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) (δ₀ / 2) + S
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : Fin d → ℝ) (δ₀ / 2)).add hS_comp
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_sub : K ⊆ Ω := by
    rintro _ ⟨y, hy, x, hx, rfl⟩
    refine hδ₀_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩)
    rw [dist_eq_norm, show y + x - x = y by abel]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) (by linarith)
  -- Right-hand side `g_rhs := f - c * u ∈ L²(Ω)`.
  let grhs : (Fin d → ℝ) → ℝ := fun x ↦ f x - c x * u x
  have hgrhs_mem : MemLp grhs 2 (volume.restrict Ω) := by
    have hcu : MemLp (fun x ↦ c x * u x) 2 (volume.restrict Ω) :=
      (hu_mem.norm.const_mul |M_c|).mono' (hc_meas.mul hu_mem.aestronglyMeasurable)
        ((ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
          rw [norm_mul, Real.norm_eq_abs (c x), Real.norm_eq_abs (u x)]
          exact mul_le_mul_of_nonneg_right ((hc_bdd x hx).trans (le_abs_self M_c))
            (abs_nonneg (u x))))
    exact hf_mem.sub hcu
  have hgrhs_sq_le : ∫ x in Ω, grhs x ^ 2 ≤
      2 * (∫ x in Ω, f x ^ 2) + 2 * M_c ^ 2 * (∫ x in Ω, u x ^ 2) := by
    have hpw : ∀ x ∈ Ω, grhs x ^ 2 ≤ 2 * f x ^ 2 + 2 * M_c ^ 2 * u x ^ 2 := fun x hx ↦ by
      have hc2 : c x ^ 2 ≤ M_c ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg (c x)) (hc_bdd x hx) 2; rwa [sq_abs] at this
      calc grhs x ^ 2 ≤ 2 * f x ^ 2 + 2 * (c x ^ 2 * u x ^ 2) := by
            dsimp [grhs]; nlinarith [sq_nonneg (f x + c x * u x)]
        _ ≤ 2 * f x ^ 2 + 2 * (M_c ^ 2 * u x ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)) (by norm_num))
        _ = 2 * f x ^ 2 + 2 * M_c ^ 2 * u x ^ 2 := by ring
    have hm := setIntegral_mono_on (memLp_two_int_sq hgrhs_mem)
      (((memLp_two_int_sq hf_mem).const_mul 2).add
        ((memLp_two_int_sq hu_mem).const_mul (2 * M_c ^ 2)))
      hΩ.measurableSet hpw
    dsimp only [Pi.add_apply] at hm
    rw [integral_add ((memLp_two_int_sq hf_mem).const_mul 2)
      ((memLp_two_int_sq hu_mem).const_mul (2 * M_c ^ 2)),
      integral_const_mul, integral_const_mul] at hm
    exact hm
  have hweak_rhs : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, matBilin A x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x) = ∫ x, grhs x * ψ x := by
    intro ψ hψ hψcs hψsub
    have hψ_mem : MemLp ψ 2 (volume.restrict Ω) :=
      (memLp_two_of_cont_cs hψ.continuous hψcs).mono_measure Measure.restrict_le_self
    have h1 : Integrable (fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x)) volume := by
      rw [show (fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x)) =
          Ω.indicator fun x ↦ matBilin A x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x) from
            funext fun x ↦ by
              by_cases hx : x ∈ Ω
              · simp [hx]
              · simp [hx, matBilin, fun i ↦
                  pDeriv_zero_of_notMem_tsupport i fun hm ↦ hx (hψsub hm)]]
      refine (integrable_indicator_iff hΩ.measurableSet).mpr ?_
      have hdom : IntegrableOn (fun x ↦
          Λ * ((∑ j : Fin d, g j x ^ 2) + ∑ i : Fin d, pDeriv i ψ x ^ 2)) Ω volume :=
        ((integrable_finsetSum _ fun j _ ↦ (memLp_two_int_sq (hg_mem j))).add
          (integrable_finsetSum _ fun i _ ↦
            (memLp_two_int_sq ((memLp_two_of_cont_cs (cont_pDeriv hψ i)
              (HasCompactSupport.of_support_subset_isCompact (hψcs.fderiv ℝ).isCompact
                fun x hx ↦ subset_tsupport _ (by
                  intro h0; apply hx; simp [pDeriv, h0]))).mono_measure
              Measure.restrict_le_self)))).const_mul Λ
      refine hdom.mono'
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            ((hA_meas i j).mul (hg_mem j).aestronglyMeasurable).mul
              (cont_pDeriv hψ i).aestronglyMeasurable)
        ((ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs]
          refine (hA_bdd x hx _ _).trans ?_
          have hsq1 :=
            Real.sq_sqrt (Finset.sum_nonneg
              (s := Finset.univ) fun (j : Fin d) _ ↦ sq_nonneg (g j x))
          have hsq2 :=
            Real.sq_sqrt (Finset.sum_nonneg
              (s := Finset.univ) fun (i : Fin d) _ ↦ sq_nonneg (pDeriv i ψ x))
          nlinarith [sq_nonneg (Real.sqrt (∑ j : Fin d, g j x ^ 2) -
            Real.sqrt (∑ i : Fin d, pDeriv i ψ x ^ 2))]))
    have h2 : Integrable (fun x ↦ c x * u x * ψ x) volume := by
      rw [show (fun x ↦ c x * u x * ψ x) = Ω.indicator fun x ↦ c x * u x * ψ x from
        funext fun x ↦ by
          by_cases hx : x ∈ Ω
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψsub hm)]]
      refine (integrable_indicator_iff hΩ.measurableSet).mpr ?_
      have hcu : MemLp (fun x ↦ c x * u x) 2 (volume.restrict Ω) :=
        (hu_mem.norm.const_mul |M_c|).mono' (hc_meas.mul hu_mem.aestronglyMeasurable)
          ((ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
            rw [norm_mul, Real.norm_eq_abs (c x), Real.norm_eq_abs (u x)]
            exact mul_le_mul_of_nonneg_right ((hc_bdd x hx).trans (le_abs_self M_c))
              (abs_nonneg (u x))))
      exact ((memLp_two_int_sq hcu).add (memLp_two_int_sq hψ_mem)).mono'
        (hcu.aestronglyMeasurable.mul hψ_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|c x * u x| - |ψ x|), sq_abs (c x * u x), sq_abs (ψ x)])
    have h3 : Integrable (fun x ↦ f x * ψ x) volume := by
      rw [show (fun x ↦ f x * ψ x) = Ω.indicator fun x ↦ f x * ψ x from
        funext fun x ↦ by
          by_cases hx : x ∈ Ω
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψsub hm)]]
      exact (integrable_indicator_iff hΩ.measurableSet).mpr
        (((memLp_two_int_sq hf_mem).add (memLp_two_int_sq hψ_mem)).mono'
          (hf_mem.aestronglyMeasurable.mul hψ_mem.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|f x| - |ψ x|), sq_abs (f x), sq_abs (ψ x)]))
    have hw := hweak ψ hψ hψcs hψsub
    rw [integral_add h1 h2] at hw
    rw [show (fun x ↦ grhs x * ψ x) = fun x ↦ f x * ψ x - c x * u x * ψ x from
      funext fun x ↦ by dsimp [grhs]; ring, integral_sub h3 h2]
    linarith
  set C : ℝ := (2 / θ) * (nirenbergInteriorConst θ Λ M_A M_ζ *
    (∫ x in Ω, ∑ j : Fin d, g j x ^ 2) +
    (6 / θ) * ((∫ x in Ω, f x ^ 2) + M_c ^ 2 * (∫ x in Ω, u x ^ 2)))
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hθ.le)
    (add_nonneg (mul_nonneg (nirenbergInteriorConst_nonneg hθ)
      (setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hθ.le)
        (add_nonneg (setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ sq_nonneg _)
          (mul_nonneg (sq_nonneg _)
            (setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ sq_nonneg _)))))
  -- Uniform difference-quotient bound for every `k : Fin d` and every `0 < |h| < δ₀ / 4`.
  have hmain_k : ∀ k : Fin d,
      ∃ Hk : Fin d → (Fin d → ℝ) → ℝ,
        (∀ j, MemLp (Hk j) 2 (volume.restrict V) ∧ HasWeakPartialOn V k (g j) (Hk j)) ∧
        ∫ x in V, ∑ j : Fin d, (Hk j x) ^ 2 ≤ C := by
    intro k
    let hseq : ℕ → ℝ := fun n ↦ (δ₀ / 4) * ((n : ℝ) + 1)⁻¹
    have hh_pos : ∀ n, 0 < hseq n := fun n ↦ by dsimp [hseq]; positivity
    have hh_ne : ∀ n, hseq n ≠ 0 := fun n ↦ (hh_pos n).ne'
    have hh_lt : ∀ n, hseq n < δ₀ / 2 := fun n ↦ by
      dsimp [hseq]
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith
    have hh_lim : Tendsto hseq atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
          |>.congr fun n ↦ by simp
      simpa [hseq] using ht.const_mul (δ₀ / 4)
    have hV_sub_S : ∀ x ∈ V, x ∈ S := fun x hx ↦ by
      by_contra hnot
      have h0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      linarith [hζ_one x hx]
    have hshift_V : ∀ j : Fin d, ∀ n : ℕ, MemLp (diffQuot k (hseq n) (g j)) 2 (volume.restrict V) :=
      fun j n ↦ by
        have hS_seg : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, shiftDir k (t * hseq n) x ∈ Ω :=
          fun x hx t ht ↦ hK_sub ⟨(t * hseq n) • Pi.single k 1, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Pi.norm_single, norm_one,
              mul_one, Real.norm_of_nonneg (mul_nonneg ht.1 (hh_pos n).le)]
            exact (mul_le_of_le_one_left (hh_pos n).le ht.2).trans (hh_lt n).le, x, hx,
            by unfold shiftDir; abel⟩
        have h1 : MemLp (g j) 2 (volume.restrict S) :=
          (hg_mem j).mono_measure (Measure.restrict_mono hζ_sub le_rfl)
        have h2 : MemLp (fun x ↦ g j (shiftDir k (hseq n) x)) 2 (volume.restrict S) :=
          memLp_two_shift_restrict k (hseq n) hS_meas hΩ.measurableSet
            (fun x hx ↦ by simpa using hS_seg x hx 1 ⟨zero_le_one, le_rfl⟩) (hg_mem j)
        have heq : diffQuot k (hseq n) (g j) =
            fun x ↦ (hseq n)⁻¹ * (g j (shiftDir k (hseq n) x) - g j x) :=
          funext fun x ↦ by simp [diffQuot, div_eq_inv_mul]
        rw [heq]; exact ((h2.sub h1).const_mul (hseq n)⁻¹).mono_measure
          (Measure.restrict_mono hV_sub_S le_rfl)
    -- Step A: uniform difference-quotient bound on `V` for every `n : ℕ`.
    have hunif : ∀ n : ℕ, ∫ x in V, ∑ j : Fin d, (diffQuot k (hseq n) (g j) x) ^ 2 ≤ C :=
      fun n ↦ nirenberg_weak_stepA_unif hθ hΛ hMA hMζ hδ₀_pos (hh_pos n) (hh_lt n)
        hΩ hV hA_meas hA_ell hA_bdd hA_lip hζ hζ_nn hζ_le hζ_grad hζ_sub hζ_one
        hS_comp hS_meas rfl hK_comp hK_meas hK_sub
        hu_mem hg_mem hu_weak hf_mem hgrhs_mem hgrhs_sq_le hweak_rhs k
    -- Step B: extract a common weakly convergent subsequence across all `j : Fin d`.
    let μV : Measure (Fin d → ℝ) := volume.restrict V
    have : IsFiniteMeasure μV := ⟨by simpa [μV] using hV_fin⟩
    let fv : Fin d → ℕ → Lp ℝ 2 μV := fun j n ↦ (hshift_V j n).toLp (diffQuot k (hseq n) (g j))
    have hfv_norm_sq : ∀ j n, ‖fv j n‖ ^ 2 = ∫ x in V, (diffQuot k (hseq n) (g j) x) ^ 2 :=
      fun j n ↦ by
        have h := L2.inner_def (𝕜 := ℝ) (fv j n) (fv j n)
        simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, ← sq] at h
        rw [h]
        exact integral_congr_ae ((hshift_V j n).coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [hx])
    have hfv_sum_le : ∀ n, ∑ j : Fin d, ‖fv j n‖ ^ 2 ≤ C := fun n ↦ by
      simp_rw [hfv_norm_sq]
      rw [← integral_finsetSum _ fun j _ ↦ (memLp_two_int_sq (hshift_V j n))]
      exact hunif n
    have hsub_all : ∀ s : Finset (Fin d),
        ∃ (σ : ℕ → ℕ) (W : Fin d → Lp ℝ 2 μV), StrictMono σ ∧
          ∀ j ∈ s, Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℝ 2 μV) (fv j (σ m)))
            atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μV) (W j))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨id, fun _ ↦ 0, strictMono_id, by simp⟩
      | @insert j₀ s hj₀ ih =>
        obtain ⟨σ, W, hσ_m, hσ_w⟩ := ih
        have hbdd : Bornology.IsBounded (range (fun m ↦ fv j₀ (σ m))) := by
          rw [Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ 2 μV)]
          refine ⟨Real.sqrt C, ?_⟩
          rintro _ ⟨m, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
            rw [Real.sq_sqrt hC_nn]
            exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖fv j (σ m)‖)
              (Finset.mem_univ j₀)).trans (hfv_sum_le (σ m)))
        obtain ⟨w₀, τ, hτ_m, hw₀⟩ := boundedSequence_weakly_convergent_subsequence hbdd
        refine ⟨σ ∘ τ, Function.update W j₀ w₀, hσ_m.comp hτ_m, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa [Function.update] using hw₀
        · have hne : j ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hjs)
          change Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℝ 2 μV) (fv j (σ (τ m))))
            atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μV) (Function.update W j₀ w₀ j)))
          rw [Function.update_of_ne hne]
          exact (hσ_w j hjs).comp hτ_m.tendsto_atTop
    obtain ⟨σ, W, hσ_mono, hW_lim⟩ := hsub_all Finset.univ
    refine ⟨fun j x ↦ (W j : (Fin d → ℝ) → ℝ) x, ?_, ?_⟩
    · intro j
      have hw_mem : MemLp (W j : (Fin d → ℝ) → ℝ) 2 μV := Lp.memLp (W j)
      have hgj_V : MemLp (g j) 2 μV := (hg_mem j).mono_measure (Measure.restrict_mono hV_sub le_rfl)
      refine ⟨hw_mem, hgj_V.integrable one_le_two, hw_mem.integrable one_le_two, ?_⟩
      intro φ hφ_c1 hφ_cs hφ_sub
      have hshift_ev : ∀ᶠ m in atTop,
          ∀ x ∈ tsupport φ, shiftDir k (hseq (σ m)) x ∈ V ∧ shiftDir k (-hseq (σ m)) x ∈ V := by
        obtain ⟨δφ, hδφ_pos, hδφ_sub⟩ :=
          hφ_cs.isCompact.exists_thickening_subset_open hV_open hφ_sub
        have hev := (hh_lim.comp hσ_mono.tendsto_atTop).eventually (gt_mem_nhds hδφ_pos)
        refine hev.mono fun m hm x hx ↦ ⟨?_, ?_⟩
        · exact hδφ_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, by
            rw [dist_eq_norm, show shiftDir k (hseq (σ m)) x - x =
              hseq (σ m) • Pi.single k 1 by unfold shiftDir; abel, norm_smul, Pi.norm_single,
              norm_one, mul_one, Real.norm_of_nonneg (hh_pos (σ m)).le]
            exact hm⟩)
        · exact hδφ_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, by
            rw [dist_eq_norm, show shiftDir k (-hseq (σ m)) x - x =
              (-hseq (σ m)) • Pi.single k 1 by unfold shiftDir; abel, norm_smul, Pi.norm_single,
              norm_one, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (hh_pos (σ m))]
            exact hm⟩)
      have hφ_mem : MemLp φ 2 μV :=
        (by
      rw [show φ = (tsupport φ).indicator φ from funext fun x ↦ by
        by_cases hx : x ∈ tsupport φ <;> simp [hx, image_eq_zero_of_notMem_tsupport]]
      exact ((memLp_indicator_iff_restrict hφ_cs.isCompact.isClosed.measurableSet).mpr
        (memLp_two_of_cont_isCompact hφ_cs.isCompact
          hφ_c1.continuous.continuousOn)).mono_measure Measure.restrict_le_self)
      let Λ : StrongDual ℝ (Lp ℝ 2 μV) := innerSL ℝ (hφ_mem.toLp φ)
      have hlim_lhs : Tendsto (fun m ↦ ∫ x in V, diffQuot k (hseq (σ m)) (g j) x * φ x)
          atTop (𝓝 (∫ x, (W j) x * φ x)) := by
        have ht := ((WeakBilin.eval_continuous _ Λ).tendsto _).comp (hW_lim j (Finset.mem_univ j))
        have hrhs : (Λ (W j)) = ∫ x, (W j) x * φ x := by
          simp only [Λ, innerSL_apply_apply, L2.inner_def (𝕜 := ℝ),
            RCLike.inner_apply, conj_trivial]
          have hcon : ∫ x in V, (W j) x * (hφ_mem.toLp φ) x = ∫ x in V, (W j) x * φ x :=
            integral_congr_ae (hφ_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
          rw [hcon, ← integral_indicator hV]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ V
            · simp [hx]
            · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)])
        have ht' : Tendsto (fun m ↦ Λ (fv j (σ m))) atTop (𝓝 (Λ (W j))) := ht
        rw [hrhs] at ht'
        refine ht'.congr fun m ↦ ?_
        simp only [Λ, innerSL_apply_apply, L2.inner_def (𝕜 := ℝ),
          RCLike.inner_apply, conj_trivial]
        exact integral_congr_ae (((hφ_mem.coeFn_toLp).and (hshift_V j (σ m)).coeFn_toLp).mono
          fun x ⟨h1, h2⟩ ↦ by
            dsimp only; rw [h1, h2, mul_comm])
      let vE : (Fin d → ℝ) → ℝ := V.indicator (g j)
      have hvE_int : Integrable vE volume :=
        (integrable_indicator_iff hV).mpr (hgj_V.integrable one_le_two)
      obtain ⟨M_bd, hM_bd⟩ :=
      hφ_cs.isCompact.exists_bound_of_continuousOn hφ_c1.continuous.continuousOn
      have hφ_le : ∀ x, ‖φ x‖ ≤ max M_bd 0 := fun x ↦ by
        by_cases hx : x ∈ tsupport φ
        · exact (hM_bd x hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
      have hibp_ev : ∀ᶠ m in atTop, ∫ x in V, diffQuot k (hseq (σ m)) (g j) x * φ x =
          - ∫ x, vE x * diffQuot k (-hseq (σ m)) φ x := by
        filter_upwards [hshift_ev] with m hm_sh
        have hset_eq : ∫ x in V, diffQuot k (hseq (σ m)) (g j) x * φ x =
            ∫ x, diffQuot k (hseq (σ m)) vE x * φ x := by
          rw [← integral_indicator hV]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ V
          · rw [Set.indicator_of_mem hx]
            by_cases hφx : x ∈ tsupport φ
            · simp [diffQuot, vE, hx, (hm_sh x hφx).1]
            · simp [image_eq_zero_of_notMem_tsupport hφx]
          · rw [Set.indicator_of_notMem hx]
            simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)]
        rw [hset_eq]
        have hsh_int : Integrable (fun x ↦ vE (shiftDir k (hseq (σ m)) x)) volume := by
          have hmp := MeasureTheory.measurePreserving_add_right volume
            (hseq (σ m) • Pi.single k (1 : ℝ))
          exact (hmp.integrable_comp_emb (g := vE)
            (MeasurableEquiv.addRight _).measurableEmbedding).mpr hvE_int
        exact diffQuot_ibp k (hh_ne (σ m))
          ((hsh_int.norm.const_mul (max M_bd 0)).mono'
            (hsh_int.aestronglyMeasurable.mul hφ_c1.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _)))
          ((hvE_int.norm.const_mul (max M_bd 0)).mono'
            (hvE_int.aestronglyMeasurable.mul hφ_c1.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _)))
      have hve_eq : ∫ x, vE x * pDeriv k φ x = ∫ x, g j x * pDeriv k φ x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ V
          · simp [vE, hx]
          · simp [vE, hx, pDeriv_zero_of_notMem_tsupport k fun hm ↦ hx (hφ_sub hm)])
      have hdct : Tendsto (fun m ↦ ∫ x, vE x * diffQuot k (-hseq (σ m)) φ x)
          atTop (𝓝 (∫ x, vE x * pDeriv k φ x)) := by
        let Kφ := Metric.closedBall (0 : Fin d → ℝ) 1 + tsupport φ
        have hKφ : IsCompact Kφ := (isCompact_closedBall (0 : Fin d → ℝ) 1).add hφ_cs.isCompact
        obtain ⟨Mφ, hMφ⟩ := hKφ.exists_bound_of_continuousOn (cont_pDeriv hφ_c1 k).continuousOn
        have hlim_h : Tendsto (fun m ↦ -hseq (σ m)) atTop (𝓝 0) := by
          simpa using (hh_lim.comp hσ_mono.tendsto_atTop).neg
        refine tendsto_integral_of_dominated_convergence (fun x ↦ max Mφ 0 * ‖vE x‖)
          (fun m ↦ hvE_int.aestronglyMeasurable.mul
            (continuous_diffQuot k (-hseq (σ m)) hφ_c1.continuous).aestronglyMeasurable)
          (hvE_int.norm.const_mul _) (fun m ↦ Eventually.of_forall fun x ↦ by
            rw [norm_mul]
            have hbd : ‖diffQuot k (-hseq (σ m)) φ x‖ ≤ max Mφ 0 := by
              rw [diffQuot_eq_integral_pDeriv k (neg_ne_zero.mpr (hh_ne (σ m))) hφ_c1 x,
                integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
              calc ‖∫ t in (0 : ℝ)..1, pDeriv k φ (shiftDir k (t * (-hseq (σ m))) x)‖
                  ≤ ∫ t in (0 : ℝ)..1, ‖pDeriv k φ (shiftDir k (t * (-hseq (σ m))) x)‖ :=
                    intervalIntegral.norm_integral_le_integral_norm zero_le_one
                _ ≤ ∫ _ in (0 : ℝ)..1, max Mφ 0 :=
                    intervalIntegral.integral_mono_on zero_le_one
                      ((cont_pDeriv hφ_c1 k).comp (by unfold shiftDir; fun_prop) |>.norm
                        |>.intervalIntegrable _ _)
                      intervalIntegrable_const fun t _ ↦ by
                        by_cases hmem : shiftDir k (t * (-hseq (σ m))) x ∈ tsupport φ
                        · exact (hMφ _ ⟨0, Metric.mem_closedBall_self zero_le_one, _, hmem,
                            by abel⟩).trans (le_max_left _ _)
                        · rw [pDeriv_zero_of_notMem_tsupport k hmem, norm_zero]
                          exact le_max_right _ _
                _ = max Mφ 0 := by simp
            linarith [mul_le_mul_of_nonneg_right hbd (norm_nonneg (vE x))])
          (Eventually.of_forall fun x ↦ Tendsto.const_mul (vE x) (by
            have hd : HasDerivAt (fun t : ℝ ↦ φ (shiftDir k t x)) (pDeriv k φ x) 0 := by
              have h1 := (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
              have h2 : HasDerivAt (fun t : ℝ ↦ shiftDir k t x) (Pi.single k 1) 0 := by
                unfold shiftDir
                simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ)) |>.const_add x
              have h1' : HasFDerivAt φ (fderiv ℝ φ x) (shiftDir k 0 x) := by
                simpa [shiftDir] using h1
              exact (h1'.comp_hasDerivAt 0 h2).congr_deriv (by simp [pDeriv])
            exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp
              (tendsto_nhdsWithin_iff.mpr ⟨hlim_h,
                Eventually.of_forall fun m ↦ neg_ne_zero.mpr (hh_ne (σ m))⟩)).congr fun m ↦ by
              simp [diffQuot, shiftDir, inv_mul_eq_div]))
      rw [hve_eq] at hdct
      have heq := tendsto_nhds_unique hlim_lhs (hdct.neg.congr' (hibp_ev.mono fun m hm ↦ hm.symm))
      linarith
    · -- Sharp sum bound `∑_j ‖W j‖² ≤ C` by weak l.s.c. along the common subsequence `σ`.
      have hsum_eq : ∫ x in V, ∑ j : Fin d, ((W j) x) ^ 2 = ∑ j : Fin d, ‖W j‖ ^ 2 := by
        rw [integral_finsetSum _ fun j _ ↦ (memLp_two_int_sq (Lp.memLp (W j)))]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have h := L2.inner_def (𝕜 := ℝ) (W j) (W j)
          simp only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, ← sq] at h
          exact h.symm
      rw [hsum_eq]
      have hlim_sum : Tendsto (fun m ↦ ∑ j : Fin d, @inner ℝ _ _ (fv j (σ m)) (W j))
          atTop (𝓝 (∑ j : Fin d, ‖W j‖ ^ 2)) :=
        tendsto_finsetSum Finset.univ fun j hj ↦ by
          let Λ : StrongDual ℝ (Lp ℝ 2 μV) := innerSL ℝ (W j)
          have ht := ((WeakBilin.eval_continuous _ Λ).tendsto _).comp (hW_lim j hj)
          have heq : Λ (W j) = ‖W j‖ ^ 2 := by
            simp [Λ, innerSL_apply_apply]
          have ht' : Tendsto (fun m ↦ Λ (fv j (σ m))) atTop (𝓝 (Λ (W j))) := ht
          rw [heq] at ht'
          exact ht'.congr fun m ↦ by
            simp [Λ, innerSL_apply_apply, real_inner_comm]
      have hsq : ∑ j : Fin d, ‖W j‖ ^ 2 ≤
          Real.sqrt C * Real.sqrt (∑ j : Fin d, ‖W j‖ ^ 2) := by
        refine le_of_tendsto hlim_sum (Eventually.of_forall fun m ↦ ?_)
        calc ∑ j : Fin d, @inner ℝ _ _ (fv j (σ m)) (W j)
            ≤ ∑ j : Fin d, ‖fv j (σ m)‖ * ‖W j‖ :=
              Finset.sum_le_sum fun j _ ↦ real_inner_le_norm _ _
          _ ≤ Real.sqrt (∑ j : Fin d, ‖fv j (σ m)‖ ^ 2) *
                Real.sqrt (∑ j : Fin d, ‖W j‖ ^ 2) := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun j ↦ ‖fv j (σ m)‖) (fun j ↦ ‖W j‖)
              rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              have := Real.sqrt_le_sqrt hcs
              rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
                mul_nonneg (norm_nonneg _) (norm_nonneg _))] at this
          _ ≤ Real.sqrt C * Real.sqrt (∑ j : Fin d, ‖W j‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hfv_sum_le (σ m)))
                (Real.sqrt_nonneg _)
      set S0 := Real.sqrt (∑ j : Fin d, ‖W j‖ ^ 2)
      have hS0_sq : S0 ^ 2 = ∑ j : Fin d, ‖W j‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      by_cases h0 : S0 = 0
      · rw [← hS0_sq, h0, sq, zero_mul]; exact hC_nn
      · have hle : S0 ≤ Real.sqrt C :=
          le_of_mul_le_mul_right (by rw [← sq, hS0_sq]; exact hsq)
            (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))
        rw [← hS0_sq]
        exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2).trans_eq (Real.sq_sqrt hC_nn)
  choose H hH_weak hH_bd using hmain_k
  exact ⟨fun j k ↦ H k j, fun j k ↦ hH_weak k j, hH_bd⟩

end WeakH2Regularity

end OptimizationDynamics.PDE.Elliptic.NirenbergH2Regularity
