/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox
public import OptimizationDynamics.PDE.Elliptic.MorreySobolev
public import OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import OptimizationDynamics.Meta.Provenance

/-!
# Sobolev Reflection Extension on Half-Spaces and Open Boxes

This module formalizes genuine weak Sobolev reflection extensions requiring **no zero boundary
condition**:

1. **Cubic Hermite boundary cutoff (`herm3`, `boxCutoff`)** and the exact **even/odd reflection
   theorem** (`symReflect_w1p`, `halfSpace_reflect_w1p`) on any reflection-symmetric open set
   `Ω ⊆ ℝ^d` and on the half-space `ℝ^d_+ = {x | 0 < x_k}` (`1 ≤ p < ∞`, all `d ≥ 1`), with
   explicit operator norm bound `2^{1/p}` (see [brezis2011], Theorem 9.7 and [evans2010],
   Section 5.4).
   Weak derivatives across `{x_k = c}` are proved cleanly by testing the even/odd decomposition of
   `φ ∈ C_c¹(Ω)` against `χ_ε(x) = herm3((x_k - c)/ε - 1)` and passing `ε → 0⁺` by dominated
   convergence: for `j ≠ k`, `∂_j χ_ε = 0`; for `j = k`, `ψ` vanishes on `{x_k = c}`, so
   `|χ_ε' · ψ| ≤ 4 sup |∂_k ψ|` uniformly and vanishes pointwise in `Ω_+`.
2. **Iterated reflection + smooth cutoff extension on open boxes** `Q = ∏_i (a_i, b_i)`
   (`box_extension_w1p`): extends any `u ∈ W^{1,p}(Q)` (`1 ≤ p < ∞`, all `d ≥ 1`) to
   `(Eu, Eg) ∈ W^{1,p}(ℝ^d)` agreeing with `(u, g)` on `Q`, supported in the enlarged open box
   `Q' = ∏_i (a_i - L_i / 2, b_i + L_i / 2)`, with explicit operator norm bound
   `‖Eu‖_{L^p(ℝ^d)} ≤ 4^{d/p} ‖u‖_{L^p(Q)}`.
3. **Unconditional non-zero-boundary Sobolev & Rellich–Kondrachov embeddings on open boxes**
   (chaining `box_extension_w1p` directly with `RellichKondrachovBox`,
   `GagliardoNirenbergSobolev`, and `MorreySobolev`):
   - `rellich_kondrachov_w1p_lp_box_free`: `W^{1,p}(Q) ↪↪ L^p(Q)` (`1 ≤ p < ∞`, all `d ≥ 1`);
   - `rellich_kondrachov_w1p_lq_box_free`: `W^{1,p}(Q) ↪↪ L^q(Q)` (`1 < p < d`, `p ≤ q < p*`);
   - `morrey_embedding_w1p_box_free`: `W^{1,p}(Q) ↪ C^{0, 1 - d/p}(Q) ∩ L^∞(Q)` (`p > d`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option linter.style.longFile 2300

namespace OptimizationDynamics.PDE.Elliptic.SobolevExtensionHalfSpace

@[expose] public section

/-! ## Section 1: Weak Derivatives on Open Sets, Reflections, and Open Boxes -/

/-- Directional partial derivative `∂_j φ(x) := Dφ(x)(e_j)`. -/
noncomputable def pDeriv {d : ℕ} (j : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single j 1)

/-- Weak `j`-th partial derivative of `u` on an open set `Ω ⊆ ℝ^d` against `C_c¹(Ω)`. -/
def HasWeakPartialOpen {d : ℕ} (Ω : Set (Fin d → ℝ)) (j : Fin d)
    (u g : (Fin d → ℝ) → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
  LocallyIntegrableOn g Ω volume ∧
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, u x * pDeriv j φ x = - ∫ x, g x * φ x

/-- Membership in `W^{1,p}(Ω)` with weak gradient `g` (`1 ≤ p < ∞`). -/
def MemW1pOpen {d : ℕ} (Ω : Set (Fin d → ℝ)) (p : ℝ)
    (u : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
  (∀ j : Fin d, MemLp (g j) (ENNReal.ofReal p) (volume.restrict Ω)) ∧
  (∀ j : Fin d, HasWeakPartialOpen Ω j u (g j))

/-- Open half-space `{x ∈ ℝ^d | c < x_k}`. -/
def halfSpace {d : ℕ} (k : Fin d) (c : ℝ) : Set (Fin d → ℝ) := {x | c < x k}

/-- Standard upper half-space `ℝ^d_+ = {x ∈ ℝ^d | 0 < x_k}`. -/
def upperHalfSpace {d : ℕ} (k : Fin d) : Set (Fin d → ℝ) := halfSpace k 0

/-- Open axis-parallel box `Q = ∏_i (a_i, b_i)`. -/
def openBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

/-- Reflection across the hyperplane `{x_k = c}`: replaces `x_k` with `2c - x_k`. -/
def reflectAt {d : ℕ} (k : Fin d) (c : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  Function.update x k (2 * c - x k)

/-- Even reflection of `u` across `{x_k = c}` from `{x_k ≥ c}` to `ℝ^d`. -/
noncomputable def evenReflect {d : ℕ} (k : Fin d) (c : ℝ) (u : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  if c ≤ x k then u x else u (reflectAt k c x)

/-- Odd reflection of `u` across `{x_k = c}` from `{x_k ≥ c}` to `ℝ^d`. -/
noncomputable def oddReflect {d : ℕ} (k : Fin d) (c : ℝ) (u : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  if c ≤ x k then u x else - u (reflectAt k c x)

/-- Reflection-extended weak gradient: odd in coordinate `k`, even in all `j ≠ k`. -/
noncomputable def reflectGrad {d : ℕ} (k : Fin d) (c : ℝ) (g : Fin d → (Fin d → ℝ) → ℝ) :
    Fin d → (Fin d → ℝ) → ℝ :=
  fun j ↦ if j = k then oddReflect k c (g j) else evenReflect k c (g j)

/-- Bridge from `HasWeakPartialOpen univ` to `RellichKondrachovBox.HasWeakPartialR`. -/
lemma hasWeakPartialOpen_univ_to_rk {d : ℕ} {j : Fin d} {u g : (Fin d → ℝ) → ℝ}
    (hw : HasWeakPartialOpen univ j u g) :
    RellichKondrachovBox.HasWeakPartialR j u g :=
  ⟨locallyIntegrableOn_univ.mp hw.1, locallyIntegrableOn_univ.mp hw.2.1,
    fun φ hφ hcs ↦ hw.2.2 φ hφ hcs (subset_univ _)⟩

/-- Bridge from `MemW1pOpen univ` to `MorreySobolev.MemW1p`. -/
lemma memW1pOpen_univ_to_morrey {d : ℕ} {p : ℝ} {u : (Fin d → ℝ) → ℝ}
    {g : Fin d → (Fin d → ℝ) → ℝ} (hu : MemW1pOpen univ p u g) :
    MorreySobolev.MemW1p p u g :=
  ⟨by simpa using hu.1, fun i ↦ by simpa using hu.2.1 i,
    fun i φ hφ hcs ↦ (hu.2.2 i).2.2 φ hφ hcs (subset_univ _)⟩

/-- Bridge from `MemW1pOpen univ` to `GagliardoNirenbergSobolev.MemW1p`. -/
lemma memW1pOpen_univ_to_gns {d : ℕ} {p : ℝ} {u : (Fin d → ℝ) → ℝ}
    {g : Fin d → (Fin d → ℝ) → ℝ} (hu : MemW1pOpen univ p u g) :
    GagliardoNirenbergSobolev.MemW1p p u g :=
  ⟨by simpa using hu.1, fun i ↦ by simpa using hu.2.1 i,
    fun i φ hφ hcs ↦ (hu.2.2 i).2.2 φ hφ hcs (subset_univ _)⟩

/-- `reflectAt k c` is an involution. -/
lemma reflectAt_invol {d : ℕ} (k : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflectAt k c (reflectAt k c x) = x := by
  ext i
  by_cases hi : i = k
  · subst hi; simp [reflectAt]
  · simp [reflectAt, hi]

@[simp]
lemma reflectAt_coord_self {d : ℕ} (k : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflectAt k c x k = 2 * c - x k := by
  simp [reflectAt]

lemma reflectAt_coord_ne {d : ℕ} {k i : Fin d} (c : ℝ) (x : Fin d → ℝ) (hi : i ≠ k) :
    reflectAt k c x i = x i := by
  simp [reflectAt, hi]

/-- `reflectAt k c` as a measurable equivalence. -/
def reflectAtEquiv {d : ℕ} (k : Fin d) (c : ℝ) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun := reflectAt k c
  invFun := reflectAt k c
  left_inv := reflectAt_invol k c
  right_inv := reflectAt_invol k c
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i = k
    · subst hi; simp only [Equiv.coe_fn_mk, reflectAt_coord_self]; fun_prop
    · simpa [reflectAt, hi] using measurable_pi_apply i
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i = k
    · subst hi; simp only [Equiv.symm_mk, Equiv.coe_fn_mk, reflectAt_coord_self]; fun_prop
    · simpa [reflectAt, hi] using measurable_pi_apply i

/-- `reflectAt k c` is `ContDiff ℝ ⊤`. -/
lemma contDiff_reflectAt {d : ℕ} (k : Fin d) (c : ℝ) :
    ContDiff ℝ ⊤ (reflectAt k c) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = k
  · subst hi; simpa [reflectAt] using contDiff_const.sub (contDiff_apply ℝ ℝ i)
  · simpa [reflectAt, hi] using contDiff_apply ℝ ℝ i

lemma continuous_reflectAt {d : ℕ} (k : Fin d) (c : ℝ) : Continuous (reflectAt k c) :=
  (contDiff_reflectAt k c).continuous

/-- `reflectAt k c` preserves Lebesgue measure on `Fin d → ℝ`. -/
lemma measurePreserving_reflectAt {d : ℕ} (k : Fin d) (c : ℝ) :
    MeasurePreserving (reflectAt k c) volume volume := by
  have heq : reflectAt k c = fun x : Fin d → ℝ ↦
      (fun i ↦ if i = k then (2 * c) else 0) + (fun i ↦ if i = k then -x i else x i) := by
    ext x i
    by_cases hi : i = k
    · subst hi; simp [reflectAt]; ring
    · simp [reflectAt, hi]
  rw [heq]
  have h1 : MeasurePreserving (fun x : Fin d → ℝ ↦
      (fun i ↦ if i = k then (2 * c) else 0) + x) volume volume :=
    MeasureTheory.measurePreserving_add_left volume _
  have h2 : MeasurePreserving (fun x : Fin d → ℝ ↦
      fun i ↦ if i = k then -x i else x i) volume volume := by
    let e : Fin d → ℝ ≃ᵐ ℝ := fun i ↦
      if i = k then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
    have hmp : ∀ i : Fin d, MeasurePreserving (e i) volume volume := fun i ↦ by
      dsimp [e]; split_ifs
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id volume
    have hpi := MeasureTheory.measurePreserving_pi _ _ hmp
    have heq2 : (fun x : Fin d → ℝ ↦ fun i ↦ e i (x i)) =
        fun x : Fin d → ℝ ↦ fun i ↦ if i = k then -x i else x i := by
      ext x i; dsimp [e]; split_ifs <;> rfl
    rwa [heq2] at hpi
  exact h1.comp h2

/-- The hyperplane `{x | x_k = c}` has Lebesgue measure zero. -/
lemma volume_hyperplane_eq_zero {d : ℕ} (k : Fin d) (c : ℝ) :
    volume {x : Fin d → ℝ | x k = c} = 0 := by
  have hsub : {x : Fin d → ℝ | x k = c} =
      Set.univ.pi (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) k {c}) := by
    ext x; simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro hx i
      by_cases hi : i = k
      · subst hi; simpa using hx
      · simp [hi]
    · intro hx; simpa using hx k
  rw [hsub, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp

lemma isOpen_halfSpace {d : ℕ} (k : Fin d) (c : ℝ) : IsOpen (halfSpace k c) :=
  isOpen_lt continuous_const (continuous_apply k)

lemma isOpen_openBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openBox a b) := by
  have heq : openBox a b = ⋂ i : Fin d, {x | a i < x i ∧ x i < b i} := by
    ext x; simp [openBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

lemma measurableSet_openBox {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (openBox a b) :=
  (isOpen_openBox a b).measurableSet

lemma openBox_isBounded_subset_closedBall {d : ℕ} (a b : Fin d → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ openBox a b ⊆ Metric.closedBall (0 : Fin d → ℝ) R := by
  refine ⟨∑ i : Fin d, (|a i| + |b i|), Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  intro i
  have hxi := hx i
  have habs : |x i| ≤ |a i| + |b i| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (a i), le_abs_self (a i),
      neg_abs_le (b i), le_abs_self (b i), hxi.1, hxi.2]
  exact (Real.norm_eq_abs (x i) ▸ habs).trans
    (Finset.single_le_sum (f := fun j : Fin d ↦ |a j| + |b j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i))

lemma openBox_volume_lt_top {d : ℕ} (a b : Fin d → ℝ) : volume (openBox a b) < ∞ := by
  have hsub : openBox a b ⊆ Set.univ.pi fun i ↦ Ioo (a i) (b i) := fun x hx i _ ↦ hx i
  calc volume (openBox a b)
      ≤ volume (Set.univ.pi fun i ↦ Ioo (a i) (b i)) := measure_mono hsub
    _ = ∏ i : Fin d, volume (Ioo (a i) (b i)) := volume_pi_pi _
    _ < ∞ := ENNReal.prod_lt_top fun i _ ↦ measure_Ioo_lt_top

/-- Chain rule for `reflectAt k c`: preserves `∂_j` for `j ≠ k` and negates `∂_k`. -/
lemma pDeriv_comp_reflectAt {d : ℕ} (k j : Fin d) (c : ℝ) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : Fin d → ℝ) :
    pDeriv j (fun y ↦ φ (reflectAt k c y)) x =
      if j = k then - pDeriv j φ (reflectAt k c x) else pDeriv j φ (reflectAt k c x) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi fun i : Fin d ↦
    if i = k then -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hlin : HasFDerivAt (reflectAt k c) L x := by
    rw [hasFDerivAt_pi]
    intro i
    by_cases hi : i = k
    · subst hi
      have h := (hasFDerivAt_const (2 * c) x).sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
      exact (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [reflectAt])).congr_fderiv (by simp)
    · have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
        (x := x)
      exact (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [reflectAt, hi])).congr_fderiv (by simp [hi])
  have hL_single : L (Pi.single j 1) =
      if j = k then -(Pi.single j (1 : ℝ)) else Pi.single j (1 : ℝ) := by
    ext i
    simp only [L, ContinuousLinearMap.pi_apply]
    by_cases hj : j = k
    · subst hj
      by_cases hi : i = j <;> simp [hi]
    · by_cases hi : i = k
      · subst hi; simp [hj]
      · simp [hj, hi]
  have hcomp := ((hφ.differentiable one_ne_zero (reflectAt k c x)).hasFDerivAt).comp x hlin
  change fderiv ℝ (φ ∘ reflectAt k c) x (Pi.single j 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hL_single]
  by_cases hj : j = k
  · simp [hj, pDeriv, map_neg]
  · simp [hj, pDeriv]

/-- Continuity of `pDeriv j φ` for `φ ∈ C¹(ℝ^d)`. -/
lemma continuous_pDeriv {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (j : Fin d) :
    Continuous (pDeriv j φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `pDeriv j φ` vanishes outside `tsupport φ`. -/
lemma pDeriv_zero_of_notMem_tsupport {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (j : Fin d)
    {x : Fin d → ℝ} (hx : x ∉ tsupport φ) : pDeriv j φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  simp [pDeriv, hev.fderiv_eq]

/-- Product rule for `pDeriv j`. -/
lemma pDeriv_mul {d : ℕ} {φ ψ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (j : Fin d) (x : Fin d → ℝ) :
    pDeriv j (fun y ↦ φ y * ψ y) x = φ x * pDeriv j ψ x + pDeriv j φ x * ψ x := by
  have h := (hφ.differentiable one_ne_zero x).hasFDerivAt.mul
    (hψ.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (φ * ψ) x (Pi.single j 1) = _
  rw [h.fderiv]; simp [pDeriv]; ring

/-- Compact support of `pDeriv j φ`. -/
lemma hasCompactSupport_pDeriv {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (hcs : HasCompactSupport φ)
    (j : Fin d) : HasCompactSupport (pDeriv j φ) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun _ hx ↦ by
    by_contra hnot; exact hx (pDeriv_zero_of_notMem_tsupport j hnot)

/-- If `u ∈ L^p(S)` (`p ≥ 1`) and `f` is continuous with compact support, then `u * f ∈ L¹(S)`. -/
lemma integrableOn_mul_cont_cs {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) {u f : (Fin d → ℝ) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict S))
    (hf_c : Continuous f) (hf_cs : HasCompactSupport f) :
    IntegrableOn (fun x ↦ u x * f x) S volume := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set K := tsupport f
  have hK_cpt : IsCompact K := hf_cs.isCompact
  have hSK_meas : MeasurableSet (S ∩ K) := hS.inter hK_cpt.isClosed.measurableSet
  have : IsFiniteMeasure (volume.restrict (S ∩ K)) :=
    ⟨by
      have h : volume (S ∩ K) < ∞ :=
        lt_of_le_of_lt (measure_mono (inter_subset_right : S ∩ K ⊆ K)) hK_cpt.measure_lt_top
      simpa using h⟩
  have hu_SK : MemLp u (ENNReal.ofReal p) (volume.restrict (S ∩ K)) :=
    hu.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hu_int : IntegrableOn u (S ∩ K) volume :=
    memLp_one_iff_integrable.mp (hu_SK.mono_exponent hp_ge1)
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hf_c.continuousOn
  have hM_le : ∀ x, ‖f x‖ ≤ max M 0 := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  have hprod : IntegrableOn (fun x ↦ u x * f x) (S ∩ K) volume :=
    (hu_int.norm.const_mul (max M 0)).mono'
      (hu_int.aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_le x) (norm_nonneg _))
  have hind : (S.indicator fun x ↦ u x * f x) = (S ∩ K).indicator fun x ↦ u x * f x :=
    funext fun x ↦ by
      by_cases hxS : x ∈ S
      · by_cases hxK : x ∈ K
        · simp [hxS, hxK]
        · simp [hxS, hxK, image_eq_zero_of_notMem_tsupport hxK]
      · simp [hxS]
  rw [← integrable_indicator_iff hS, hind, integrable_indicator_iff hSK_meas]
  exact hprod

/-- Multiplication of `u ∈ W^{1,p}(Ω)` by a `C¹` function `ζ` with bounded `ζ, ∇ζ` supported in
`Ω` produces an element of `W^{1,p}(ℝ^d)` agreeing with `(u, g)` wherever `ζ = 1`. -/
lemma memW1p_mul_cutoff {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {p M_ζ : ℝ}
    (hp : 1 ≤ p) (hMζ : 0 ≤ M_ζ) {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Ω)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ j x, |pDeriv j ζ x| ≤ M_ζ)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ} (hu : MemW1pOpen Ω p u g) :
    let Eu : (Fin d → ℝ) → ℝ := fun x ↦ ζ x * u x
    let Eg : Fin d → (Fin d → ℝ) → ℝ := fun j x ↦ ζ x * g j x + pDeriv j ζ x * u x
    MemW1pOpen univ p Eu Eg ∧
    (∀ x, x ∉ tsupport ζ → Eu x = 0) ∧
    eLpNorm Eu (ENNReal.ofReal p) volume ≤ eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) ∧
    ∀ j : Fin d,
      eLpNorm (Eg j) (ENNReal.ofReal p) volume ≤
        eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict Ω) +
          ENNReal.ofReal M_ζ * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set S := tsupport ζ
  have hS_meas : MeasurableSet S := hζ_cs.isCompact.isClosed.measurableSet
  let Eu : (Fin d → ℝ) → ℝ := fun x ↦ ζ x * u x
  let Eg : Fin d → (Fin d → ℝ) → ℝ := fun j x ↦ ζ x * g j x + pDeriv j ζ x * u x
  have hEu_zero : ∀ x, x ∉ S → Eu x = 0 := fun x hx ↦ by
    dsimp [Eu]; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hEg_zero : ∀ j x, x ∉ S → Eg j x = 0 := fun j x hx ↦ by
    dsimp [Eg]
    rw [image_eq_zero_of_notMem_tsupport hx, pDeriv_zero_of_notMem_tsupport j hx]; simp
  have hS_u : MemLp u (ENNReal.ofReal p) (volume.restrict S) :=
    hu.1.mono_measure (Measure.restrict_mono hζ_sub le_rfl)
  have hS_g : ∀ j, MemLp (g j) (ENNReal.ofReal p) (volume.restrict S) := fun j ↦
    (hu.2.1 j).mono_measure (Measure.restrict_mono hζ_sub le_rfl)
  have hEu_mem : MemLp Eu (ENNReal.ofReal p) volume := by
    rw [show Eu = S.indicator Eu from funext fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx, hEu_zero x]]
    refine (memLp_indicator_iff_restrict hS_meas).mpr ?_
    exact hS_u.norm.mono' (hζ.continuous.aestronglyMeasurable.mul hS_u.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hζ_nn x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζ_le x))
  have hEu_le : eLpNorm Eu (ENNReal.ofReal p) volume ≤
      eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) := by
    calc eLpNorm Eu (ENNReal.ofReal p) volume
        = eLpNorm Eu (ENNReal.ofReal p) (volume.restrict S) := by
          conv_lhs => rw [show Eu = S.indicator Eu from funext fun x ↦ by
            by_cases hx : x ∈ S <;> simp [hx, hEu_zero x]]
          exact eLpNorm_indicator_eq_eLpNorm_restrict hS_meas
      _ ≤ eLpNorm u (ENNReal.ofReal p) (volume.restrict S) :=
          eLpNorm_mono_ae (hζ.continuous.aestronglyMeasurable.mul hS_u.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (hζ_nn x)]
              exact mul_le_of_le_one_left (norm_nonneg _) (hζ_le x))
      _ ≤ eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) :=
          eLpNorm_mono_measure u (Measure.restrict_mono hζ_sub le_rfl)
  have hEg_mem_le : ∀ j : Fin d,
      MemLp (Eg j) (ENNReal.ofReal p) volume ∧
      eLpNorm (Eg j) (ENNReal.ofReal p) volume ≤
        eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict Ω) +
          ENNReal.ofReal M_ζ * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) := fun j ↦ by
    have ha : MemLp (fun x ↦ ζ x * g j x) (ENNReal.ofReal p) (volume.restrict S) :=
      (hS_g j).norm.mono' (hζ.continuous.aestronglyMeasurable.mul (hS_g j).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hζ_nn x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hζ_le x))
    have hb : MemLp (fun x ↦ pDeriv j ζ x * u x) (ENNReal.ofReal p) (volume.restrict S) :=
      (hS_u.norm.const_mul M_ζ).mono'
        ((continuous_pDeriv hζ j).aestronglyMeasurable.mul hS_u.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hζ_grad j x) (norm_nonneg _))
    have hmem : MemLp (Eg j) (ENNReal.ofReal p) volume := by
      rw [show Eg j = S.indicator (Eg j) from funext fun x ↦ by
        by_cases hx : x ∈ S <;> simp [hx, hEg_zero j x]]
      exact (memLp_indicator_iff_restrict hS_meas).mpr (ha.add hb)
    have hle : eLpNorm (Eg j) (ENNReal.ofReal p) volume ≤
        eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict Ω) +
          ENNReal.ofReal M_ζ * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) := by
      calc eLpNorm (Eg j) (ENNReal.ofReal p) volume
          = eLpNorm (Eg j) (ENNReal.ofReal p) (volume.restrict S) := by
            conv_lhs => rw [show Eg j = S.indicator (Eg j) from funext fun x ↦ by
              by_cases hx : x ∈ S <;> simp [hx, hEg_zero j x]]
            exact eLpNorm_indicator_eq_eLpNorm_restrict hS_meas
        _ ≤ eLpNorm (fun x ↦ ζ x * g j x) (ENNReal.ofReal p) (volume.restrict S) +
              eLpNorm (fun x ↦ pDeriv j ζ x * u x) (ENNReal.ofReal p) (volume.restrict S) :=
            eLpNorm_add_le hp_ge1
        _ ≤ eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict S) +
              ENNReal.ofReal M_ζ * eLpNorm u (ENNReal.ofReal p) (volume.restrict S) := by
            refine add_le_add ?_ ?_
            · exact eLpNorm_mono_ae ha.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
                rw [norm_mul, Real.norm_of_nonneg (hζ_nn x)]
                exact mul_le_of_le_one_left (norm_nonneg _) (hζ_le x))
            · have h1 : eLpNorm (fun x ↦ pDeriv j ζ x * u x) (ENNReal.ofReal p)
                    (volume.restrict S) ≤
                  eLpNorm (fun x ↦ M_ζ * u x) (ENNReal.ofReal p) (volume.restrict S) :=
                eLpNorm_mono_ae hb.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
                  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hMζ]
                  exact mul_le_mul_of_nonneg_right (hζ_grad j x) (norm_nonneg _))
              refine h1.trans_eq ?_
              rw [show (fun x ↦ M_ζ * u x) = M_ζ • u from rfl,
                eLpNorm_const_smul, Real.enorm_eq_ofReal hMζ]
        _ ≤ eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict Ω) +
              ENNReal.ofReal M_ζ * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) :=
            add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hζ_sub le_rfl))
              (mul_le_mul' le_rfl (eLpNorm_mono_measure _ (Measure.restrict_mono hζ_sub le_rfl)))
    exact ⟨hmem, hle⟩
  refine ⟨⟨by simpa using hEu_mem, fun j ↦ by simpa using (hEg_mem_le j).1, fun j ↦ ?_⟩,
    hEu_zero, hEu_le, fun j ↦ (hEg_mem_le j).2⟩
  refine ⟨(hEu_mem.locallyIntegrable hp_ge1).locallyIntegrableOn _,
    ((hEg_mem_le j).1.locallyIntegrable hp_ge1).locallyIntegrableOn _, fun φ hφ hcs _ ↦ ?_⟩
  have hζφ_c1 : ContDiff ℝ 1 (fun x ↦ ζ x * φ x) := hζ.mul hφ
  have hζφ_cs : HasCompactSupport (fun x ↦ ζ x * φ x) := hζ_cs.mul_right
  have hζφ_sub : tsupport (fun x ↦ ζ x * φ x) ⊆ Ω :=
    (closure_minimal (fun x hx ↦ subset_tsupport ζ fun h0 ↦ by
      apply hx; simp [h0]) hζ_cs.isCompact.isClosed).trans hζ_sub
  have hw := (hu.2.2 j).2.2 (fun x ↦ ζ x * φ x) hζφ_c1 hζφ_cs hζφ_sub
  have hi1 : Integrable (fun x ↦ u x * (ζ x * pDeriv j φ x)) volume := by
    rw [show (fun x ↦ u x * (ζ x * pDeriv j φ x)) =
        Ω.indicator fun x ↦ u x * (ζ x * pDeriv j φ x) from funext fun x ↦ by
          by_cases hx : x ∈ Ω
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hζ_sub hm)]]
    exact (integrable_indicator_iff hΩ.measurableSet).mpr
      (integrableOn_mul_cont_cs hp hΩ.measurableSet hu.1
        (hζ.continuous.mul (continuous_pDeriv hφ j)) hζ_cs.mul_right)
  have hi2 : Integrable (fun x ↦ u x * (pDeriv j ζ x * φ x)) volume := by
    rw [show (fun x ↦ u x * (pDeriv j ζ x * φ x)) =
        Ω.indicator fun x ↦ u x * (pDeriv j ζ x * φ x) from funext fun x ↦ by
          by_cases hx : x ∈ Ω
          · simp [hx]
          · simp [hx, pDeriv_zero_of_notMem_tsupport j fun hm ↦ hx (hζ_sub hm)]]
    exact (integrable_indicator_iff hΩ.measurableSet).mpr
      (integrableOn_mul_cont_cs hp hΩ.measurableSet hu.1
        ((continuous_pDeriv hζ j).mul hφ.continuous) (hasCompactSupport_pDeriv hζ_cs j).mul_right)
  have hi3 : Integrable (fun x ↦ g j x * (ζ x * φ x)) volume := by
    rw [show (fun x ↦ g j x * (ζ x * φ x)) =
        Ω.indicator fun x ↦ g j x * (ζ x * φ x) from funext fun x ↦ by
          by_cases hx : x ∈ Ω
          · simp [hx]
          · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hζ_sub hm)]]
    exact (integrable_indicator_iff hΩ.measurableSet).mpr
      (integrableOn_mul_cont_cs hp hΩ.measurableSet (hu.2.1 j)
        (hζ.continuous.mul hφ.continuous) hζ_cs.mul_right)
  have hl : ∫ x, u x * pDeriv j (fun y ↦ ζ y * φ y) x =
      (∫ x, u x * (ζ x * pDeriv j φ x)) + ∫ x, u x * (pDeriv j ζ x * φ x) := by
    calc ∫ x, u x * pDeriv j (fun y ↦ ζ y * φ y) x
        = ∫ x, (u x * (ζ x * pDeriv j φ x) + u x * (pDeriv j ζ x * φ x)) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [pDeriv_mul hζ hφ j x]; ring)
      _ = (∫ x, u x * (ζ x * pDeriv j φ x)) + ∫ x, u x * (pDeriv j ζ x * φ x) :=
          integral_add hi1 hi2
  rw [hl] at hw
  have hL : ∫ x, Eu x * pDeriv j φ x = ∫ x, u x * (ζ x * pDeriv j φ x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [Eu]; ring)
  have hR : ∫ x, Eg j x * φ x =
      (∫ x, g j x * (ζ x * φ x)) + ∫ x, u x * (pDeriv j ζ x * φ x) := by
    calc ∫ x, Eg j x * φ x
        = ∫ x, (g j x * (ζ x * φ x) + u x * (pDeriv j ζ x * φ x)) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [Eg]; ring)
      _ = (∫ x, g j x * (ζ x * φ x)) + ∫ x, u x * (pDeriv j ζ x * φ x) :=
          integral_add hi3 hi2
  rw [hL, hR]; linarith

/-! ## Section 2: Cubic Hermite Cutoff and Half-Space Reflection (`W^{1,p}` Extension) -/

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hl : HasDerivWithinAt f f' (Iic x) x) (hr : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  have hu := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- Smooth `C¹` monotone transition on `ℝ`: `0` on `(-∞, 0]`, `1` on `[1, ∞)`,
with `0 ≤ herm3 t ≤ 1` and `0 ≤ herm3Deriv t ≤ 2`. -/
noncomputable def herm3 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

/-- Explicit derivative of `herm3`. -/
noncomputable def herm3Deriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

lemma herm3_zero_of_le {t : ℝ} (ht : t ≤ 0) : herm3 t = 0 := by simp [herm3, ht]

lemma herm3_one_of_ge {t : ℝ} (ht : 1 ≤ t) : herm3 t = 1 := by
  unfold herm3; split_ifs with h1
  · linarith
  · rfl

lemma herm3_nonneg (t : ℝ) : 0 ≤ herm3 t := by
  unfold herm3; split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · push Not at h0 h1; nlinarith [sq_nonneg t]

lemma herm3_le_one (t : ℝ) : herm3 t ≤ 1 := by
  unfold herm3; split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · push Not at h0 h1; nlinarith [sq_nonneg (t - 1)]

lemma herm3Deriv_nonneg (t : ℝ) : 0 ≤ herm3Deriv t := by
  unfold herm3Deriv; split_ifs with h0 h1
  · exact le_rfl
  · exact le_rfl
  · push Not at h0 h1; nlinarith

lemma herm3Deriv_le_two (t : ℝ) : herm3Deriv t ≤ 2 := by
  unfold herm3Deriv; split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1; nlinarith [sq_nonneg (t - 1 / 2)]

lemma herm3Deriv_zero_of_le {t : ℝ} (ht : t ≤ 0) : herm3Deriv t = 0 := by
  simp [herm3Deriv, ht]

lemma herm3Deriv_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : herm3Deriv t = 0 := by
  unfold herm3Deriv; split_ifs <;> rfl

lemma continuous_herm3Deriv : Continuous herm3Deriv := by
  have h1 : ContinuousOn herm3Deriv (Iic 0) :=
    continuousOn_const.congr fun t ht ↦ herm3Deriv_zero_of_le (mem_Iic.mp ht)
  have h2 : ContinuousOn herm3Deriv (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 6 * t * (1 - t)).continuousOn.congr fun t ht ↦ by
      unfold herm3Deriv; split_ifs with ha hb
      · have : t = 0 := le_antisymm ha ht.1; subst this; ring
      · have : t = 1 := le_antisymm ht.2 hb; subst this; ring
      · rfl
  have h3 : ContinuousOn herm3Deriv (Ici 1) :=
    continuousOn_const.congr fun t ht ↦ herm3Deriv_zero_of_ge (mem_Ici.mp ht)
  have h12 : ContinuousOn herm3Deriv (Iic 1) := by
    rw [show Iic (1 : ℝ) = Iic 0 ∪ Icc 0 1 by ext t; simp]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  exact continuousOn_univ.mp <| by
    rw [show (univ : Set ℝ) = Iic 1 ∪ Ici 1 by ext t; simp]
    exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici

lemma hasDerivAt_herm3 (t : ℝ) : HasDerivAt herm3 (herm3Deriv t) t := by
  have hpoly : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3)
      (6 * s * (1 - s)) s := fun s ↦ by
    have := ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)
    exact this.congr_deriv (by ring)
  by_cases h0 : t < 0
  · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv
      (by simp [herm3Deriv, h0.le])
    filter_upwards [gt_mem_nhds h0] with s hs; exact herm3_zero_of_le hs.le
  · by_cases h1 : 1 < t
    · refine ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv
        (by rw [herm3Deriv_zero_of_ge h1.le])
      filter_upwards [lt_mem_nhds h1] with s hs; exact herm3_one_of_ge hs.le
    · push Not at h0 h1
      by_cases he0 : t = 0
      · subst he0
        have hl : HasDerivWithinAt herm3 0 (Iic 0) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
            (fun s hs ↦ herm3_zero_of_le hs) (herm3_zero_of_le le_rfl)
        have hIcc : HasDerivWithinAt herm3 0 (Icc 0 1) 0 := by
          refine ((hpoly 0).congr_deriv (by norm_num)).hasDerivWithinAt.congr (fun s hs ↦ ?_)
            (by norm_num [herm3])
          unfold herm3; split_ifs with ha hb
          · have : s = 0 := le_antisymm ha hs.1; subst this; ring
          · have : s = 1 := le_antisymm hs.2 hb; subst this; ring
          · rfl
        have hr : HasDerivWithinAt herm3 0 (Ici 0) 0 :=
          hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
        rw [herm3Deriv_zero_of_le le_rfl]
        exact hasDerivAt_of_Iic_Ici hl hr
      · by_cases he1 : t = 1
        · subst he1
          have hr : HasDerivWithinAt herm3 0 (Ici 1) 1 :=
            (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
              (fun s hs ↦ herm3_one_of_ge hs) (herm3_one_of_ge le_rfl)
          have hIcc : HasDerivWithinAt herm3 0 (Icc 0 1) 1 := by
            refine ((hpoly 1).congr_deriv (by norm_num)).hasDerivWithinAt.congr (fun s hs ↦ ?_)
              (by norm_num [herm3])
            unfold herm3; split_ifs with ha hb
            · have : s = 0 := le_antisymm ha hs.1; subst this; ring
            · have : s = 1 := le_antisymm hs.2 hb; subst this; ring
            · rfl
          have hl : HasDerivWithinAt herm3 0 (Iic 1) 1 :=
            hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
          rw [herm3Deriv_zero_of_ge le_rfl]
          exact hasDerivAt_of_Iic_Ici hl hr
        · have ht0 : 0 < t := lt_of_le_of_ne h0 (Ne.symm he0)
          have ht1 : t < 1 := lt_of_le_of_ne h1 he1
          have hder : herm3Deriv t = 6 * t * (1 - t) := by
            unfold herm3Deriv; split_ifs with ha hb
            · linarith
            · linarith
            · rfl
          rw [hder]
          refine (hpoly t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
          unfold herm3; split_ifs with ha hb
          · linarith [hs.1]
          · linarith [hs.2]
          · rfl

lemma contDiff_herm3 : ContDiff ℝ 1 herm3 :=
  contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_herm3 t).differentiableAt, by
      have : deriv herm3 = herm3Deriv := funext fun t ↦ (hasDerivAt_herm3 t).deriv
      rw [this]; exact continuous_herm3Deriv⟩

/-- `pDeriv j` of `fun x ↦ herm3 (α * x_k + β)`. -/
lemma pDeriv_herm3_coord {d : ℕ} (k j : Fin d) (α β : ℝ) (x : Fin d → ℝ) :
    pDeriv j (fun y : Fin d → ℝ ↦ herm3 (α * y k + β)) x =
      if j = k then α * herm3Deriv (α * x k + β) else 0 := by
  have hcoord : HasFDerivAt (fun y : Fin d → ℝ ↦ α * y k + β)
      (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) x := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt
      (x := x)).const_mul α
    simpa using h1.add_const β
  have hc := (hasDerivAt_herm3 (α * x k + β)).comp_hasFDerivAt x hcoord
  change fderiv ℝ (herm3 ∘ fun y : Fin d → ℝ ↦ α * y k + β) x (Pi.single j 1) = _
  rw [hc.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases hj : j = k
  · subst hj; simp [mul_comm]
  · simp [hj, Ne.symm hj]

/-- `C¹` regularity of `fun x ↦ herm3 (α * x_k + β)`. -/
lemma contDiff_herm3_coord {d : ℕ} (k : Fin d) (α β : ℝ) :
    ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ herm3 (α * y k + β)) :=
  contDiff_herm3.comp ((contDiff_const.mul (contDiff_apply ℝ ℝ k)).add contDiff_const)

/-- Exact `L^p` norm bound for `evenReflect` on a reflection-symmetric measurable set `Ω`:
`eLpNorm (evenReflect k c u) p (volume.restrict Ω) ≤
2^{1/p} * eLpNorm u p (volume.restrict Ω_+)`. -/
lemma eLpNorm_evenReflect_le {d : ℕ} (k : Fin d) (c : ℝ) {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sym : ∀ x, x ∈ Ω ↔ reflectAt k c x ∈ Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : (Fin d → ℝ) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (Ω ∩ halfSpace k c))) :
    MemLp (evenReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) ∧
    eLpNorm (evenReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (Ω ∩ halfSpace k c)) := by
  have hp_pos : 0 < p := by linarith
  have hpe_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpe_net : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  set Ωp := Ω ∩ halfSpace k c
  set Ωm := Ω ∩ {x : Fin d → ℝ | x k < c}
  set H := {x : Fin d → ℝ | x k = c}
  have hΩp_meas : MeasurableSet Ωp := hΩ_meas.inter (isOpen_halfSpace k c).measurableSet
  have hΩm_meas : MeasurableSet Ωm :=
    hΩ_meas.inter (isOpen_lt (continuous_apply k) continuous_const).measurableSet
  have hH_zero : volume H = 0 := volume_hyperplane_eq_zero k c
  have hsplit : Ω = Ωp ∪ Ωm ∪ (Ω ∩ H) := by
    ext x; simp only [Ωp, Ωm, H, halfSpace, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hx
      rcases lt_trichotomy (x k) c with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr ⟨hx, heq⟩
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hdisj_pm : Disjoint Ωp Ωm := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    exact not_lt_of_ge (show c ≤ x k from (show c < x k from hx1.2).le) (show x k < c from hx2.2)
  have hR_maps : reflectAt k c ⁻¹' Ωp = Ωm := by
    ext x; simp only [mem_preimage, Ωp, Ωm, halfSpace, mem_inter_iff, mem_ofPred_eq,
      reflectAt_coord_self, ← hΩ_sym x]
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩
  have haesm_p : AEStronglyMeasurable (evenReflect k c u) (volume.restrict Ωp) :=
    hu.aestronglyMeasurable.congr ((ae_restrict_iff' hΩp_meas).mpr
      (Eventually.of_forall fun x hx ↦ by
        simp [evenReflect, (show c < x k from hx.2).le]))
  have haesm_m : AEStronglyMeasurable (evenReflect k c u) (volume.restrict Ωm) := by
    have hmp_r : MeasurePreserving (reflectAt k c) (volume.restrict Ωm) (volume.restrict Ωp) := by
      have := (measurePreserving_reflectAt k c).restrict_preimage hΩp_meas
      rwa [hR_maps] at this
    exact (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hmp_r.quasiMeasurePreserving).congr
      ((ae_restrict_iff' hΩm_meas).mpr (Eventually.of_forall fun x hx ↦ by
        change u (reflectAt k c x) = evenReflect k c u x
        rw [evenReflect, ite_eq_right (not_le.mpr (show x k < c from hx.2))]))
  have haesm_Ω : AEStronglyMeasurable (evenReflect k c u) (volume.restrict Ω) := by
    rw [hsplit]
    have h0 : volume.restrict (Ω ∩ H) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right hH_zero)
    refine aestronglyMeasurable_union_iff.mpr
      ⟨aestronglyMeasurable_union_iff.mpr ⟨haesm_p, haesm_m⟩, ?_⟩
    rw [h0]; exact aestronglyMeasurable_zero_measure _
  have hlin_p : ∫⁻ x in Ωp, ‖evenReflect k c u x‖ₑ ^ p = ∫⁻ x in Ωp, ‖u x‖ₑ ^ p :=
    setLIntegral_congr_fun hΩp_meas fun x hx ↦ by simp [evenReflect, (show c < x k from hx.2).le]
  have hlin_m : ∫⁻ x in Ωm, ‖evenReflect k c u x‖ₑ ^ p = ∫⁻ x in Ωp, ‖u x‖ₑ ^ p := by
    have heq : ∫⁻ x in Ωm, ‖evenReflect k c u x‖ₑ ^ p =
        ∫⁻ x in Ωm, ‖u (reflectAt k c x)‖ₑ ^ p :=
      setLIntegral_congr_fun hΩm_meas fun x hx ↦ by
        simp [evenReflect, not_le.mpr (show x k < c from hx.2)]
    rw [heq]
    have hcomp := (measurePreserving_reflectAt k c).setLIntegral_comp_preimage_emb
      (reflectAtEquiv k c).measurableEmbedding (fun y ↦ ‖u y‖ₑ ^ p) Ωp
    rwa [hR_maps] at hcomp
  have hlin_tot : ∫⁻ x in Ω, ‖evenReflect k c u x‖ₑ ^ p =
      2 * ∫⁻ x in Ωp, ‖u x‖ₑ ^ p := by
    have h0 : ∫⁻ x in Ω ∩ H, ‖evenReflect k c u x‖ₑ ^ p = 0 := by
      rw [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right hH_zero)]
      exact lintegral_zero_measure _
    rw [hsplit, lintegral_union (hΩ_meas.inter (measurableSet_eq_fun (measurable_pi_apply k)
        measurable_const)) (by
      rw [Set.disjoint_left]; rintro x (hx | hx) hh
      · exact absurd hh.2 (ne_of_gt hx.2)
      · exact absurd hh.2 (ne_of_lt hx.2)),
      h0, add_zero, lintegral_union hΩm_meas hdisj_pm, hlin_p, hlin_m, two_mul]
  have henorm : eLpNorm (evenReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) =
      ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ωp) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpe_ne0 hpe_net haesm_Ω,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hpe_ne0 hpe_net hu.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, hlin_tot, one_div,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr hp_pos.le)]
  refine ⟨?_, henorm.le⟩
  rw [memLp_iff, henorm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top

/-- Exact `L^p` norm bound for `oddReflect` (identical to `evenReflect` since `|-a| = |a|`). -/
lemma eLpNorm_oddReflect_le {d : ℕ} (k : Fin d) (c : ℝ) {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sym : ∀ x, x ∈ Ω ↔ reflectAt k c x ∈ Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : (Fin d → ℝ) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (Ω ∩ halfSpace k c))) :
    MemLp (oddReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) ∧
    eLpNorm (oddReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (Ω ∩ halfSpace k c)) := by
  have hev := eLpNorm_evenReflect_le k c hΩ_meas hΩ_sym hp hu
  have hnorm_eq : ∀ x, ‖oddReflect k c u x‖ = ‖evenReflect k c u x‖ := fun x ↦ by
    unfold oddReflect evenReflect; split_ifs <;> simp
  have haesm : AEStronglyMeasurable (oddReflect k c u) (volume.restrict Ω) := by
    have hsign : Measurable (fun x : Fin d → ℝ ↦ if c ≤ x k then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply k))
        measurable_const measurable_const
    have hmul : oddReflect k c u = fun x ↦
        (if c ≤ x k then (1 : ℝ) else -1) * evenReflect k c u x := by
      ext x; unfold oddReflect evenReflect; split_ifs <;> ring
    rw [hmul]
    exact hsign.aestronglyMeasurable.mul hev.1.aestronglyMeasurable
  have heq : eLpNorm (oddReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) =
      eLpNorm (evenReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) :=
    eLpNorm_congr_norm_ae haesm hev.1.aestronglyMeasurable (Eventually.of_forall hnorm_eq)
  exact ⟨memLp_iff.mpr (heq ▸ hev.1.eLpNorm_lt_top), heq ▸ hev.2⟩

/-- **General Reflection Extension Theorem on Symmetric Open Sets**:
if `Ω ⊆ ℝ^d` is open and symmetric under reflection across `{x_k = c}`, and
`u ∈ W^{1,p}(Ω ∩ {x_k > c})` (`1 ≤ p < ∞`), then `(evenReflect k c u, reflectGrad k c g)`
lies in `W^{1,p}(Ω)` with sharp `2^{1/p}` bounds on `u` and every weak partial derivative
(see [brezis2011], Theorem 9.7 and [evans2010], Section 5.4).
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.7" (relation := adapted)]
theorem symReflect_w1p {d : ℕ} (k : Fin d) (c : ℝ) {Ω : Set (Fin d → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sym : ∀ x, x ∈ Ω ↔ reflectAt k c x ∈ Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemW1pOpen (Ω ∩ halfSpace k c) p u g) :
    MemW1pOpen Ω p (evenReflect k c u) (reflectGrad k c g) ∧
    eLpNorm (evenReflect k c u) (ENNReal.ofReal p) (volume.restrict Ω) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (Ω ∩ halfSpace k c)) ∧
    ∀ j : Fin d,
      eLpNorm (reflectGrad k c g j) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
          eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (Ω ∩ halfSpace k c)) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set Ωp := Ω ∩ halfSpace k c
  set Ωm := Ω ∩ {x : Fin d → ℝ | x k < c}
  have hΩp_meas : MeasurableSet Ωp := hΩ.measurableSet.inter (isOpen_halfSpace k c).measurableSet
  have hΩm_meas : MeasurableSet Ωm :=
    hΩ.measurableSet.inter (isOpen_lt (continuous_apply k) continuous_const).measurableSet
  have hdisj_pm : Disjoint Ωp Ωm := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    exact not_lt_of_ge (show c ≤ x k from (show c < x k from hx1.2).le) (show x k < c from hx2.2)
  have hH_zero : volume {x : Fin d → ℝ | x k = c} = 0 := volume_hyperplane_eq_zero k c
  have heu := eLpNorm_evenReflect_le k c hΩ.measurableSet hΩ_sym hp hu.1
  have heg : ∀ j : Fin d,
      MemLp (reflectGrad k c g j) (ENNReal.ofReal p) (volume.restrict Ω) ∧
      eLpNorm (reflectGrad k c g j) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) * eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict Ωp) :=
    fun j ↦ by
      unfold reflectGrad; split_ifs
      · exact eLpNorm_oddReflect_le k c hΩ.measurableSet hΩ_sym hp (hu.2.1 j)
      · exact eLpNorm_evenReflect_le k c hΩ.measurableSet hΩ_sym hp (hu.2.1 j)
  refine ⟨⟨heu.1, fun j ↦ (heg j).1, fun j ↦ ?_⟩, heu.2, fun j ↦ (heg j).2⟩
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (heu.1.locallyIntegrable hp_ge1),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((heg j).1.locallyIntegrable hp_ge1),
    fun φ hφ hcs hφ_sub ↦ ?_⟩
  have hsplit_int : ∀ F : (Fin d → ℝ) → ℝ, (∀ x ∉ Ω, F x = 0) →
      IntegrableOn F Ωp volume → IntegrableOn F Ωm volume →
      ∫ x, F x = (∫ x in Ωp, F x) + ∫ x in Ωm, F x := fun F hF hp_i hm_i ↦ by
    have hae : F =ᵐ[volume] (Ωp ∪ Ωm).indicator F := by
      have hH_ae : ∀ᵐ x : Fin d → ℝ ∂volume, x k ≠ c := ae_iff.mpr (by simpa using hH_zero)
      filter_upwards [hH_ae] with x hx
      by_cases hxΩ : x ∈ Ω
      · rcases lt_or_gt_of_ne hx with hlt | hgt
        · simp [Ωm, hxΩ, hlt]
        · simp [Ωp, halfSpace, hxΩ, hgt]
      · have hnot : x ∉ Ωp ∪ Ωm := by rintro (h | h) <;> exact hxΩ h.1
        simp [hnot, hF x hxΩ]
    rw [integral_congr_ae hae, integral_indicator (hΩp_meas.union hΩm_meas),
      setIntegral_union hdisj_pm hΩm_meas hp_i hm_i]
  have hR_maps : reflectAt k c ⁻¹' Ωp = Ωm := by
    ext x; simp only [mem_preimage, Ωp, Ωm, halfSpace, mem_inter_iff, mem_ofPred_eq,
      reflectAt_coord_self, ← hΩ_sym x]
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩
  have hcov : ∀ f : (Fin d → ℝ) → ℝ,
      ∫ x in Ωm, f (reflectAt k c x) = ∫ x in Ωp, f x := fun f ↦ by
    have hmp := (measurePreserving_reflectAt k c).restrict_preimage hΩp_meas
    rw [hR_maps] at hmp
    exact hmp.integral_comp (reflectAtEquiv k c).measurableEmbedding f
  -- Test function decomposition: `ψ = φ + φ ∘ R` (for `j ≠ k`) or `φ - φ ∘ R` (for `j = k`).
  let sgn : ℝ := if j = k then -1 else 1
  let ψ : (Fin d → ℝ) → ℝ := fun x ↦ φ x + sgn * φ (reflectAt k c x)
  have hψ_c1 : ContDiff ℝ 1 ψ :=
    hφ.add (contDiff_const.mul (hφ.comp ((contDiff_reflectAt k c).of_le le_top)))
  have hψ_ts : tsupport ψ ⊆ Ω := by
    set K0 := tsupport φ ∪ reflectAt k c '' tsupport φ
    have hK0_cl : IsClosed K0 :=
      (hcs.isCompact.union (hcs.isCompact.image (continuous_reflectAt k c))).isClosed
    have hK0_sub : K0 ⊆ Ω := by
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hφ_sub hx
      · exact (hΩ_sym y).mp (hφ_sub hy)
    exact (closure_minimal (fun x hx ↦ by
      by_contra hnot; apply hx; dsimp [ψ]
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inl hm)
      have h2 : φ (reflectAt k c x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hnot (Or.inr ⟨reflectAt k c x, hm, reflectAt_invol k c x⟩)
      simp [h1, h2]) hK0_cl).trans hK0_sub
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact
      (hcs.isCompact.union (hcs.isCompact.image (continuous_reflectAt k c))) fun x hx ↦ by
        by_contra hnot; apply hx; dsimp [ψ]
        have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inl hm)
        have h2 : φ (reflectAt k c x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot (Or.inr ⟨reflectAt k c x, hm, reflectAt_invol k c x⟩)
        simp [h1, h2]
  have hpd_ψ : ∀ x, pDeriv j ψ x =
      pDeriv j φ x + pDeriv j φ (reflectAt k c x) := fun x ↦ by
    have h1 := (hφ.differentiable one_ne_zero x).hasFDerivAt
    have h2 := ((hφ.comp ((contDiff_reflectAt k c).of_le le_top)).differentiable one_ne_zero x
      |>.hasFDerivAt).const_mul sgn
    have hsum := h1.add h2
    have hcomp := pDeriv_comp_reflectAt k j c hφ x
    change fderiv ℝ (φ + fun y ↦ sgn * (φ ∘ reflectAt k c) y) x (Pi.single j 1) = _
    rw [hsum.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change pDeriv j φ x + sgn * pDeriv j (fun y ↦ φ (reflectAt k c y)) x = _
    rw [hcomp]
    dsimp [sgn]; split_ifs <;> ring
  -- Rewrite LHS and RHS as `∫_{Ωp} u * ∂_j ψ` and `∫_{Ωp} g j * ψ`.
  have hL_eq : ∫ x, evenReflect k c u x * pDeriv j φ x = ∫ x in Ωp, u x * pDeriv j ψ x := by
    have hi_p : IntegrableOn (fun x ↦ evenReflect k c u x * pDeriv j φ x) Ωp volume :=
      (integrableOn_mul_cont_cs hp hΩ.measurableSet heu.1 (continuous_pDeriv hφ j)
        (hasCompactSupport_pDeriv hcs j)).mono_set inter_subset_left
    have hi_m : IntegrableOn (fun x ↦ evenReflect k c u x * pDeriv j φ x) Ωm volume :=
      (integrableOn_mul_cont_cs hp hΩ.measurableSet heu.1 (continuous_pDeriv hφ j)
        (hasCompactSupport_pDeriv hcs j)).mono_set inter_subset_left
    rw [hsplit_int _ (fun x hx ↦ by
      simp [pDeriv_zero_of_notMem_tsupport j fun hm ↦ hx (hφ_sub hm)]) hi_p hi_m]
    have hp_eq : ∫ x in Ωp, evenReflect k c u x * pDeriv j φ x = ∫ x in Ωp, u x * pDeriv j φ x :=
      setIntegral_congr_fun hΩp_meas fun x hx ↦ by
        simp [evenReflect, (show c < x k from hx.2).le]
    have hm_eq : ∫ x in Ωm, evenReflect k c u x * pDeriv j φ x =
        ∫ x in Ωp, u x * pDeriv j φ (reflectAt k c x) := by
      have h1 : ∫ x in Ωm, evenReflect k c u x * pDeriv j φ x =
          ∫ x in Ωm, u (reflectAt k c x) * pDeriv j φ (reflectAt k c (reflectAt k c x)) :=
        setIntegral_congr_fun hΩm_meas fun x hx ↦ by
          simp [evenReflect, not_le.mpr (show x k < c from hx.2), reflectAt_invol]
      rw [h1]; exact hcov fun y ↦ u y * pDeriv j φ (reflectAt k c y)
    rw [hp_eq, hm_eq]
    have hi1 : IntegrableOn (fun x ↦ u x * pDeriv j φ x) Ωp volume :=
      integrableOn_mul_cont_cs hp hΩp_meas hu.1 (continuous_pDeriv hφ j)
        (hasCompactSupport_pDeriv hcs j)
    have hi2 : IntegrableOn (fun x ↦ u x * pDeriv j φ (reflectAt k c x)) Ωp volume :=
      integrableOn_mul_cont_cs hp hΩp_meas hu.1
        ((continuous_pDeriv hφ j).comp (continuous_reflectAt k c))
        (HasCompactSupport.of_support_subset_isCompact
          (hcs.isCompact.image (continuous_reflectAt k c)) fun x hx ↦ by
            by_contra hnot; apply hx
            exact pDeriv_zero_of_notMem_tsupport j fun hm ↦
              hnot ⟨reflectAt k c x, hm, reflectAt_invol k c x⟩)
    rw [← integral_add hi1 hi2]
    exact setIntegral_congr_fun hΩp_meas fun x _ ↦ by rw [hpd_ψ x]; ring
  have hR_eq : ∫ x, reflectGrad k c g j x * φ x = ∫ x in Ωp, g j x * ψ x := by
    have hi_p : IntegrableOn (fun x ↦ reflectGrad k c g j x * φ x) Ωp volume :=
      (integrableOn_mul_cont_cs hp hΩ.measurableSet (heg j).1 hφ.continuous hcs).mono_set
        inter_subset_left
    have hi_m : IntegrableOn (fun x ↦ reflectGrad k c g j x * φ x) Ωm volume :=
      (integrableOn_mul_cont_cs hp hΩ.measurableSet (heg j).1 hφ.continuous hcs).mono_set
        inter_subset_left
    rw [hsplit_int _ (fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)]) hi_p hi_m]
    have hp_eq : ∫ x in Ωp, reflectGrad k c g j x * φ x = ∫ x in Ωp, g j x * φ x :=
      setIntegral_congr_fun hΩp_meas fun x hx ↦ by
        unfold reflectGrad evenReflect oddReflect
        split_ifs <;> simp [(show c < x k from hx.2).le]
    have hm_eq : ∫ x in Ωm, reflectGrad k c g j x * φ x =
        ∫ x in Ωp, g j x * (sgn * φ (reflectAt k c x)) := by
      have h1 : ∫ x in Ωm, reflectGrad k c g j x * φ x =
          ∫ x in Ωm, g j (reflectAt k c x) * (sgn * φ (reflectAt k c (reflectAt k c x))) :=
        setIntegral_congr_fun hΩm_meas fun x hx ↦ by
          unfold reflectGrad evenReflect oddReflect; dsimp [sgn]
          split_ifs <;> simp [not_le.mpr (show x k < c from hx.2), reflectAt_invol]
      rw [h1]; exact hcov fun y ↦ g j y * (sgn * φ (reflectAt k c y))
    rw [hp_eq, hm_eq]
    have hi1 : IntegrableOn (fun x ↦ g j x * φ x) Ωp volume :=
      integrableOn_mul_cont_cs hp hΩp_meas (hu.2.1 j) hφ.continuous hcs
    have hi2 : IntegrableOn (fun x ↦ g j x * (sgn * φ (reflectAt k c x))) Ωp volume :=
      integrableOn_mul_cont_cs hp hΩp_meas (hu.2.1 j)
        (continuous_const.mul (hφ.continuous.comp (continuous_reflectAt k c)))
        (HasCompactSupport.of_support_subset_isCompact
          (hcs.isCompact.image (continuous_reflectAt k c)) fun x hx ↦ by
            by_contra hnot; apply hx
            have h0 : φ (reflectAt k c x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
              hnot ⟨reflectAt k c x, hm, reflectAt_invol k c x⟩
            simp [h0])
    rw [← integral_add hi1 hi2]
    exact setIntegral_congr_fun hΩp_meas fun x _ ↦ by dsimp [ψ]; ring
  rw [hL_eq, hR_eq]
  -- Cutoffs `χ_n(x) = herm3 ((x_k - c) / ε_n - 1)` with `ε_n = 1 / (n + 1)`.
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      |>.congr fun n ↦ by simp [ε]
  let χ : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ herm3 ((ε n)⁻¹ * x k + (-(ε n)⁻¹ * c - 1))
  have hχ_c1 : ∀ n, ContDiff ℝ 1 (χ n) := fun n ↦ contDiff_herm3_coord k _ _
  have hχ_arg : ∀ n (x : Fin d → ℝ),
      (ε n)⁻¹ * x k + (-(ε n)⁻¹ * c - 1) = (x k - c) / ε n - 1 := fun n x ↦ by
    rw [div_eq_mul_inv]; ring
  have hχ_zero : ∀ n x, x k ≤ c + ε n → χ n x = 0 := fun n x hx ↦ by
    dsimp [χ]; rw [hχ_arg]
    refine herm3_zero_of_le ?_
    have : (x k - c) / ε n ≤ 1 := (div_le_one (hε_pos n)).mpr (by linarith)
    linarith
  have hχ_one : ∀ n x, c + 2 * ε n ≤ x k → χ n x = 1 := fun n x hx ↦ by
    dsimp [χ]; rw [hχ_arg]
    refine herm3_one_of_ge ?_
    have : 2 ≤ (x k - c) / ε n := (le_div_iff₀ (hε_pos n)).mpr (by linarith)
    linarith
  have hχ_nn : ∀ n x, 0 ≤ χ n x := fun n x ↦ herm3_nonneg _
  have hχ_le : ∀ n x, χ n x ≤ 1 := fun n x ↦ herm3_le_one _
  have hχ_tendsto : ∀ x ∈ Ωp, Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := fun x hx ↦ by
    have hpos : 0 < (x k - c) / 2 := by linarith [show c < x k from hx.2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε_lim.eventually (gt_mem_nhds hpos)] with n hn
    symm; exact hχ_one n x (by linarith)
  have hχψ_sub : ∀ n, tsupport (fun x ↦ χ n x * ψ x) ⊆ Ωp := fun n ↦ by
    have hKsub : {x : Fin d → ℝ | c + ε n ≤ x k} ∩ tsupport ψ ⊆ Ωp :=
      fun x ⟨h1, h2⟩ ↦ ⟨hψ_ts h2, show c < x k by linarith [hε_pos n, show c + ε n ≤ x k from h1]⟩
    have hcl : IsClosed ({x : Fin d → ℝ | c + ε n ≤ x k} ∩ tsupport ψ) :=
      (isClosed_le continuous_const (continuous_apply k)).inter (isClosed_tsupport ψ)
    exact (closure_minimal (fun x hx ↦ by
      by_contra hnot; apply hx
      by_cases hmem : x ∈ tsupport ψ
      · have hlt : x k < c + ε n := by by_contra hge; exact hnot ⟨not_lt.mp hge, hmem⟩
        simp [hχ_zero n x hlt.le]
      · simp [image_eq_zero_of_notMem_tsupport hmem]) hcl).trans hKsub
  have hχψ_cs : ∀ n, HasCompactSupport (fun x ↦ χ n x * ψ x) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun x hx ↦ by
      by_contra hnot; apply hx; simp [image_eq_zero_of_notMem_tsupport hnot]
  have hu_pd_int : IntegrableOn (fun x ↦ u x * pDeriv j ψ x) Ωp volume :=
    integrableOn_mul_cont_cs hp hΩp_meas hu.1 (continuous_pDeriv hψ_c1 j)
      (hasCompactSupport_pDeriv hψ_cs j)
  have hg_ψ_int : IntegrableOn (fun x ↦ g j x * ψ x) Ωp volume :=
    integrableOn_mul_cont_cs hp hΩp_meas (hu.2.1 j) hψ_c1.continuous hψ_cs
  have hlim_rhs : Tendsto (fun n ↦ - ∫ x in Ωp, g j x * (χ n x * ψ x))
      atTop (𝓝 (- ∫ x in Ωp, g j x * ψ x)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖g j x * ψ x‖)
      (fun n ↦ (hu.2.1 j).aestronglyMeasurable.mul
        ((hχ_c1 n).continuous.aestronglyMeasurable.mul hψ_c1.continuous.aestronglyMeasurable))
      hg_ψ_int.norm (fun n ↦ (ae_restrict_iff' hΩp_meas).mpr (Eventually.of_forall fun x _ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hχ_nn n x)]
        calc ‖g j x‖ * (χ n x * ‖ψ x‖)
            ≤ ‖g j x‖ * (1 * ‖ψ x‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hχ_le n x) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖g j x‖ * ‖ψ x‖ := by ring))
      ((ae_restrict_iff' hΩp_meas).mpr (Eventually.of_forall fun x hx ↦ by
        have ht := (hχ_tendsto x hx).mul_const (ψ x)
        rw [one_mul] at ht
        exact ht.const_mul (g j x))))
  have hlim_t1 : Tendsto (fun n ↦ ∫ x in Ωp, u x * (χ n x * pDeriv j ψ x))
      atTop (𝓝 (∫ x in Ωp, u x * pDeriv j ψ x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x * pDeriv j ψ x‖)
      (fun n ↦ hu.1.aestronglyMeasurable.mul
        ((hχ_c1 n).continuous.aestronglyMeasurable.mul
          (continuous_pDeriv hψ_c1 j).aestronglyMeasurable))
      hu_pd_int.norm (fun n ↦ (ae_restrict_iff' hΩp_meas).mpr (Eventually.of_forall fun x _ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hχ_nn n x)]
        calc ‖u x‖ * (χ n x * ‖pDeriv j ψ x‖)
            ≤ ‖u x‖ * (1 * ‖pDeriv j ψ x‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hχ_le n x) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖u x‖ * ‖pDeriv j ψ x‖ := by ring))
      ((ae_restrict_iff' hΩp_meas).mpr (Eventually.of_forall fun x hx ↦ by
        have ht := (hχ_tendsto x hx).mul_const (pDeriv j ψ x)
        rw [one_mul] at ht
        exact ht.const_mul (u x)))
  -- Boundary term `∫_{Ωp} u x * (pDeriv j (χ n) x * ψ x) → 0`.
  have hlim_t2 : Tendsto (fun n ↦ ∫ x in Ωp, u x * (pDeriv j (χ n) x * ψ x))
      atTop (𝓝 0) := by
    by_cases hjk : j = k
    · subst hjk
      have hψ_vanish : ∀ x, x j = c → ψ x = 0 := fun x hx ↦ by
        have hRx : reflectAt j c x = x := by
          ext i; by_cases hi : i = j
          · subst hi; simp [reflectAt, hx]; ring
          · simp [reflectAt, hi]
        dsimp [ψ, sgn]; rw [hRx]; simp
      obtain ⟨Mψ, hMψ⟩ :=
        hψ_cs.isCompact.exists_bound_of_continuousOn (continuous_pDeriv hψ_c1 j).continuousOn
      have hpd_le : ∀ x, ‖pDeriv j ψ x‖ ≤ max Mψ 0 := fun x ↦ by
        by_cases hx : x ∈ tsupport ψ
        · exact (hMψ x hx).trans (le_max_left _ _)
        · rw [pDeriv_zero_of_notMem_tsupport j hx, norm_zero]; exact le_max_right _ _
      -- Mean Value Theorem along coordinate `j`: `|ψ x| ≤ max Mψ 0 * (x j - c)` for `c < x j`.
      have hψ_lip : ∀ x, c < x j → ‖ψ x‖ ≤ max Mψ 0 * (x j - c) := fun x hx ↦ by
        let γ : ℝ → Fin d → ℝ := fun t ↦ Function.update x j t
        have hder : ∀ t : ℝ, HasDerivAt (ψ ∘ γ) (pDeriv j ψ (γ t)) t := fun t ↦ by
          have hγ : HasDerivAt γ (Pi.single j 1) t := by
            let e : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi fun i : Fin d ↦
              if i = j then ContinuousLinearMap.id ℝ ℝ else 0
            have hf : HasFDerivAt γ e t := by
              rw [hasFDerivAt_pi]; intro i
              by_cases hi : i = j
              · subst hi
                simp only [Function.update_self, ↓reduceIte]
                rw [hasFDerivAt_iff_isLittleO_nhds_zero]; simp
              · simpa [γ, e, hi] using (hasDerivAt_const t (x i)).hasFDerivAt
            have he1 : e 1 = Pi.single j 1 := by
              ext i; by_cases hi : i = j <;> simp [e, hi]
            exact he1 ▸ hf.hasDerivAt
          exact ((hψ_c1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ)
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ ∘ γ)
          (s := Icc c (x j)) (C := max Mψ 0) (fun t _ ↦ (hder t).hasDerivWithinAt)
          (fun t _ ↦ hpd_le (γ t)) (convex_Icc c (x j))
          ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩
        have h0 : (ψ ∘ γ) c = 0 := hψ_vanish (γ c) (by simp [γ])
        have h1 : (ψ ∘ γ) (x j) = ψ x := by
          dsimp [Function.comp, γ]; congr 1; ext i
          by_cases hi : i = j <;> simp [hi]
        rw [h1, h0, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr hx.le)] at hmv
        exact hmv
      -- Uniform dominating function `4 * max Mψ 0 * ‖u x‖` on `Ωp ∩ tsupport ψ`.
      have hdom_int : IntegrableOn (fun x ↦ (4 * max Mψ 0) * ‖u x‖)
          (Ωp ∩ tsupport ψ) volume := by
        have : IsFiniteMeasure (volume.restrict (Ωp ∩ tsupport ψ)) :=
          ⟨by
            rw [Measure.restrict_apply_univ]
            exact lt_of_le_of_lt (measure_mono (s := Ωp ∩ tsupport ψ) (t := tsupport ψ)
              inter_subset_right) hψ_cs.isCompact.measure_lt_top⟩
        have hu_i : IntegrableOn u (Ωp ∩ tsupport ψ) volume :=
          memLp_one_iff_integrable.mp
            ((hu.1.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).mono_exponent
              hp_ge1)
        exact hu_i.norm.const_mul (4 * max Mψ 0)
      have hdom_Ωp : IntegrableOn
          ((Ωp ∩ tsupport ψ).indicator fun x ↦ (4 * max Mψ 0) * ‖u x‖) Ωp volume := by
        have hS := hΩp_meas.inter (isClosed_tsupport ψ).measurableSet
        rw [IntegrableOn, integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS,
          inter_eq_left.mpr (inter_subset_left : Ωp ∩ tsupport ψ ⊆ Ωp)]
        exact hdom_int
      have hbd_n : ∀ n, ∀ x ∈ Ωp,
          ‖u x * (pDeriv j (χ n) x * ψ x)‖ ≤
            (Ωp ∩ tsupport ψ).indicator (fun y ↦ (4 * max Mψ 0) * ‖u y‖) x := fun n x hx ↦ by
        by_cases hmem : x ∈ tsupport ψ
        · rw [Set.indicator_of_mem (s := Ωp ∩ tsupport ψ) ⟨hx, hmem⟩]
          have hpd_χ : pDeriv j (χ n) x =
              (ε n)⁻¹ * herm3Deriv ((x j - c) / ε n - 1) := by
            dsimp [χ]; rw [pDeriv_herm3_coord, ite_eq_left rfl, hχ_arg]
          rw [hpd_χ, norm_mul, norm_mul, norm_mul,
            Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le),
            Real.norm_of_nonneg (herm3Deriv_nonneg _)]
          by_cases hstrip : x j ≤ c + 2 * ε n
          · have h1 : (ε n)⁻¹ * herm3Deriv ((x j - c) / ε n - 1) ≤ (ε n)⁻¹ * 2 :=
              mul_le_mul_of_nonneg_left (herm3Deriv_le_two _) (inv_nonneg.mpr (hε_pos n).le)
            have h2 : ‖ψ x‖ ≤ max Mψ 0 * (2 * ε n) :=
              (hψ_lip x hx.2).trans (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
            have hmul : (ε n)⁻¹ * herm3Deriv ((x j - c) / ε n - 1) * ‖ψ x‖ ≤ 4 * max Mψ 0 := by
              calc (ε n)⁻¹ * herm3Deriv ((x j - c) / ε n - 1) * ‖ψ x‖
                  ≤ ((ε n)⁻¹ * 2) * (max Mψ 0 * (2 * ε n)) :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = 4 * max Mψ 0 := by field_simp [(hε_pos n).ne']; ring
            calc ‖u x‖ * ((ε n)⁻¹ * herm3Deriv ((x j - c) / ε n - 1) * ‖ψ x‖)
                ≤ ‖u x‖ * (4 * max Mψ 0) :=
                  mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
              _ = 4 * max Mψ 0 * ‖u x‖ := by ring
          · push Not at hstrip
            have hge : 1 ≤ (x j - c) / ε n - 1 := by
              have : 2 ≤ (x j - c) / ε n := (le_div_iff₀ (hε_pos n)).mpr (by linarith)
              linarith
            rw [herm3Deriv_zero_of_ge hge]
            simp only [Real.norm_eq_abs, mul_zero, zero_mul, ge_iff_le]; positivity
        · rw [Set.indicator_of_notMem fun h ↦ hmem h.2,
            image_eq_zero_of_notMem_tsupport hmem]; simp
      have hzero_lim : Tendsto (fun n ↦ ∫ x in Ωp, u x * (pDeriv j (χ n) x * ψ x))
          atTop (𝓝 (∫ _ in Ωp, (0 : ℝ))) :=
        tendsto_integral_of_dominated_convergence
          ((Ωp ∩ tsupport ψ).indicator fun y ↦ (4 * max Mψ 0) * ‖u y‖)
          (fun n ↦ hu.1.aestronglyMeasurable.mul
            ((continuous_pDeriv (hχ_c1 n) j).aestronglyMeasurable.mul
              hψ_c1.continuous.aestronglyMeasurable))
          hdom_Ωp (fun n ↦ (ae_restrict_iff' hΩp_meas).mpr
            (Eventually.of_forall fun x hx ↦ hbd_n n x hx))
          ((ae_restrict_iff' hΩp_meas).mpr (Eventually.of_forall fun x hx ↦ by
            have hpos : 0 < (x j - c) / 2 := by linarith [show c < x j from hx.2]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hε_lim.eventually (gt_mem_nhds hpos)] with n hn
            have hpd0 : pDeriv j (χ n) x = 0 := by
              dsimp [χ]; rw [pDeriv_herm3_coord, ite_eq_left rfl, hχ_arg]
              have hge : 1 ≤ (x j - c) / ε n - 1 := by
                have : 2 ≤ (x j - c) / ε n := (le_div_iff₀ (hε_pos n)).mpr (by linarith)
                linarith
              rw [herm3Deriv_zero_of_ge hge, mul_zero]
            simp [hpd0]))
      simpa using hzero_lim
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      symm; refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      have h0 : pDeriv j (χ n) x = 0 := by
        dsimp [χ]; rw [pDeriv_herm3_coord, ite_eq_right hjk]
      simp [h0]
  have hlim_lhs : Tendsto (fun n ↦ ∫ x, u x * pDeriv j (fun y ↦ χ n y * ψ y) x)
      atTop (𝓝 (∫ x in Ωp, u x * pDeriv j ψ x)) := by
    have hsum := hlim_t1.add hlim_t2
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    have hsup : ∀ x, x ∉ Ωp → u x * pDeriv j (fun y ↦ χ n y * ψ y) x = 0 := fun x hx ↦ by
      simp [pDeriv_zero_of_notMem_tsupport j fun hm ↦ hx (hχψ_sub n hm)]
    have hcon : ∫ x, u x * pDeriv j (fun y ↦ χ n y * ψ y) x =
        ∫ x in Ωp, u x * pDeriv j (fun y ↦ χ n y * ψ y) x := by
      rw [← integral_indicator hΩp_meas]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Ωp <;> simp [hx, hsup x])
    rw [hcon]
    have hi1 : IntegrableOn (fun x ↦ u x * (χ n x * pDeriv j ψ x)) Ωp volume :=
      integrableOn_mul_cont_cs hp hΩp_meas hu.1
        ((hχ_c1 n).continuous.mul (continuous_pDeriv hψ_c1 j))
        (HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun x hx ↦ by
          by_contra hnot; apply hx
          simp [pDeriv_zero_of_notMem_tsupport j hnot])
    have hi2 : IntegrableOn (fun x ↦ u x * (pDeriv j (χ n) x * ψ x)) Ωp volume :=
      integrableOn_mul_cont_cs hp hΩp_meas hu.1
        ((continuous_pDeriv (hχ_c1 n) j).mul hψ_c1.continuous) hψ_cs.mul_left
    rw [← integral_add hi1 hi2]
    exact setIntegral_congr_fun hΩp_meas fun x _ ↦ by
      rw [pDeriv_mul (hχ_c1 n) hψ_c1 j x]; ring
  have hlim_rhs' : Tendsto (fun n ↦ - ∫ x, g j x * (χ n x * ψ x))
      atTop (𝓝 (- ∫ x in Ωp, g j x * ψ x)) := by
    refine hlim_rhs.congr fun n ↦ ?_
    congr 1; rw [← integral_indicator hΩp_meas]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Ωp
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχψ_sub n hm)])
  have hibp_eq : ∀ n, ∫ x, u x * pDeriv j (fun y ↦ χ n y * ψ y) x =
      - ∫ x, g j x * (χ n x * ψ x) := fun n ↦
    (hu.2.2 j).2.2 (fun y ↦ χ n y * ψ y) ((hχ_c1 n).mul hψ_c1) (hχψ_cs n) (hχψ_sub n)
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs'.congr fun n ↦ (hibp_eq n).symm)

/-- **Half-Space Reflection Extension Theorem (`E : W^{1,p}(ℝ^d_+) → W^{1,p}(ℝ^d)`)**:
for any `d`, coordinate `k : Fin d`, and `1 ≤ p < ∞`, even reflection extends any
`u ∈ W^{1,p}(ℝ^d_+)` (with NO zero boundary condition) to `W^{1,p}(ℝ^d)` with exact
`2^{1/p}` operator norm bound on `u` and every weak partial derivative
(see [brezis2011], Theorem 9.7 and [evans2010], Section 5.4). -/
@[main_result, cite brezis2011 "Theorem 9.7 (half-space reflection)" (relation := specializes)]
theorem halfSpace_reflect_w1p {d : ℕ} (k : Fin d) {p : ℝ} (hp : 1 ≤ p)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemW1pOpen (upperHalfSpace k) p u g) :
    MemW1pOpen univ p (evenReflect k 0 u) (reflectGrad k 0 g) ∧
    eLpNorm (evenReflect k 0 u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (upperHalfSpace k)) ∧
    ∀ j : Fin d,
      eLpNorm (reflectGrad k 0 g j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
          eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (upperHalfSpace k)) := by
  have hu' : MemW1pOpen (univ ∩ halfSpace k 0) p u g := by
    simpa [upperHalfSpace] using hu
  have h := symReflect_w1p k 0 isOpen_univ (fun _ ↦ by simp) hp hu'
  simpa [upperHalfSpace] using h

/-! ## Section 3: Iterated Reflection + Cutoff Extension on Open Boxes `Q = ∏_i (a_i, b_i)` -/

/-- One-coordinate symmetric strip extension: reflects `(a_k, b_k)` left across `a_k` and right
across `b_k`, extending to `(2a_k - b_k, 3b_k - 2a_k)` with `4^{1/p}` norm factor. -/
private lemma strip_reflect_both_sides {d : ℕ} (k : Fin d) {p : ℝ} (hp : 1 ≤ p)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemW1pOpen (openBox a b) p u g) :
    let a' : Fin d → ℝ := Function.update a k (a k - (b k - a k))
    let b' : Fin d → ℝ := Function.update b k (b k + (b k - a k))
    ∃ (u' : (Fin d → ℝ) → ℝ) (g' : Fin d → (Fin d → ℝ) → ℝ),
      MemW1pOpen (openBox a' b') p u' g' ∧
      (∀ x ∈ openBox a b, u' x = u x) ∧
      (∀ j, ∀ x ∈ openBox a b, g' j x = g j x) ∧
      eLpNorm u' (ENNReal.ofReal p) (volume.restrict (openBox a' b')) ≤
        ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
          eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b)) ∧
      ∀ j : Fin d,
        eLpNorm (g' j) (ENNReal.ofReal p) (volume.restrict (openBox a' b')) ≤
          ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
            eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) := by
  have hp_pos : 0 < p := by linarith
  -- Step 1: reflect across `{x_k = a_k}` from `(a_k, b_k)` to `(2a_k - b_k, b_k)`.
  let a1 : Fin d → ℝ := Function.update a k (2 * a k - b k)
  let Ω1 : Set (Fin d → ℝ) := openBox a1 b
  have hΩ1_sym : ∀ x, x ∈ Ω1 ↔ reflectAt k (a k) x ∈ Ω1 := fun x ↦ by
    simp only [Ω1, openBox, mem_ofPred_eq]
    constructor <;> intro hx i <;> by_cases hi : i = k
    · subst hi; have := hx i; simp [a1, reflectAt_coord_self] at this ⊢; constructor <;> linarith
    · simpa [a1, reflectAt_coord_ne _ _ hi] using hx i
    · subst hi; have := hx i; simp [a1, reflectAt_coord_self] at this ⊢; constructor <;> linarith
    · simpa [a1, reflectAt_coord_ne _ _ hi] using hx i
  have hΩ1_half : Ω1 ∩ halfSpace k (a k) = openBox a b := by
    ext x; simp only [Ω1, openBox, halfSpace, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hk⟩ i
      by_cases hi : i = k
      · subst hi; exact ⟨hk, (hx i).2⟩
      · simpa [a1, hi] using hx i
    · intro hx; refine ⟨fun i ↦ ?_, (hx k).1⟩
      by_cases hi : i = k
      · subst hi; simp [a1]; constructor <;> linarith [hab i, (hx i).1, (hx i).2]
      · simpa [a1, hi] using hx i
  have hs1 := symReflect_w1p k (a k) (isOpen_openBox a1 b) hΩ1_sym hp (hΩ1_half.symm ▸ hu)
  let u1 := evenReflect k (a k) u
  let g1 := reflectGrad k (a k) g
  -- Step 2: reflect across `{x_k = b_k}` by flipping `y ↦ -y` across `b_k`.
  let a2 : Fin d → ℝ := Function.update a k (a k - (b k - a k))
  let b2 : Fin d → ℝ := Function.update b k (b k + (b k - a k))
  let Ω2 : Set (Fin d → ℝ) := openBox a2 b2
  -- Use `u1` on `Ω1` reflected across `b_k`: `u2 x = if x_k ≤ b_k then u1 x else u1 (R_{b_k} x)`.
  -- Apply `symReflect_w1p` to `v1 x := u1 (reflectAt k (b k) x)` on `Ω2 ∩ {x_k > b_k}`.
  let Ω2_sym : Set (Fin d → ℝ) := openBox a1 (Function.update b k (3 * b k - 2 * a k))
  have hsub_Ω2 : Ω2 ⊆ Ω2_sym := fun x hx i ↦ by
    have hxi := hx i
    by_cases hi : i = k
    · subst hi; simp [a2, b2, a1] at hxi ⊢; constructor <;> linarith [hab i, hxi.1, hxi.2]
    · simpa [a2, b2, a1, hi] using hxi
  have hΩ2_sym : ∀ x, x ∈ Ω2_sym ↔ reflectAt k (b k) x ∈ Ω2_sym := fun x ↦ by
    simp only [Ω2_sym, openBox, mem_ofPred_eq]
    constructor <;> intro hx i <;> by_cases hi : i = k
    · subst hi; have := hx i; simp [a1, reflectAt_coord_self] at this ⊢; constructor <;> linarith
    · simpa [a1, reflectAt_coord_ne _ _ hi] using hx i
    · subst hi; have := hx i; simp [a1, reflectAt_coord_self] at this ⊢; constructor <;> linarith
    · simpa [a1, reflectAt_coord_ne _ _ hi] using hx i
  have hR_b_maps : ∀ x, x ∈ Ω2_sym ∩ halfSpace k (b k) ↔ reflectAt k (b k) x ∈ Ω1 := fun x ↦ by
    simp only [Ω2_sym, Ω1, openBox, halfSpace, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hgt⟩ i
      by_cases hi : i = k
      · subst hi; have := hx i; simp [a1] at this ⊢; constructor <;> linarith
      · have hne := reflectAt_coord_ne (b k) x hi; simpa [a1, hi, hne] using hx i
    · intro hx; refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = k
        · subst hi; have := hx i; simp [a1] at this ⊢; constructor <;> linarith
        · have hne := reflectAt_coord_ne (b k) x hi; simpa [a1, hi, hne] using hx i
      · have := hx k; simp [a1] at this; linarith
  let v1 : (Fin d → ℝ) → ℝ := fun x ↦ u1 (reflectAt k (b k) x)
  let gv1 : Fin d → (Fin d → ℝ) → ℝ := fun j x ↦
    if j = k then - g1 j (reflectAt k (b k) x) else g1 j (reflectAt k (b k) x)
  have hmp_b := measurePreserving_reflectAt k (b k)
  have hpre_b : reflectAt k (b k) ⁻¹' Ω1 = Ω2_sym ∩ halfSpace k (b k) := by
    ext x; exact (hR_b_maps x).symm
  have hv1_mem : MemLp v1 (ENNReal.ofReal p) (volume.restrict (Ω2_sym ∩ halfSpace k (b k))) := by
    have hmp := hmp_b.restrict_preimage (isOpen_openBox a1 b).measurableSet
    rw [hpre_b] at hmp
    exact hs1.1.1.comp_measurePreserving hmp
  have hv1_norm : eLpNorm v1 (ENNReal.ofReal p) (volume.restrict (Ω2_sym ∩ halfSpace k (b k))) =
      eLpNorm u1 (ENNReal.ofReal p) (volume.restrict Ω1) := by
    have hmp := hmp_b.restrict_preimage (isOpen_openBox a1 b).measurableSet
    rw [hpre_b] at hmp
    exact eLpNorm_comp_measurePreserving hs1.1.1.aestronglyMeasurable hmp
  have hgv1_mem : ∀ j,
      MemLp (gv1 j) (ENNReal.ofReal p) (volume.restrict (Ω2_sym ∩ halfSpace k (b k))) := fun j ↦ by
    have hmp := hmp_b.restrict_preimage (isOpen_openBox a1 b).measurableSet
    rw [hpre_b] at hmp
    have hm := (hs1.1.2.1 j).comp_measurePreserving hmp
    dsimp [gv1]; split_ifs
    · exact hm.neg
    · exact hm
  have hgv1_norm : ∀ j,
      eLpNorm (gv1 j) (ENNReal.ofReal p) (volume.restrict (Ω2_sym ∩ halfSpace k (b k))) =
        eLpNorm (g1 j) (ENNReal.ofReal p) (volume.restrict Ω1) := fun j ↦ by
    have hmp := hmp_b.restrict_preimage (isOpen_openBox a1 b).measurableSet
    rw [hpre_b] at hmp
    have hn : eLpNorm (fun x ↦ g1 j (reflectAt k (b k) x)) (ENNReal.ofReal p)
        (volume.restrict (Ω2_sym ∩ halfSpace k (b k))) =
        eLpNorm (g1 j) (ENNReal.ofReal p) (volume.restrict Ω1) :=
      eLpNorm_comp_measurePreserving (hs1.1.2.1 j).aestronglyMeasurable hmp
    dsimp [gv1]; split_ifs
    · rw [show (fun x ↦ -g1 j (reflectAt k (b k) x)) =
          -(fun x ↦ g1 j (reflectAt k (b k) x)) from rfl, eLpNorm_neg]
      exact hn
    · exact hn
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hv1_weak : ∀ j, HasWeakPartialOpen (Ω2_sym ∩ halfSpace k (b k)) j v1 (gv1 j) := fun j ↦ by
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hv1_mem.locallyIntegrable hp_ge1),
      locallyIntegrableOn_of_locallyIntegrable_restrict ((hgv1_mem j).locallyIntegrable hp_ge1),
      fun φ hφ hcs hφ_sub ↦ ?_⟩
    let φR : (Fin d → ℝ) → ℝ := fun y ↦ φ (reflectAt k (b k) y)
    have hφR_c1 : ContDiff ℝ 1 φR := hφ.comp ((contDiff_reflectAt k (b k)).of_le le_top)
    have hφR_cs : HasCompactSupport φR :=
      HasCompactSupport.of_support_subset_isCompact
        (hcs.isCompact.image (continuous_reflectAt k (b k))) fun y hy ↦ by
          by_contra hnot; apply hy
          exact image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦
            hnot ⟨reflectAt k (b k) y, hm, reflectAt_invol k (b k) y⟩
    have hφR_sub : tsupport φR ⊆ Ω1 := by
      have hK0_cl : IsClosed (reflectAt k (b k) '' tsupport φ) :=
        (hcs.isCompact.image (continuous_reflectAt k (b k))).isClosed
      have hK0_sub : reflectAt k (b k) '' tsupport φ ⊆ Ω1 := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hR_b_maps x).mp (hφ_sub hx)
      exact (closure_minimal (fun y hy ↦
        (⟨reflectAt k (b k) y, subset_tsupport φ (by simpa [φR] using hy),
          reflectAt_invol k (b k) y⟩ : y ∈ reflectAt k (b k) '' tsupport φ)) hK0_cl).trans hK0_sub
    have hw := (hs1.1.2.2 j).2.2 φR hφR_c1 hφR_cs hφR_sub
    have hl : ∫ x, v1 x * pDeriv j φ x =
        (if j = k then -1 else 1) * ∫ y, u1 y * pDeriv j φR y := by
      rw [← (measurePreserving_reflectAt k (b k)).integral_comp
        (reflectAtEquiv k (b k)).measurableEmbedding (fun y ↦ u1 y * pDeriv j φR y),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hpd := pDeriv_comp_reflectAt k j (b k) hφ (reflectAt k (b k) x)
      rw [reflectAt_invol] at hpd
      dsimp [v1, φR]; rw [hpd]; split_ifs <;> ring
    have hr : ∫ x, gv1 j x * φ x =
        (if j = k then -1 else 1) * ∫ y, g1 j y * φR y := by
      rw [← (measurePreserving_reflectAt k (b k)).integral_comp
        (reflectAtEquiv k (b k)).measurableEmbedding (fun y ↦ g1 j y * φR y), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp [gv1, φR]; rw [reflectAt_invol]; split_ifs <;> ring
    rw [hl, hr, hw]; ring
  have hs2 := symReflect_w1p k (b k) (isOpen_openBox _ _) hΩ2_sym hp ⟨hv1_mem, hgv1_mem, hv1_weak⟩
  -- Pull back by `reflectAt k (b k)` to obtain `(u', g')` matching `(u, g)` on `openBox a b`.
  let u' : (Fin d → ℝ) → ℝ := fun x ↦ evenReflect k (b k) v1 (reflectAt k (b k) x)
  let g' : Fin d → (Fin d → ℝ) → ℝ := fun j x ↦
    if j = k then - reflectGrad k (b k) gv1 j (reflectAt k (b k) x)
    else reflectGrad k (b k) gv1 j (reflectAt k (b k) x)
  have h2sq : ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) =
      ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmp2 := hmp_b.restrict_preimage
    (isOpen_openBox a1 (Function.update b k (3 * b k - 2 * a k))).measurableSet
  have hpre2 : reflectAt k (b k) ⁻¹' Ω2_sym = Ω2_sym := by
    ext x; exact (hΩ2_sym x).symm
  rw [hpre2] at hmp2
  have hu'_mem : MemLp u' (ENNReal.ofReal p) (volume.restrict Ω2_sym) :=
    hs2.1.1.comp_measurePreserving hmp2
  have hg'_mem : ∀ j, MemLp (g' j) (ENNReal.ofReal p) (volume.restrict Ω2_sym) := fun j ↦ by
    have hm := (hs2.1.2.1 j).comp_measurePreserving hmp2
    dsimp [g']; split_ifs
    · exact hm.neg
    · exact hm
  have hu'_weak : ∀ j, HasWeakPartialOpen Ω2_sym j u' (g' j) := fun j ↦ by
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hu'_mem.locallyIntegrable hp_ge1),
      locallyIntegrableOn_of_locallyIntegrable_restrict ((hg'_mem j).locallyIntegrable hp_ge1),
      fun φ hφ hcs hφ_sub ↦ ?_⟩
    let φR : (Fin d → ℝ) → ℝ := fun y ↦ φ (reflectAt k (b k) y)
    have hφR_c1 : ContDiff ℝ 1 φR := hφ.comp ((contDiff_reflectAt k (b k)).of_le le_top)
    have hφR_cs : HasCompactSupport φR :=
      HasCompactSupport.of_support_subset_isCompact
        (hcs.isCompact.image (continuous_reflectAt k (b k))) fun y hy ↦ by
          by_contra hnot; apply hy
          exact image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦
            hnot ⟨reflectAt k (b k) y, hm, reflectAt_invol k (b k) y⟩
    have hφR_sub : tsupport φR ⊆ Ω2_sym := by
      have hK0_cl : IsClosed (reflectAt k (b k) '' tsupport φ) :=
        (hcs.isCompact.image (continuous_reflectAt k (b k))).isClosed
      have hK0_sub : reflectAt k (b k) '' tsupport φ ⊆ Ω2_sym := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hΩ2_sym x).mp (hφ_sub hx)
      exact (closure_minimal (fun y hy ↦
        (⟨reflectAt k (b k) y, subset_tsupport φ (by simpa [φR] using hy),
          reflectAt_invol k (b k) y⟩ : y ∈ reflectAt k (b k) '' tsupport φ)) hK0_cl).trans hK0_sub
    have hw := (hs2.1.2.2 j).2.2 φR hφR_c1 hφR_cs hφR_sub
    have hl : ∫ x, u' x * pDeriv j φ x =
        (if j = k then -1 else 1) * ∫ y, evenReflect k (b k) v1 y * pDeriv j φR y := by
      rw [← (measurePreserving_reflectAt k (b k)).integral_comp
        (reflectAtEquiv k (b k)).measurableEmbedding
        (fun y ↦ evenReflect k (b k) v1 y * pDeriv j φR y),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hpd := pDeriv_comp_reflectAt k j (b k) hφ (reflectAt k (b k) x)
      rw [reflectAt_invol] at hpd
      dsimp [u', φR]; rw [hpd]; split_ifs <;> ring
    have hr : ∫ x, g' j x * φ x =
        (if j = k then -1 else 1) * ∫ y, reflectGrad k (b k) gv1 j y * φR y := by
      rw [← (measurePreserving_reflectAt k (b k)).integral_comp
        (reflectAtEquiv k (b k)).measurableEmbedding (fun y ↦ reflectGrad k (b k) gv1 j y * φR y),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp [g', φR]; rw [reflectAt_invol]; split_ifs <;> ring
    rw [hl, hr, hw]; ring
  refine ⟨u', g',
    ⟨hu'_mem.mono_measure (Measure.restrict_mono hsub_Ω2 le_rfl),
      fun j ↦ (hg'_mem j).mono_measure (Measure.restrict_mono hsub_Ω2 le_rfl),
      fun j ↦ ⟨((hu'_weak j).1.mono_set hsub_Ω2), ((hu'_weak j).2.1.mono_set hsub_Ω2),
        fun φ hφ hcs hsub ↦ (hu'_weak j).2.2 φ hφ hcs (hsub.trans hsub_Ω2)⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hge : b k ≤ reflectAt k (b k) x k := by simp; linarith [(hx k).2]
    have hge_a : a k ≤ x k := (hx k).1.le
    dsimp [u', evenReflect, v1, u1]
    rw [ite_eq_left hge, reflectAt_invol, ite_eq_left hge_a]
  · intro j x hx
    have hge : b k ≤ reflectAt k (b k) x k := by simp; linarith [(hx k).2]
    have hge_a : a k ≤ x k := (hx k).1.le
    dsimp [g', reflectGrad, gv1, g1]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, oddReflect, ite_eq_left hge, reflectAt_invol, ite_eq_left hge_a,
        neg_neg]
    · simp only [ite_eq_right hjk, evenReflect, ite_eq_left hge, reflectAt_invol, ite_eq_left hge_a]
  · calc eLpNorm u' (ENNReal.ofReal p) (volume.restrict Ω2)
        ≤ eLpNorm u' (ENNReal.ofReal p) (volume.restrict Ω2_sym) :=
          eLpNorm_mono_measure u' (Measure.restrict_mono hsub_Ω2 le_rfl)
      _ = eLpNorm (evenReflect k (b k) v1) (ENNReal.ofReal p) (volume.restrict Ω2_sym) :=
          eLpNorm_comp_measurePreserving hs2.1.1.aestronglyMeasurable hmp2
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
            eLpNorm v1 (ENNReal.ofReal p) (volume.restrict (Ω2_sym ∩ halfSpace k (b k))) :=
          hs2.2.1
      _ = ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
            eLpNorm u1 (ENNReal.ofReal p) (volume.restrict Ω1) := by rw [hv1_norm]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
            (ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
              eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))) :=
          mul_le_mul' le_rfl (hΩ1_half ▸ hs1.2.1)
      _ = ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
            eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b)) := by
          rw [← mul_assoc, h2sq]
  · intro j
    have hn : eLpNorm (g' j) (ENNReal.ofReal p) (volume.restrict Ω2_sym) =
        eLpNorm (reflectGrad k (b k) gv1 j) (ENNReal.ofReal p) (volume.restrict Ω2_sym) := by
      have hm := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
        (hs2.1.2.1 j).aestronglyMeasurable hmp2
      dsimp [g']; split_ifs
      · change eLpNorm (-(reflectGrad k (b k) gv1 j ∘ reflectAt k (b k)))
          (ENNReal.ofReal p) (volume.restrict Ω2_sym) = _
        rw [eLpNorm_neg]; exact hm
      · exact hm
    calc eLpNorm (g' j) (ENNReal.ofReal p) (volume.restrict Ω2)
        ≤ eLpNorm (g' j) (ENNReal.ofReal p) (volume.restrict Ω2_sym) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hsub_Ω2 le_rfl)
      _ = eLpNorm (reflectGrad k (b k) gv1 j) (ENNReal.ofReal p) (volume.restrict Ω2_sym) := hn
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
            eLpNorm (gv1 j) (ENNReal.ofReal p) (volume.restrict (Ω2_sym ∩ halfSpace k (b k))) :=
          hs2.2.2 j
      _ = ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
            eLpNorm (g1 j) (ENNReal.ofReal p) (volume.restrict Ω1) := by rw [hgv1_norm j]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
            (ENNReal.ofReal ((2 : ℝ) ^ p⁻¹) *
              eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b))) :=
          mul_le_mul' le_rfl (hΩ1_half ▸ hs1.2.2 j)
      _ = ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
            eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) := by
          rw [← mul_assoc, h2sq]

/-- Iterated reflection across the first `m` coordinates extends `W^{1,p}(∏ (a_i, b_i))` to the
enlarged box expanding the first `m` coordinates by `L_i = b_i - a_i` on each side. -/
private lemma box_iter_reflect {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemW1pOpen (openBox a b) p u g) :
    ∀ m : ℕ, m ≤ d →
      let am : Fin d → ℝ := fun i ↦ if i.val < m then a i - (b i - a i) else a i
      let bm : Fin d → ℝ := fun i ↦ if i.val < m then b i + (b i - a i) else b i
      ∃ (um : (Fin d → ℝ) → ℝ) (gm : Fin d → (Fin d → ℝ) → ℝ),
        MemW1pOpen (openBox am bm) p um gm ∧
        (∀ x ∈ openBox a b, um x = u x) ∧
        (∀ j, ∀ x ∈ openBox a b, gm j x = g j x) ∧
        eLpNorm um (ENNReal.ofReal p) (volume.restrict (openBox am bm)) ≤
          ENNReal.ofReal (((4 : ℝ) ^ m) ^ p⁻¹) *
            eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b)) ∧
        ∀ j : Fin d,
          eLpNorm (gm j) (ENNReal.ofReal p) (volume.restrict (openBox am bm)) ≤
            ENNReal.ofReal (((4 : ℝ) ^ m) ^ p⁻¹) *
              eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨u, g, ?_, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, by simp, fun _ ↦ by simp⟩
    simpa using hu
  | succ m ih =>
    obtain ⟨um, gm, hum, humeq, hgmeq, hunorm, hgnorm⟩ := ih (Nat.le_of_succ_le hm)
    let k : Fin d := ⟨m, hm⟩
    let am : Fin d → ℝ := fun i ↦ if i.val < m then a i - (b i - a i) else a i
    let bm : Fin d → ℝ := fun i ↦ if i.val < m then b i + (b i - a i) else b i
    have ham_bm : ∀ i, am i < bm i := fun i ↦ by
      dsimp [am, bm]; split_ifs <;> linarith [hab i]
    have hstep := strip_reflect_both_sides k hp ham_bm hum
    obtain ⟨um', gm', hum', humeq', hgmeq', hunorm', hgnorm'⟩ := hstep
    have h_a_eq : (fun i : Fin d ↦ if i.val < m + 1 then a i - (b i - a i) else a i) =
        Function.update am k (am k - (bm k - am k)) := by
      ext i; by_cases hi : i = k
      · subst hi; simp [am, bm, k]
      · have hne : i.val ≠ m := fun heq ↦ hi (Fin.ext heq)
        have hiff : i.val < m + 1 ↔ i.val < m := by omega
        simp [am, hi, hiff]
    have h_b_eq : (fun i : Fin d ↦ if i.val < m + 1 then b i + (b i - a i) else b i) =
        Function.update bm k (bm k + (bm k - am k)) := by
      ext i; by_cases hi : i = k
      · subst hi; simp [am, bm, k]
      · have hne : i.val ≠ m := fun heq ↦ hi (Fin.ext heq)
        have hiff : i.val < m + 1 ↔ i.val < m := by omega
        simp [bm, hi, hiff]
    have hsub_ab : openBox a b ⊆ openBox am bm := fun x hx i ↦ by
      have hxi := hx i
      dsimp [am, bm]; split_ifs <;> exact ⟨by linarith [hab i, hxi.1], by linarith [hab i, hxi.2]⟩
    have hpow : ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) * ENNReal.ofReal (((4 : ℝ) ^ m) ^ p⁻¹) =
        ENNReal.ofReal (((4 : ℝ) ^ (m + 1)) ^ p⁻¹) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) m),
        pow_succ']
    refine ⟨um', gm', ?_, fun x hx ↦ (humeq' x (hsub_ab hx)).trans (humeq x hx),
      fun j x hx ↦ (hgmeq' j x (hsub_ab hx)).trans (hgmeq j x hx), ?_, ?_⟩
    · rw [h_a_eq, h_b_eq]; exact hum'
    · rw [h_a_eq, h_b_eq]
      calc eLpNorm um' (ENNReal.ofReal p)
            (volume.restrict (openBox (Function.update am k (am k - (bm k - am k)))
              (Function.update bm k (bm k + (bm k - am k)))))
          ≤ ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
              eLpNorm um (ENNReal.ofReal p) (volume.restrict (openBox am bm)) := hunorm'
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
              (ENNReal.ofReal (((4 : ℝ) ^ m) ^ p⁻¹) *
                eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))) :=
            mul_le_mul' le_rfl hunorm
        _ = ENNReal.ofReal (((4 : ℝ) ^ (m + 1)) ^ p⁻¹) *
              eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b)) := by
            rw [← mul_assoc, hpow]
    · intro j; rw [h_a_eq, h_b_eq]
      calc eLpNorm (gm' j) (ENNReal.ofReal p)
            (volume.restrict (openBox (Function.update am k (am k - (bm k - am k)))
              (Function.update bm k (bm k + (bm k - am k)))))
          ≤ ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
              eLpNorm (gm j) (ENNReal.ofReal p) (volume.restrict (openBox am bm)) := hgnorm' j
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ p⁻¹) *
              (ENNReal.ofReal (((4 : ℝ) ^ m) ^ p⁻¹) *
                eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b))) :=
            mul_le_mul' le_rfl (hgnorm j)
        _ = ENNReal.ofReal (((4 : ℝ) ^ (m + 1)) ^ p⁻¹) *
              eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) := by
            rw [← mul_assoc, hpow]

/-- Explicit 1D `C¹` box cutoff: `1` on `[a, b]`, `0` outside `(a - L/2, b + L/2)`
(with `L = b - a > 0`), `0 ≤ boxCutoff1D a b t ≤ 1`, and `|deriv| ≤ 12 / L`. -/
noncomputable def boxCutoff1D (a b t : ℝ) : ℝ :=
  let L := b - a
  herm3 ((3 / L) * t + (1 - 3 * a / L)) * herm3 (-(3 / L) * t + (1 + 3 * b / L))

lemma boxCutoff1D_nonneg (a b t : ℝ) : 0 ≤ boxCutoff1D a b t :=
  mul_nonneg (herm3_nonneg _) (herm3_nonneg _)

lemma boxCutoff1D_le_one (a b t : ℝ) : boxCutoff1D a b t ≤ 1 := by
  unfold boxCutoff1D
  exact (mul_le_of_le_one_left (herm3_nonneg _) (herm3_le_one _)).trans (herm3_le_one _)

lemma boxCutoff1D_one_of_mem {a b t : ℝ} (hab : a < b) (ht : a ≤ t ∧ t ≤ b) :
    boxCutoff1D a b t = 1 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  dsimp only [boxCutoff1D]
  have h1 : 1 ≤ (3 / (b - a)) * t + (1 - 3 * a / (b - a)) := by
    have : 0 ≤ (3 / (b - a)) * (t - a) := mul_nonneg (by positivity) (by linarith [ht.1])
    have heq : (3 / (b - a)) * t + (1 - 3 * a / (b - a)) =
        1 + (3 / (b - a)) * (t - a) := by field_simp [hL.ne']; ring
    linarith
  have h2 : 1 ≤ -(3 / (b - a)) * t + (1 + 3 * b / (b - a)) := by
    have : 0 ≤ (3 / (b - a)) * (b - t) := mul_nonneg (by positivity) (by linarith [ht.2])
    have heq : -(3 / (b - a)) * t + (1 + 3 * b / (b - a)) =
        1 + (3 / (b - a)) * (b - t) := by field_simp [hL.ne']; ring
    linarith
  rw [herm3_one_of_ge h1, herm3_one_of_ge h2, mul_one]

lemma boxCutoff1D_zero_of_notMem {a b t : ℝ} (hab : a < b)
    (ht : t ≤ a - (b - a) / 3 ∨ b + (b - a) / 3 ≤ t) :
    boxCutoff1D a b t = 0 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  dsimp only [boxCutoff1D]
  rcases ht with hl | hr
  · have h1 : (3 / (b - a)) * t + (1 - 3 * a / (b - a)) ≤ 0 := by
      have heq : (3 / (b - a)) * t + (1 - 3 * a / (b - a)) =
          (3 / (b - a)) * (t - (a - (b - a) / 3)) := by field_simp [hL.ne']; ring
      rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [herm3_zero_of_le h1, zero_mul]
  · have h2 : -(3 / (b - a)) * t + (1 + 3 * b / (b - a)) ≤ 0 := by
      have heq : -(3 / (b - a)) * t + (1 + 3 * b / (b - a)) =
          (3 / (b - a)) * ((b + (b - a) / 3) - t) := by field_simp [hL.ne']; ring
      rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [herm3_zero_of_le h2, mul_zero]

/-- Product `C_c¹` cutoff on `ℝ^d`: `1` on `openBox a b`, supported in
`openBox (a - L/2) (b + L/2)`, with `|∂_j ζ| ≤ 12 / L_j`. -/
noncomputable def boxCutoff {d : ℕ} (a b : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, boxCutoff1D (a i) (b i) (x i)

private lemma contDiff_finset_prod_r1 {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun y ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Fin d → ℝ ↦ (1 : ℝ)))
  | insert i s hi ih =>
    have heq : (fun y ↦ ∏ l ∈ insert i s, f l y) = fun y ↦ f i y * ∏ l ∈ s, f l y :=
      funext fun y ↦ Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

lemma contDiff_boxCutoff {d : ℕ} (a b : Fin d → ℝ) : ContDiff ℝ 1 (boxCutoff a b) :=
  contDiff_finset_prod_r1 Finset.univ fun i _ ↦
    (contDiff_herm3_coord i (3 / (b i - a i)) (1 - 3 * a i / (b i - a i))).mul
      (contDiff_herm3_coord i (-(3 / (b i - a i))) (1 + 3 * b i / (b i - a i)))

lemma boxCutoff_nonneg {d : ℕ} (a b x : Fin d → ℝ) : 0 ≤ boxCutoff a b x :=
  Finset.prod_nonneg fun i _ ↦ boxCutoff1D_nonneg (a i) (b i) (x i)

private lemma finset_prod_le_one_of_Icc {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun l hl ↦
      h0 l (Finset.mem_insert_of_mem hl)) (h1 i (Finset.mem_insert_self i s))).trans
      (ih (fun l hl ↦ h0 l (Finset.mem_insert_of_mem hl))
        (fun l hl ↦ h1 l (Finset.mem_insert_of_mem hl)))

lemma boxCutoff_le_one {d : ℕ} (a b x : Fin d → ℝ) : boxCutoff a b x ≤ 1 :=
  finset_prod_le_one_of_Icc Finset.univ
    (fun i _ ↦ boxCutoff1D_nonneg (a i) (b i) (x i))
    fun i _ ↦ boxCutoff1D_le_one (a i) (b i) (x i)

lemma boxCutoff_one_of_mem {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {x : Fin d → ℝ} (hx : x ∈ openBox a b) : boxCutoff a b x = 1 :=
  Finset.prod_eq_one fun i _ ↦ boxCutoff1D_one_of_mem (hab i) ⟨(hx i).1.le, (hx i).2.le⟩

lemma boxCutoff_tsupport_subset {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    tsupport (boxCutoff a b) ⊆
      openBox (fun i ↦ a i - (b i - a i) / 2) (fun i ↦ b i + (b i - a i) / 2) := by
  set K : Set (Fin d → ℝ) :=
    Set.univ.pi fun i ↦ Icc (a i - (b i - a i) / 3) (b i + (b i - a i) / 3)
  have hK_cl : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hsupp : Function.support (boxCutoff a b) ⊆ K := fun x hx i _ ↦ by
    by_contra hnot
    apply hx; dsimp [boxCutoff]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine boxCutoff1D_zero_of_notMem (hab i) ?_
    by_contra h; push Not at h; exact hnot ⟨h.1.le, h.2.le⟩
  exact (closure_minimal hsupp hK_cl).trans fun x hx i ↦ by
    have hxi := hx i (mem_univ i)
    exact ⟨by linarith [hab i, hxi.1], by linarith [hab i, hxi.2]⟩

lemma boxCutoff_hasCompactSupport {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    HasCompactSupport (boxCutoff a b) := by
  set K : Set (Fin d → ℝ) :=
    Set.univ.pi fun i ↦ Icc (a i - (b i - a i) / 3) (b i + (b i - a i) / 3)
  have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx i _ ↦ by
    by_contra hnot; apply hx; dsimp [boxCutoff]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine boxCutoff1D_zero_of_notMem (hab i) ?_
    by_contra h; push Not at h; exact hnot ⟨h.1.le, h.2.le⟩

lemma boxCutoff_pDeriv_abs_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (j : Fin d) (x : Fin d → ℝ) :
    |pDeriv j (boxCutoff a b) x| ≤ 12 / (b j - a j) := by
  have hLj : 0 < b j - a j := sub_pos.mpr (hab j)
  let f : Fin d → (Fin d → ℝ) → ℝ := fun i y ↦ boxCutoff1D (a i) (b i) (y i)
  have hf_c1 : ∀ i, ContDiff ℝ 1 (f i) := fun i ↦
    (contDiff_herm3_coord i (3 / (b i - a i)) (1 - 3 * a i / (b i - a i))).mul
      (contDiff_herm3_coord i (-(3 / (b i - a i))) (1 + 3 * b i / (b i - a i)))
  have hf_pd_ne : ∀ i, i ≠ j → pDeriv j (f i) x = 0 := fun i hij ↦ by
    have heq := pDeriv_mul
      (contDiff_herm3_coord i (3 / (b i - a i)) (1 - 3 * a i / (b i - a i)))
      (contDiff_herm3_coord i (-(3 / (b i - a i))) (1 + 3 * b i / (b i - a i))) j x
    change pDeriv j (fun y ↦ herm3 ((3 / (b i - a i)) * y i + (1 - 3 * a i / (b i - a i))) *
      herm3 (-(3 / (b i - a i)) * y i + (1 + 3 * b i / (b i - a i)))) x = 0
    rw [heq, pDeriv_herm3_coord, pDeriv_herm3_coord,
      ite_eq_right (by exact Ne.symm hij), ite_eq_right (by exact Ne.symm hij)]
    simp
  have hprod_eq : boxCutoff a b =
      fun y ↦ f j y * (∏ i ∈ Finset.univ.erase j, f i y) := by
    ext y; dsimp [boxCutoff, f]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ boxCutoff1D (a i) (b i) (y i))
      (Finset.mem_univ j)]
  have hrest_c1 : ContDiff ℝ 1 (fun y ↦ ∏ i ∈ Finset.univ.erase j, f i y) :=
    contDiff_finset_prod_r1 _ fun i _ ↦ hf_c1 i
  have hrest_pd0 : pDeriv j (fun y ↦ ∏ i ∈ Finset.univ.erase j, f i y) x = 0 := by
    have hhd : ∀ s : Finset (Fin d), j ∉ s →
        pDeriv j (fun y ↦ ∏ i ∈ s, f i y) x = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp [pDeriv]
      | insert i s hi ih =>
        intro hj
        have hji : i ≠ j := fun heq ↦ hj (heq ▸ Finset.mem_insert_self i s)
        have hjs : j ∉ s := fun hm ↦ hj (Finset.mem_insert_of_mem hm)
        have heq : (fun y ↦ ∏ l ∈ insert i s, f l y) =
            fun y ↦ f i y * (∏ l ∈ s, f l y) := funext fun y ↦ Finset.prod_insert hi
        rw [heq, pDeriv_mul (hf_c1 i) (contDiff_finset_prod_r1 _ fun l _ ↦ hf_c1 l) j x,
          hf_pd_ne i hji, ih hjs]; simp
    exact hhd _ (Finset.notMem_erase j _)
  rw [hprod_eq, pDeriv_mul (hf_c1 j) hrest_c1 j x, hrest_pd0, mul_zero, zero_add]
  have hrest_bd : |∏ i ∈ Finset.univ.erase j, f i x| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ boxCutoff1D_nonneg _ _ _)]
    exact finset_prod_le_one_of_Icc (Finset.univ.erase j)
      (fun i _ ↦ boxCutoff1D_nonneg _ _ _)
      fun i _ ↦ boxCutoff1D_le_one _ _ _
  have hfj_bd : |pDeriv j (f j) x| ≤ 12 / (b j - a j) := by
    have heq := pDeriv_mul
      (contDiff_herm3_coord j (3 / (b j - a j)) (1 - 3 * a j / (b j - a j)))
      (contDiff_herm3_coord j (-(3 / (b j - a j))) (1 + 3 * b j / (b j - a j))) j x
    change |pDeriv j (fun y ↦ herm3 ((3 / (b j - a j)) * y j + (1 - 3 * a j / (b j - a j))) *
      herm3 (-(3 / (b j - a j)) * y j + (1 + 3 * b j / (b j - a j)))) x| ≤ _
    rw [heq, pDeriv_herm3_coord, pDeriv_herm3_coord, ite_eq_left rfl, ite_eq_left rfl]
    have ht1 : |herm3 ((3 / (b j - a j)) * x j + (1 - 3 * a j / (b j - a j))) *
        (-(3 / (b j - a j)) * herm3Deriv (-(3 / (b j - a j)) * x j + (1 + 3 * b j / (b j - a j))))|
        ≤ 6 / (b j - a j) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (herm3_nonneg _),
        abs_of_nonneg (by positivity : 0 ≤ 3 / (b j - a j)),
        abs_of_nonneg (herm3Deriv_nonneg _)]
      calc herm3 _ * (3 / (b j - a j) * herm3Deriv _)
          ≤ 1 * (3 / (b j - a j) * 2) := mul_le_mul (herm3_le_one _)
            (mul_le_mul_of_nonneg_left (herm3Deriv_le_two _) (by positivity))
            (mul_nonneg (by positivity) (herm3Deriv_nonneg _)) zero_le_one
        _ = 6 / (b j - a j) := by ring
    have ht2 : |(3 / (b j - a j)) *
        herm3Deriv ((3 / (b j - a j)) * x j + (1 - 3 * a j / (b j - a j))) *
        herm3 (-(3 / (b j - a j)) * x j + (1 + 3 * b j / (b j - a j)))| ≤ 6 / (b j - a j) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / (b j - a j)),
        abs_of_nonneg (herm3Deriv_nonneg _), abs_of_nonneg (herm3_nonneg _)]
      calc 3 / (b j - a j) * herm3Deriv _ * herm3 _
          ≤ 3 / (b j - a j) * 2 * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (herm3Deriv_le_two _) (by positivity))
            (herm3_le_one _) (herm3_nonneg _) (by positivity)
        _ = 6 / (b j - a j) := by ring
    calc |herm3 _ * (-(3 / (b j - a j)) * herm3Deriv _) +
            3 / (b j - a j) * herm3Deriv _ * herm3 _|
        ≤ |herm3 _ * (-(3 / (b j - a j)) * herm3Deriv _)| +
            |3 / (b j - a j) * herm3Deriv _ * herm3 _| := abs_add_le _ _
      _ ≤ 6 / (b j - a j) + 6 / (b j - a j) := add_le_add ht1 ht2
      _ = 12 / (b j - a j) := by ring
  rw [abs_mul]
  calc |pDeriv j (f j) x| * |∏ i ∈ Finset.univ.erase j, f i x|
      ≤ (12 / (b j - a j)) * 1 := mul_le_mul hfj_bd hrest_bd (abs_nonneg _) (by positivity)
    _ = 12 / (b j - a j) := mul_one _

/-- **Open Box `W^{1,p}` Extension Operator (`E_Q : W^{1,p}(Q) → W^{1,p}(ℝ^d)`)**:
for any `d : ℕ`, any non-empty open box `Q = ∏_i (a_i, b_i)` (`∀ i, a_i < b_i`), and any
`1 ≤ p < ∞`, every `u ∈ W^{1,p}(Q)` (with NO zero boundary condition) extends to
`(Eu, Eg) ∈ W^{1,p}(ℝ^d)` agreeing with `(u, g)` on `Q`, vanishing outside the enlarged open box
`Q' = ∏_i (a_i - L_i / 2, b_i + L_i / 2)` (`L_i = b_i - a_i`), with explicit bounded operator
norms (see [brezis2011], Theorem 9.7 and [evans2010], Section 5.4).
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.7" (relation := adapted)]
theorem box_extension_w1p {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemW1pOpen (openBox a b) p u g) :
    let Q' : Set (Fin d → ℝ) :=
      openBox (fun i ↦ a i - (b i - a i) / 2) (fun i ↦ b i + (b i - a i) / 2)
    let M_ζ : ℝ := ∑ j : Fin d, 12 / (b j - a j)
    let C_p : ℝ := ((4 : ℝ) ^ d) ^ p⁻¹
    ∃ (Eu : (Fin d → ℝ) → ℝ) (Eg : Fin d → (Fin d → ℝ) → ℝ),
      MemW1pOpen univ p Eu Eg ∧
      (∀ x ∈ openBox a b, Eu x = u x) ∧
      (∀ j, ∀ x ∈ openBox a b, Eg j x = g j x) ∧
      (∀ x, x ∉ Q' → Eu x = 0) ∧
      eLpNorm Eu (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_p * eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b)) ∧
      ∀ j : Fin d,
        eLpNorm (Eg j) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C_p *
            (eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) +
              ENNReal.ofReal M_ζ *
                eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))) := by
  intro Q' M_ζ C_p
  obtain ⟨u1, g1, hu1, hu1eq, hg1eq, hu1norm, hg1norm⟩ := box_iter_reflect hp hab hu d le_rfl
  let a1 : Fin d → ℝ := fun i ↦ if i.val < d then a i - (b i - a i) else a i
  let b1 : Fin d → ℝ := fun i ↦ if i.val < d then b i + (b i - a i) else b i
  have hQ'_sub : Q' ⊆ openBox a1 b1 := fun x hx i ↦ by
    have hxi := hx i
    dsimp [a1, b1]; rw [ite_eq_left i.isLt, ite_eq_left i.isLt]
    exact ⟨by linarith [hab i, hxi.1], by linarith [hab i, hxi.2]⟩
  have hMζ_nn : 0 ≤ M_ζ := Finset.sum_nonneg fun j _ ↦ by
    have : 0 < b j - a j := sub_pos.mpr (hab j); positivity
  have hζ_grad : ∀ j x, |pDeriv j (boxCutoff a b) x| ≤ M_ζ := fun j x ↦
    (boxCutoff_pDeriv_abs_le hab j x).trans
      (Finset.single_le_sum (f := fun i : Fin d ↦ 12 / (b i - a i))
        (fun i _ ↦ by have : 0 < b i - a i := sub_pos.mpr (hab i); positivity) (Finset.mem_univ j))
  have hcut := memW1p_mul_cutoff (isOpen_openBox a1 b1) hp hMζ_nn (contDiff_boxCutoff a b)
    (boxCutoff_hasCompactSupport hab) ((boxCutoff_tsupport_subset hab).trans hQ'_sub)
    (boxCutoff_nonneg a b) (boxCutoff_le_one a b) hζ_grad hu1
  refine ⟨fun x ↦ boxCutoff a b x * u1 x,
    fun j x ↦ boxCutoff a b x * g1 j x + pDeriv j (boxCutoff a b) x * u1 x,
    hcut.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; dsimp only; rw [boxCutoff_one_of_mem hab hx, one_mul, hu1eq x hx]
  · intro j x hx
    have hpd0 : pDeriv j (boxCutoff a b) x = 0 := by
      have hev : boxCutoff a b =ᶠ[𝓝 x] 1 := by
        filter_upwards [(isOpen_openBox a b).mem_nhds hx] with y hy
        exact boxCutoff_one_of_mem hab hy
      simp [pDeriv, hev.fderiv_eq]
    dsimp only; rw [boxCutoff_one_of_mem hab hx, hpd0, one_mul, zero_mul, add_zero, hg1eq j x hx]
  · intro x hx; exact hcut.2.1 x fun hm ↦ hx (boxCutoff_tsupport_subset hab hm)
  · exact hcut.2.2.1.trans hu1norm
  · intro j
    calc eLpNorm (fun x ↦ boxCutoff a b x * g1 j x + pDeriv j (boxCutoff a b) x * u1 x)
            (ENNReal.ofReal p) volume
        ≤ eLpNorm (g1 j) (ENNReal.ofReal p) (volume.restrict (openBox a1 b1)) +
            ENNReal.ofReal M_ζ * eLpNorm u1 (ENNReal.ofReal p) (volume.restrict (openBox a1 b1)) :=
          hcut.2.2.2 j
      _ ≤ ENNReal.ofReal C_p * eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) +
            ENNReal.ofReal M_ζ *
              (ENNReal.ofReal C_p *
                eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))) :=
          add_le_add (hg1norm j) (mul_le_mul' le_rfl hu1norm)
      _ = ENNReal.ofReal C_p *
            (eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) +
              ENNReal.ofReal M_ζ *
                eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))) := by ring

/-! ## Section 4: Unconditional Non-Zero-Boundary Rellich–Kondrachov and Morrey on Open Boxes -/

/-- **Non-Zero-Boundary Rellich–Kondrachov Compactness `W^{1,p}(Q) ↪↪ L^p(Q)`**:
for any `d : ℕ`, any non-empty open box `Q = ∏_i (a_i, b_i)`, and any `1 ≤ p < ∞`, every bounded
sequence in `W^{1,p}(Q)` (with **NO zero boundary condition** on `∂Q`) admits a subsequence
converging strongly in `L^p(Q)` (see [brezis2011], Theorem 9.16 and [evans2010], Section 5.7). -/
@[main_result, cite brezis2011 "Theorem 9.16" (relation := specializes)]
theorem rellich_kondrachov_w1p_lp_box_free {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {M : ℝ} (hM : 0 ≤ M)
    {u : ℕ → (Fin d → ℝ) → ℝ} {g : ℕ → Fin d → (Fin d → ℝ) → ℝ}
    (hu : ∀ n, MemW1pOpen (openBox a b) p (u n) (g n))
    (hbdd_u : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict (openBox a b)) ≤
      ENNReal.ofReal M)
    (hbdd_g : ∀ n, ∑ j : Fin d,
      eLpNorm (g n j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) ≤ ENNReal.ofReal M) :
    ∃ (v : (Fin d → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v (ENNReal.ofReal p) (volume.restrict (openBox a b)) ∧ StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x)
        (ENNReal.ofReal p) (volume.restrict (openBox a b))) atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  set Q := openBox a b
  set Q' := openBox (fun i ↦ a i - (b i - a i) / 2) (fun i ↦ b i + (b i - a i) / 2)
  set M_ζ : ℝ := ∑ j : Fin d, 12 / (b j - a j)
  set C_p : ℝ := ((4 : ℝ) ^ d) ^ p⁻¹
  have hMζ_nn : 0 ≤ M_ζ := Finset.sum_nonneg fun j _ ↦ by
    have : 0 < b j - a j := sub_pos.mpr (hab j); positivity
  have hCp_nn : 0 ≤ C_p := Real.rpow_nonneg (pow_nonneg (by norm_num) d) _
  have hext : ∀ n, ∃ (Eu : (Fin d → ℝ) → ℝ) (Eg : Fin d → (Fin d → ℝ) → ℝ),
      MemW1pOpen univ p Eu Eg ∧ (∀ x ∈ Q, Eu x = u n x) ∧ (∀ x, x ∉ Q' → Eu x = 0) ∧
      eLpNorm Eu (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_p * eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict Q) ∧
      ∀ j : Fin d, eLpNorm (Eg j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_p * (eLpNorm (g n j) (ENNReal.ofReal p) (volume.restrict Q) +
          ENNReal.ofReal M_ζ * eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict Q)) := fun n ↦ by
    obtain ⟨Eu, Eg, h1, h2, _, h4, h5, h6⟩ := box_extension_w1p hp hab (hu n)
    exact ⟨Eu, Eg, h1, h2, h4, h5, h6⟩
  choose Eu Eg hE_w1p hE_eq hE_supp hE_u hE_g using hext
  obtain ⟨R, hR, hQ'_bdd⟩ := openBox_isBounded_subset_closedBall
    (fun i ↦ a i - (b i - a i) / 2) (fun i ↦ b i + (b i - a i) / 2)
  let M' : ℝ := C_p * (1 + (d : ℝ) * M_ζ) * M
  have hM'_nn : 0 ≤ M' := by positivity
  have hbdd_Eu : ∀ n, eLpNorm (Eu n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M' := fun n ↦ by
    calc eLpNorm (Eu n) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C_p * ENNReal.ofReal M := (hE_u n).trans (mul_le_mul' le_rfl (hbdd_u n))
      _ = ENNReal.ofReal (C_p * M) := (ENNReal.ofReal_mul hCp_nn).symm
      _ ≤ ENNReal.ofReal M' := ENNReal.ofReal_le_ofReal (by
          dsimp [M']; nlinarith [mul_nonneg hCp_nn hM, mul_nonneg (Nat.cast_nonneg d) hMζ_nn])
  have hbdd_Eg : ∀ n, ∑ j : Fin d, eLpNorm (Eg n j) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal M' := fun n ↦ by
    calc ∑ j : Fin d, eLpNorm (Eg n j) (ENNReal.ofReal p) volume
        ≤ ∑ j : Fin d, ENNReal.ofReal C_p *
            (eLpNorm (g n j) (ENNReal.ofReal p) (volume.restrict Q) +
              ENNReal.ofReal M_ζ * ENNReal.ofReal M) :=
          Finset.sum_le_sum fun j _ ↦ (hE_g n j).trans
            (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (hbdd_u n))))
      _ = ENNReal.ofReal C_p *
            ((∑ j : Fin d, eLpNorm (g n j) (ENNReal.ofReal p) (volume.restrict Q)) +
              (d : ℝ≥0∞) * (ENNReal.ofReal M_ζ * ENNReal.ofReal M)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal C_p *
            (ENNReal.ofReal M + (d : ℝ≥0∞) * (ENNReal.ofReal M_ζ * ENNReal.ofReal M)) :=
          mul_le_mul' le_rfl (add_le_add (hbdd_g n) le_rfl)
      _ = ENNReal.ofReal M' := by
          rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul hMζ_nn,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
            ← ENNReal.ofReal_add hM (by positivity),
            ← ENNReal.ofReal_mul hCp_nn]
          congr 1; dsimp [M']; ring
  obtain ⟨v, σ, hv_mem, _, hσ_mono, hconv⟩ := RellichKondrachovBox.rellich_kondrachov_w1p_lp
    hp1 hptop (measurableSet_openBox _ _) hR hM'_nn hQ'_bdd
    (fun n ↦ by simpa using (hE_w1p n).1)
    (fun n j ↦ by simpa using (hE_w1p n).2.1 j)
    (fun n j ↦ hasWeakPartialOpen_univ_to_rk ((hE_w1p n).2.2 j))
    hE_supp hbdd_Eu hbdd_Eg
  refine ⟨v, σ, hv_mem.mono_measure Measure.restrict_le_self, hσ_mono, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun _ ↦ bot_le) fun k ↦ ?_
  have hcon : eLpNorm (fun x ↦ u (σ k) x - v x) (ENNReal.ofReal p) (volume.restrict Q) =
      eLpNorm (fun x ↦ Eu (σ k) x - v x) (ENNReal.ofReal p) (volume.restrict Q) :=
    eLpNorm_congr_ae ((ae_restrict_iff' (measurableSet_openBox a b)).mpr
      (Eventually.of_forall fun x hx ↦ by dsimp only; rw [hE_eq (σ k) x hx]))
  rw [hcon]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Non-Zero-Boundary Subcritical Rellich–Kondrachov Compactness `W^{1,p}(Q) ↪↪ L^q(Q)`**:
for any `d = n + 2 ≥ 2`, `1 < p < d`, `p ≤ q < p* = dp / (d - p)`, and any non-empty open box
`Q = ∏_i (a_i, b_i)`, every bounded sequence in `W^{1,p}(Q)` (with **NO zero boundary condition**
on `∂Q`) admits a subsequence converging strongly in `L^q(Q)` (see [brezis2011], Theorem 9.16
and [evans2010], Section 5.7, Theorem 1). -/
@[main_result, cite brezis2011 "Theorem 9.16" (relation := specializes)]
theorem rellich_kondrachov_w1p_lq_box_free {n : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpd : p < ((n + 2 : ℕ) : ℝ)) (hpq : p ≤ q)
    (hqpstar : q < GagliardoNirenbergSobolev.sobolevConj (n + 2) p)
    {a b : Fin (n + 2) → ℝ} (hab : ∀ i, a i < b i) {M : ℝ} (hM : 0 ≤ M)
    {u : ℕ → (Fin (n + 2) → ℝ) → ℝ} {g : ℕ → Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ}
    (hu : ∀ m, MemW1pOpen (openBox a b) p (u m) (g m))
    (hbdd_u : ∀ m, eLpNorm (u m) (ENNReal.ofReal p) (volume.restrict (openBox a b)) ≤
      ENNReal.ofReal M)
    (hbdd_g : ∀ m, ∑ j : Fin (n + 2),
      eLpNorm (g m j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) ≤ ENNReal.ofReal M) :
    ∃ (v : (Fin (n + 2) → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v (ENNReal.ofReal q) (volume.restrict (openBox a b)) ∧ StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x)
        (ENNReal.ofReal q) (volume.restrict (openBox a b))) atTop (𝓝 0) := by
  let d := n + 2
  set pStar := GagliardoNirenbergSobolev.sobolevConj (n + 2) p
  set γ := GagliardoNirenbergSobolev.gnsGamma d p
  have hp_pos : 0 < p := by linarith
  have hdp_pos : 0 < (d : ℝ) - p := sub_pos.mpr hpd
  have hpS_pos : 0 < pStar := by dsimp [pStar, GagliardoNirenbergSobolev.sobolevConj]; positivity
  have hγ_nn : 0 ≤ γ := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by dsimp [d]; norm_cast; omega
      linarith
    dsimp [γ, GagliardoNirenbergSobolev.gnsGamma]; positivity
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  set Q := openBox a b
  set Q' := openBox (fun i ↦ a i - (b i - a i) / 2) (fun i ↦ b i + (b i - a i) / 2)
  set M_ζ : ℝ := ∑ j : Fin d, 12 / (b j - a j)
  set C_p : ℝ := ((4 : ℝ) ^ d) ^ p⁻¹
  have hMζ_nn : 0 ≤ M_ζ := Finset.sum_nonneg fun j _ ↦ by
    have : 0 < b j - a j := sub_pos.mpr (hab j); positivity
  have hCp_nn : 0 ≤ C_p := Real.rpow_nonneg (pow_nonneg (by norm_num) d) _
  have hext : ∀ m, ∃ (Eu : (Fin d → ℝ) → ℝ) (Eg : Fin d → (Fin d → ℝ) → ℝ),
      MemW1pOpen univ p Eu Eg ∧ (∀ x ∈ Q, Eu x = u m x) ∧ (∀ x, x ∉ Q' → Eu x = 0) ∧
      eLpNorm Eu (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_p * eLpNorm (u m) (ENNReal.ofReal p) (volume.restrict Q) ∧
      ∀ j : Fin d, eLpNorm (Eg j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_p * (eLpNorm (g m j) (ENNReal.ofReal p) (volume.restrict Q) +
          ENNReal.ofReal M_ζ * eLpNorm (u m) (ENNReal.ofReal p) (volume.restrict Q)) := fun m ↦ by
    obtain ⟨Eu, Eg, h1, h2, _, h4, h5, h6⟩ := box_extension_w1p hp1.le hab (hu m)
    exact ⟨Eu, Eg, h1, h2, h4, h5, h6⟩
  choose Eu Eg hE_w1p hE_eq hE_supp hE_u hE_g using hext
  obtain ⟨R, hR, hQ'_bdd⟩ := openBox_isBounded_subset_closedBall
    (fun i ↦ a i - (b i - a i) / 2) (fun i ↦ b i + (b i - a i) / 2)
  let M_g : ℝ := C_p * (1 + (d : ℝ) * M_ζ) * M
  have hMg_nn : 0 ≤ M_g := by dsimp [M_g]; positivity
  let C_gns : ℝ := γ / (2 * (d : ℝ))
  have hCgns_nn : 0 ≤ C_gns := by positivity
  let M' : ℝ := max M_g (C_gns * M_g)
  have hM'_nn : 0 ≤ M' := le_trans hMg_nn (le_max_left _ _)
  have hbdd_Eu : ∀ m, eLpNorm (Eu m) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M' := fun m ↦ by
    calc eLpNorm (Eu m) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal (C_p * M) := by
          rw [ENNReal.ofReal_mul hCp_nn]
          exact (hE_u m).trans (mul_le_mul' le_rfl (hbdd_u m))
      _ ≤ ENNReal.ofReal M' := ENNReal.ofReal_le_ofReal (le_trans (by
          dsimp [M_g]; nlinarith [mul_nonneg hCp_nn hM, mul_nonneg (Nat.cast_nonneg d) hMζ_nn])
          (le_max_left _ _))
  have hbdd_Eg : ∀ m, ∑ j : Fin d, eLpNorm (Eg m j) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal M_g := fun m ↦ by
    calc ∑ j : Fin d, eLpNorm (Eg m j) (ENNReal.ofReal p) volume
        ≤ ∑ j : Fin d, ENNReal.ofReal C_p *
            (eLpNorm (g m j) (ENNReal.ofReal p) (volume.restrict Q) +
              ENNReal.ofReal M_ζ * ENNReal.ofReal M) :=
          Finset.sum_le_sum fun j _ ↦ (hE_g m j).trans
            (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (hbdd_u m))))
      _ = ENNReal.ofReal C_p *
            ((∑ j : Fin d, eLpNorm (g m j) (ENNReal.ofReal p) (volume.restrict Q)) +
              (d : ℝ≥0∞) * (ENNReal.ofReal M_ζ * ENNReal.ofReal M)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal C_p *
            (ENNReal.ofReal M + (d : ℝ≥0∞) * (ENNReal.ofReal M_ζ * ENNReal.ofReal M)) :=
          mul_le_mul' le_rfl (add_le_add (hbdd_g m) le_rfl)
      _ = ENNReal.ofReal M_g := by
          rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul hMζ_nn,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
            ← ENNReal.ofReal_add hM (by positivity),
            ← ENNReal.ofReal_mul hCp_nn]
          congr 1; dsimp [M_g]; ring
  have hbdd_r : ∀ m, eLpNorm (Eu m) (ENNReal.ofReal pStar) volume ≤ ENNReal.ofReal M' := fun m ↦ by
    have hgns := GagliardoNirenbergSobolev.gns_lp_w1p_lintegral hp1 hpd
      (memW1pOpen_univ_to_gns (hE_w1p m))
    have hL : eLpNorm (Eu m) (ENNReal.ofReal pStar) volume =
        (∫⁻ x : Fin d → ℝ, ‖Eu m x‖ₑ ^ pStar) ^ pStar⁻¹ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpS_pos).ne'
        ENNReal.ofReal_ne_top (by simpa using (hE_w1p m).1 : MemLp (Eu m) _ _).aestronglyMeasurable,
        ENNReal.toReal_ofReal hpS_pos.le, one_div]
    have hR_eq : ∑ j : Fin d, (∫⁻ x : Fin d → ℝ, ‖Eg m j x‖ₑ ^ p) ^ p⁻¹ =
        ∑ j : Fin d, eLpNorm (Eg m j) (ENNReal.ofReal p) volume :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top
          (by simpa using (hE_w1p m).2.1 j : MemLp (Eg m j) _ _).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le, one_div]
    rw [hL]
    calc (∫⁻ x : Fin d → ℝ, ‖Eu m x‖ₑ ^ pStar) ^ pStar⁻¹
        ≤ ENNReal.ofReal C_gns * ∑ j : Fin d, eLpNorm (Eg m j) (ENNReal.ofReal p) volume :=
          hR_eq ▸ hgns
      _ ≤ ENNReal.ofReal C_gns * ENNReal.ofReal M_g := mul_le_mul' le_rfl (hbdd_Eg m)
      _ = ENNReal.ofReal (C_gns * M_g) := (ENNReal.ofReal_mul hCgns_nn).symm
      _ ≤ ENNReal.ofReal M' := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hmem_r : ∀ m, MemLp (Eu m) (ENNReal.ofReal pStar) volume := fun m ↦
    lt_of_le_of_lt (hbdd_r m) ENNReal.ofReal_lt_top
  have hpq_e : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
  have hqr_e : ENNReal.ofReal q < ENNReal.ofReal pStar :=
    (ENNReal.ofReal_lt_ofReal_iff hpS_pos).mpr hqpstar
  obtain ⟨v, σ, hv_mem, _, hσ_mono, hconv⟩ :=
    RellichKondrachovBox.rellich_kondrachov_w1p_lq_of_lpstar
    hp_ge1 ENNReal.ofReal_ne_top hpq_e hqr_e ENNReal.ofReal_ne_top
    (measurableSet_openBox _ _) hR hM'_nn hQ'_bdd
    (fun m ↦ by simpa using (hE_w1p m).1) hmem_r
    (fun m j ↦ by simpa using (hE_w1p m).2.1 j)
    (fun m j ↦ hasWeakPartialOpen_univ_to_rk ((hE_w1p m).2.2 j))
    hE_supp hbdd_Eu hbdd_r (fun m ↦ (hbdd_Eg m).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine ⟨v, σ, hv_mem.mono_measure Measure.restrict_le_self, hσ_mono, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun _ ↦ bot_le) fun k ↦ ?_
  have hcon : eLpNorm (fun x ↦ u (σ k) x - v x) (ENNReal.ofReal q) (volume.restrict Q) =
      eLpNorm (fun x ↦ Eu (σ k) x - v x) (ENNReal.ofReal q) (volume.restrict Q) :=
    eLpNorm_congr_ae ((ae_restrict_iff' (measurableSet_openBox a b)).mpr
      (Eventually.of_forall fun x hx ↦ by dsimp only; rw [hE_eq (σ k) x hx]))
  rw [hcon]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Non-Zero-Boundary Morrey–Sobolev Embedding `W^{1,p}(Q) ↪ C^{0, 1 - d/p}(Q) ∩ L^∞(Q)`**:
for any `d ≥ 1`, any `p > d`, any non-empty open box `Q = ∏_i (a_i, b_i)`, and any `u ∈ W^{1,p}(Q)`
(with **NO zero boundary condition** on `∂Q`), there exists a continuous representative `uTilde`
with `uTilde =ᵐ[volume.restrict Q] u`, explicit `L^∞(Q)` bound, and explicit `C^{0, 1 - d/p}(Q)`
Hölder bound depending only on `d, p, a, b` and `‖u‖_{W^{1,p}(Q)}`
(see [brezis2011], Theorem 9.12 and [evans2010], Section 5.6.2, Theorem 4).
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.12" (relation := adapted)]
theorem morrey_embedding_w1p_box_free {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemW1pOpen (openBox a b) p u g) :
    let M_ζ : ℝ := ∑ j : Fin d, 12 / (b j - a j)
    let C_p : ℝ := ((4 : ℝ) ^ d) ^ p⁻¹
    let U : ℝ := C_p * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))).toReal
    let G : ℝ := C_p * ∑ j : Fin d,
      ((eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b))).toReal +
        M_ζ * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))).toReal)
    ∃ uTilde : (Fin d → ℝ) → ℝ,
      Continuous uTilde ∧
      (uTilde =ᵐ[volume.restrict (openBox a b)] u) ∧
      (∀ x ∈ openBox a b, |uTilde x| ≤ U + (p / (p - (d : ℝ))) * G) ∧
      (∀ x ∈ openBox a b, ∀ y ∈ openBox a b,
        |uTilde x - uTilde y| ≤
          (2 * p / (p - (d : ℝ))) * ‖x - y‖ ^ (1 - (d : ℝ) / p) * G) := by
  intro M_ζ C_p U G
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_gt1 : 1 < p := lt_of_le_of_lt hd_real hp
  have hp_pos : 0 < p := by linarith
  have hMζ_nn : 0 ≤ M_ζ := Finset.sum_nonneg fun j _ ↦ by
    have : 0 < b j - a j := sub_pos.mpr (hab j); positivity
  have hCp_nn : 0 ≤ C_p := Real.rpow_nonneg (pow_nonneg (by norm_num) d) _
  obtain ⟨Eu, Eg, hE_w1p, hE_eq, _, _, hE_u, hE_g⟩ := box_extension_w1p hp_gt1.le hab hu
  obtain ⟨uTilde, ⟨hcont, hae, hlinf, hhol⟩, _⟩ :=
    MorreySobolev.morrey_sobolev_w1p_representative hd hp (memW1pOpen_univ_to_morrey hE_w1p)
  have hae_Q : uTilde =ᵐ[volume.restrict (openBox a b)] u := by
    have h1 := ae_restrict_of_ae (s := openBox a b) hae
    filter_upwards [h1, (ae_restrict_iff' (measurableSet_openBox a b)).mpr
      (Eventually.of_forall hE_eq)] with x hx heq
    exact hx.trans heq
  have hEu_lp_le : (∫ w, |Eu w| ^ p) ^ p⁻¹ ≤ U := by
    have hmem : MemLp Eu (ENNReal.ofReal p) volume := by simpa using hE_w1p.1
    have hpow : (∫ w, |Eu w| ^ p) ^ p⁻¹ = (eLpNorm Eu (ENNReal.ofReal p) volume).toReal := by
      have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (f := Eu) (μ := volume) hmem.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hp_pos.le, one_div] at h
      have hlint : ∫⁻ w, ‖Eu w‖ₑ ^ p = ENNReal.ofReal (∫ w, |Eu w| ^ p) := by
        have hint : Integrable (fun w ↦ |Eu w| ^ p) volume := by
          have hfin := hmem.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
            ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp_pos.le, one_div] at hfin
          refine ⟨(hmem.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable,
            ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
          have hlt := ENNReal.rpow_lt_top_of_nonneg hp_pos.le hfin.ne
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hlt
          refine lt_of_eq_of_lt (lintegral_congr fun w ↦ ?_) hlt
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
        exact lintegral_congr fun w ↦ by
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      rw [h, hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity)
        (inv_nonneg.mpr hp_pos.le), ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)]
    rw [hpow]
    have hfin_rhs : ENNReal.ofReal C_p *
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.1.eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin_rhs hE_u
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCp_nn] at hto
  have hEg_lp_le : (∫ w, MorreySobolev.weakGradL1 Eg w ^ p) ^ p⁻¹ ≤ G := by
    have hmem_j : ∀ j : Fin d, MemLp (Eg j) (ENNReal.ofReal p) volume :=
      fun j ↦ by simpa using hE_w1p.2.1 j
    have hnorm_G : (∫ w, MorreySobolev.weakGradL1 Eg w ^ p) ^ p⁻¹ ≤
        ∑ j : Fin d, (eLpNorm (Eg j) (ENNReal.ofReal p) volume).toReal := by
      have htri : eLpNorm (MorreySobolev.weakGradL1 Eg) (ENNReal.ofReal p) volume ≤
          ∑ j : Fin d, eLpNorm (Eg j) (ENNReal.ofReal p) volume := by
        have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_gt1.le
        have hsum_eq : MorreySobolev.weakGradL1 Eg = fun w ↦ ∑ j : Fin d, |Eg j w| := rfl
        rw [hsum_eq]
        calc eLpNorm (fun w ↦ ∑ j : Fin d, |Eg j w|) (ENNReal.ofReal p) volume
            = eLpNorm (∑ j : Fin d, fun w ↦ |Eg j w|) (ENNReal.ofReal p) volume := by
              congr 1; ext w; simp
          _ ≤ ∑ j : Fin d, eLpNorm (fun w ↦ |Eg j w|) (ENNReal.ofReal p) volume :=
              eLpNorm_sum_le hp_ge1
          _ = ∑ j : Fin d, eLpNorm (Eg j) (ENNReal.ofReal p) volume :=
              Finset.sum_congr rfl fun j _ ↦ eLpNorm_congr_norm_ae
                (hmem_j j).aestronglyMeasurable.norm (hmem_j j).aestronglyMeasurable
                (Eventually.of_forall fun w ↦ by simp)
      have hpow : (∫ w, MorreySobolev.weakGradL1 Eg w ^ p) ^ p⁻¹ =
          (eLpNorm (MorreySobolev.weakGradL1 Eg) (ENNReal.ofReal p) volume).toReal := by
        have hmem_W : MemLp (MorreySobolev.weakGradL1 Eg) (ENNReal.ofReal p) volume :=
          lt_of_le_of_lt htri (ENNReal.sum_lt_top.mpr fun j _ ↦ (hmem_j j).eLpNorm_lt_top)
        have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top (f := MorreySobolev.weakGradL1 Eg) (μ := volume)
          hmem_W.aestronglyMeasurable
        rw [ENNReal.toReal_ofReal hp_pos.le, one_div] at h
        have hW_nn : ∀ w, 0 ≤ MorreySobolev.weakGradL1 Eg w := fun w ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hlint : ∫⁻ w, ‖MorreySobolev.weakGradL1 Eg w‖ₑ ^ p =
            ENNReal.ofReal (∫ w, MorreySobolev.weakGradL1 Eg w ^ p) := by
          have hint : Integrable (fun w ↦ MorreySobolev.weakGradL1 Eg w ^ p) volume := by
            have hfin := hmem_W.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
              ENNReal.ofReal_ne_top hmem_W.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp_pos.le, one_div] at hfin
            refine ⟨(hmem_W.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_ofReal
              (Eventually.of_forall fun w ↦ Real.rpow_nonneg (hW_nn w) _)]
            have hlt := ENNReal.rpow_lt_top_of_nonneg hp_pos.le hfin.ne
            rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hlt
            refine lt_of_eq_of_lt (lintegral_congr fun w ↦ ?_) hlt
            rw [Real.enorm_eq_ofReal (hW_nn w), ENNReal.ofReal_rpow_of_nonneg (hW_nn w) hp_pos.le]
          rw [ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun w ↦ Real.rpow_nonneg (hW_nn w) _)]
          exact lintegral_congr fun w ↦ by
            rw [Real.enorm_eq_ofReal (hW_nn w), ENNReal.ofReal_rpow_of_nonneg (hW_nn w) hp_pos.le]
        rw [h, hlint, ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun w ↦ Real.rpow_nonneg (hW_nn w) _) (inv_nonneg.mpr hp_pos.le),
          ENNReal.toReal_ofReal (Real.rpow_nonneg
            (integral_nonneg fun w ↦ Real.rpow_nonneg (hW_nn w) _) _)]
      rw [hpow]
      have hfin_s : ∑ j : Fin d, eLpNorm (Eg j) (ENNReal.ofReal p) volume ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun j _ ↦ (hmem_j j).eLpNorm_lt_top).ne
      have hto := ENNReal.toReal_mono hfin_s htri
      rwa [ENNReal.toReal_sum fun j _ ↦ (hmem_j j).eLpNorm_lt_top.ne] at hto
    refine hnorm_G.trans ?_
    have hsum_bd : ∑ j : Fin d, (eLpNorm (Eg j) (ENNReal.ofReal p) volume).toReal ≤ G := by
      dsimp [G]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hfin : ENNReal.ofReal C_p *
          (eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (openBox a b)) +
            ENNReal.ofReal M_ζ * eLpNorm u (ENNReal.ofReal p) (volume.restrict (openBox a b))) ≠
          ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨(hu.2.1 j).eLpNorm_lt_top.ne,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.1.eLpNorm_lt_top.ne⟩)
      have hto := ENNReal.toReal_mono hfin (hE_g j)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCp_nn,
        ENNReal.toReal_add (hu.2.1 j).eLpNorm_lt_top.ne
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.1.eLpNorm_lt_top.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hMζ_nn] at hto
    exact hsum_bd
  have hcoef_nn : 0 ≤ p / (p - (d : ℝ)) := div_nonneg hp_pos.le (sub_pos.mpr hp).le
  refine ⟨uTilde, hcont, hae_Q, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · exact (hlinf x).trans (add_le_add hEu_lp_le (mul_le_mul_of_nonneg_left hEg_lp_le hcoef_nn))
  · exact (hhol x y).trans (mul_le_mul_of_nonneg_left hEg_lp_le (by positivity))

end

end OptimizationDynamics.PDE.Elliptic.SobolevExtensionHalfSpace
