/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Pseudomonotone
public import OptimizationDynamics.Operator.Resolvent
import Mathlib.Topology.Semicontinuity.Basic
import OptimizationDynamics.Geometry.Simplex.KKM
import OptimizationDynamics.Geometry.Simplex.KyFan
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Prox.Existence
import OptimizationDynamics.Meta.Provenance

/-!
# Blum–Oettli Equilibrium Problems `EP(f, K)`

Formalizes equilibrium problems `EP(f, K)` (find `x ∈ K` such that `∀ y ∈ K, 0 ≤ f x y`),
unifying variational inequalities, minimization, and minimax problems via Ky Fan's inequality
([fan1972]) and the KKM lemma ([fan1961]):

- Definitions: `IsEquilibriumSolution`, `IsMintyEquilibriumSolution`,
  `IsApproxEquilibriumSolution`, `IsMonotoneBifunctionOn`, `IsPseudomonotoneBifunctionOn`,
  `IsStronglyMonotoneBifunctionOn`, `IsStronglyPseudomonotoneBifunctionOn`,
  `IsEPGapLE`, `epGap`, and the proximal regularization `epRegBifunction`.
- Exact bridges to `OptimizationDynamics.VI` (`isEquilibriumSolution_iff_isVISolution`,
  `isMintyEquilibriumSolution_iff_isMintySolution`,
  `isMonotoneBifunctionOn_iff_isMonotoneOn`,
  `isPseudomonotoneBifunctionOn_iff_isPseudomonotoneOn`,
  `isStronglyMonotoneBifunctionOn_iff_isStronglyMonotoneOn`).
- Compact-convex existence via Ky Fan's inequality (`exists_isEquilibriumSolution_of_convex_lt`,
  `exists_isEquilibriumSolution_compact`).
- Pseudomonotone Minty equivalence
  (`isEquilibriumSolution_iff_isMintyEquilibriumSolution_of_pseudomonotone`),
  closed convexity of the solution set (`equilibriumSolutionSet_closedConvex`), and uniqueness
  under strong pseudomonotonicity (`equilibrium_unique_of_strongPseudomonotonicity`).
- Gap function characterization (`isEPGapLE_iff_isApproxEquilibriumSolution`,
  `epGap_nonneg_and_eq_zero_iff`).
- **Proximal equilibrium resolvent theorem** on arbitrary complete real Hilbert spaces
  (`ep_proximal_resolvent_existsUnique`, `epResolvent`, `epResolvent_firmlyNonexpansive`,
  `epResolvent_fixedPoint_iff`): existence, uniqueness, and firm nonexpansiveness of the
  equilibrium resolvent `J_r` without compactness of `K`, finite dimensionality, or weak upper
  semicontinuity in the first argument.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

section CoreDefs

variable {E : Type*}

/-- `x` solves the *Blum–Oettli equilibrium problem* `EP(f, K)`:
`x ∈ K` and `0 ≤ f x y` for all `y ∈ K`. -/
def IsEquilibriumSolution (f : E → E → ℝ) (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ ∀ ⦃y⦄, y ∈ K → 0 ≤ f x y

/-- `x` solves the *Minty (dual) equilibrium problem* for `f` on `K`:
`x ∈ K` and `f y x ≤ 0` for all `y ∈ K`. -/
def IsMintyEquilibriumSolution (f : E → E → ℝ) (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ ∀ ⦃y⦄, y ∈ K → f y x ≤ 0

/-- `x` is an *`ε`-approximate equilibrium solution* of `EP(f, K)`:
`x ∈ K` and `-ε ≤ f x y` for all `y ∈ K`. -/
def IsApproxEquilibriumSolution (ε : ℝ) (f : E → E → ℝ) (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ ∀ ⦃y⦄, y ∈ K → -ε ≤ f x y

/-- A bifunction `f : E → E → ℝ` is *monotone* on `K` if `f x y + f y x ≤ 0` for all `x, y ∈ K`. -/
def IsMonotoneBifunctionOn (f : E → E → ℝ) (K : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → f x y + f y x ≤ 0

/-- A bifunction `f : E → E → ℝ` is *pseudomonotone* on `K` if `0 ≤ f x y → f y x ≤ 0` for all
`x, y ∈ K`. -/
def IsPseudomonotoneBifunctionOn (f : E → E → ℝ) (K : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → 0 ≤ f x y → f y x ≤ 0

/-- A bifunction `f` is *`μ`-strongly monotone* on `K` if
`f x y + f y x ≤ -μ * ‖x - y‖ ^ 2` for all `x, y ∈ K`. -/
def IsStronglyMonotoneBifunctionOn [NormedAddCommGroup E] (μ : ℝ) (f : E → E → ℝ) (K : Set E) :
    Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → f x y + f y x ≤ -μ * ‖x - y‖ ^ 2

/-- A bifunction `f` is *`μ`-strongly pseudomonotone* on `K` if
`0 ≤ f x y → f y x ≤ -μ * ‖x - y‖ ^ 2` for all `x, y ∈ K`. -/
def IsStronglyPseudomonotoneBifunctionOn [NormedAddCommGroup E] (μ : ℝ) (f : E → E → ℝ)
    (K : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → 0 ≤ f x y → f y x ≤ -μ * ‖x - y‖ ^ 2

/-- Gap bound predicate for `EP(f, K)`: `∀ y ∈ K, -r ≤ f x y`. -/
def IsEPGapLE (f : E → E → ℝ) (K : Set E) (x : E) (r : ℝ) : Prop :=
  ∀ ⦃y⦄, y ∈ K → -r ≤ f x y

/-- The *Auslender–Blum–Oettli gap function* `g(x) := sup_{y ∈ K} (-f x y)` for `EP(f, K)`. -/
noncomputable def epGap (f : E → E → ℝ) (K : Set E) (x : E) : ℝ :=
  ⨆ y : K, -f x y

theorem IsMonotoneBifunctionOn.isPseudomonotoneBifunctionOn {f : E → E → ℝ} {K : Set E}
    (hmono : IsMonotoneBifunctionOn f K) : IsPseudomonotoneBifunctionOn f K :=
  fun _ hx _ hy hxy ↦ by linarith [hmono hx hy]

theorem IsStronglyMonotoneBifunctionOn.isMonotoneBifunctionOn [NormedAddCommGroup E]
    {μ : ℝ} {f : E → E → ℝ} {K : Set E} (hμ : 0 ≤ μ)
    (hsm : IsStronglyMonotoneBifunctionOn μ f K) : IsMonotoneBifunctionOn f K :=
  fun x hx y hy ↦ (hsm hx hy).trans (by nlinarith [sq_nonneg ‖x - y‖])

theorem IsStronglyMonotoneBifunctionOn.isStronglyPseudomonotoneBifunctionOn
    [NormedAddCommGroup E] {μ : ℝ} {f : E → E → ℝ} {K : Set E}
    (hsm : IsStronglyMonotoneBifunctionOn μ f K) :
    IsStronglyPseudomonotoneBifunctionOn μ f K :=
  fun _ hx _ hy hxy ↦ by linarith [hsm hx hy]

theorem IsStronglyPseudomonotoneBifunctionOn.isPseudomonotoneBifunctionOn
    [NormedAddCommGroup E] {μ : ℝ} {f : E → E → ℝ} {K : Set E} (hμ : 0 ≤ μ)
    (hsp : IsStronglyPseudomonotoneBifunctionOn μ f K) :
    IsPseudomonotoneBifunctionOn f K :=
  fun x hx y hy hxy ↦ (hsp hx hy hxy).trans (by nlinarith [sq_nonneg ‖x - y‖])

theorem IsEquilibriumSolution.isMintyEquilibriumSolution {f : E → E → ℝ} {K : Set E} {x : E}
    (hpseudo : IsPseudomonotoneBifunctionOn f K) (hx : IsEquilibriumSolution f K x) :
    IsMintyEquilibriumSolution f K x :=
  ⟨hx.1, fun _ hy ↦ hpseudo hx.1 hy (hx.2 hy)⟩

/-- Uniqueness of solutions to `EP(f, K)` under strong pseudomonotonicity (`μ > 0`). -/
theorem equilibrium_unique_of_strongPseudomonotonicity [NormedAddCommGroup E]
    {μ : ℝ} {f : E → E → ℝ} {K : Set E} {x y : E} (hμ : 0 < μ)
    (hsp : IsStronglyPseudomonotoneBifunctionOn μ f K)
    (hx : IsEquilibriumSolution f K x) (hy : IsEquilibriumSolution f K y) :
    x = y := by
  have h1 : f y x ≤ -μ * ‖x - y‖ ^ 2 := hsp hx.1 hy.1 (hx.2 hy.1)
  have h2 : 0 ≤ f y x := hy.2 hx.1
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

theorem isEPGapLE_iff_isApproxEquilibriumSolution {ε : ℝ} {f : E → E → ℝ} {K : Set E} {x : E} :
    IsApproxEquilibriumSolution ε f K x ↔ x ∈ K ∧ IsEPGapLE f K x ε :=
  Iff.rfl

/-- Characterization of the gap function `epGap`: on any point `x ∈ K` with `f x x = 0` and
bounded gap supremum, `epGap f K x ≥ 0` and `epGap f K x = 0 ↔ IsEquilibriumSolution f K x`. -/
@[main_result, folklore]
theorem epGap_nonneg_and_eq_zero_iff {f : E → E → ℝ} {K : Set E} {x : E}
    (hd : ∀ u ∈ K, f u u = 0) (hx : x ∈ K)
    (hbd : BddAbove (range fun y : K ↦ -f x y)) :
    0 ≤ epGap f K x ∧ (epGap f K x = 0 ↔ IsEquilibriumSolution f K x) := by
  have hnn : 0 ≤ epGap f K x := by
    have h0 : -f x x = 0 := by simp [hd x hx]
    rw [← h0]
    exact le_ciSup hbd ⟨x, hx⟩
  refine ⟨hnn, ?_⟩
  constructor
  · intro h0
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hle : -f x y ≤ epGap f K x := le_ciSup hbd ⟨y, hy⟩
    linarith
  · intro hsol
    refine le_antisymm ?_ hnn
    have : Nonempty K := ⟨⟨x, hx⟩⟩
    exact ciSup_le fun y ↦ neg_nonpos.mpr (hsol.2 y.2)

end CoreDefs

section VIBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsEquilibriumSolution` for the VI bifunction `(u, v) ↦ F u (v - u)` is exactly
`IsVISolution F K x`. -/
theorem isEquilibriumSolution_iff_isVISolution {F : E → StrongDual ℝ E} {K : Set E} {x : E} :
    IsEquilibriumSolution (fun u v ↦ F u (v - u)) K x ↔ IsVISolution F K x :=
  Iff.rfl

/-- `IsMintyEquilibriumSolution` for `(u, v) ↦ F u (v - u)` is exactly `IsMintySolution F K x`. -/
theorem isMintyEquilibriumSolution_iff_isMintySolution {F : E → StrongDual ℝ E} {K : Set E}
    {x : E} :
    IsMintyEquilibriumSolution (fun u v ↦ F u (v - u)) K x ↔ IsMintySolution F K x := by
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  dsimp only
  rw [show x - y = -(y - x) by abel, map_neg]
  constructor <;> intro h <;> linarith

/-- Monotonicity of the VI bifunction coincides with `IsMonotoneOn`. -/
theorem isMonotoneBifunctionOn_iff_isMonotoneOn {F : E → StrongDual ℝ E} {K : Set E} :
    IsMonotoneBifunctionOn (fun u v ↦ F u (v - u)) K ↔ IsMonotoneOn F K := by
  constructor
  · intro h x hx y hy
    have hxy := h hx hy
    dsimp only at hxy
    rw [show y - x = -(x - y) by abel, map_neg] at hxy
    simp only [sub_apply]
    linarith
  · intro h x hx y hy
    have hxy := h hx hy
    simp only [sub_apply] at hxy
    dsimp only
    rw [show y - x = -(x - y) by abel, map_neg]
    linarith

/-- Pseudomonotonicity of the VI bifunction coincides with `IsPseudomonotoneOn`. -/
theorem isPseudomonotoneBifunctionOn_iff_isPseudomonotoneOn {F : E → StrongDual ℝ E}
    {K : Set E} :
    IsPseudomonotoneBifunctionOn (fun u v ↦ F u (v - u)) K ↔ IsPseudomonotoneOn F K := by
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  dsimp only
  rw [show x - y = -(y - x) by abel, map_neg]
  constructor <;> intro h <;> linarith

/-- Strong monotonicity of the VI bifunction coincides with `IsStronglyMonotoneOn`. -/
theorem isStronglyMonotoneBifunctionOn_iff_isStronglyMonotoneOn {μ : ℝ}
    {F : E → StrongDual ℝ E} {K : Set E} :
    IsStronglyMonotoneBifunctionOn μ (fun u v ↦ F u (v - u)) K ↔ IsStronglyMonotoneOn μ F K := by
  constructor
  · intro h x hx y hy
    have hxy := h hx hy
    dsimp only at hxy
    rw [show y - x = -(x - y) by abel, map_neg] at hxy
    simp only [sub_apply]
    linarith
  · intro h x hx y hy
    have hxy := h hx hy
    simp only [sub_apply] at hxy
    dsimp only
    rw [show y - x = -(x - y) by abel, map_neg]
    linarith

end VIBridges

section TopologicalExistenceAndMinty

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
private lemma isClosed_sublevel_of_lscOn {K : Set E} {g : E → ℝ} {c : ℝ}
    (hK : IsClosed K) (hlsc : LowerSemicontinuousOn g K) :
    IsClosed {x ∈ K | g x ≤ c} := by
  have hsub : IsClosed (((↑) : K → E) ⁻¹' {x | g x ≤ c}) :=
    (lowerSemicontinuous_restrict_iff.mpr hlsc).isClosed_preimage c
  obtain ⟨G, hGc, hGeq⟩ := isClosed_induced_iff.mp hsub
  have heq : {x ∈ K | g x ≤ c} = K ∩ G := by
    ext x
    constructor
    · rintro ⟨hxK, hxg⟩
      refine ⟨hxK, ?_⟩
      have : (⟨x, hxK⟩ : K) ∈ ((↑) : K → E) ⁻¹' G := by rwa [hGeq]
      exact this
    · rintro ⟨hxK, hxG⟩
      refine ⟨hxK, ?_⟩
      have : (⟨x, hxK⟩ : K) ∈ ((↑) : K → E) ⁻¹' {x | g x ≤ c} := by rwa [← hGeq]
      exact this
  rw [heq]
  exact hK.inter hGc

/-- **Blum–Oettli existence on compact convex sets** (strict-lower-section convexity form,
via Ky Fan's inequality [fan1972]). Adapted; differs from [fan1972] in formalization scope. -/
@[main_result, cite fan1972 "pp. 103–113, Blum–Oettli equilibrium existence" (relation := adapted)]
theorem exists_isEquilibriumSolution_of_convex_lt {K : Set E}
    (hne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) {f : E → E → ℝ}
    (hd : ∀ x ∈ K, 0 ≤ f x x)
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ f x y) K)
    (hconv_lt : ∀ x ∈ K, Convex ℝ {y ∈ K | f x y < 0}) :
    ∃ x ∈ K, ∀ y ∈ K, 0 ≤ f x y := by
  have hlsc : ∀ y ∈ K, LowerSemicontinuousOn (fun x ↦ -f x y) K := by
    intro y hy x hx c hxc
    have hlt : f x y < -c := by linarith
    exact (husc y hy x hx (-c) hlt).mono fun z hz ↦ by linarith
  have hpos : ∀ x ∈ K, Convex ℝ {y ∈ K | 0 < -f x y} := by
    intro x hx
    convert hconv_lt x hx using 1
    ext y; simp
  obtain ⟨x, hx, hle⟩ := Minimax.kyFan_inequality_of_convex_gt hne hc hv (r := 0) hlsc hpos
    (fun x hx ↦ neg_nonpos.mpr (hd x hx))
  exact ⟨x, hx, fun y hy ↦ by linarith [hle y hy]⟩

/-- **Blum–Oettli existence theorem on compact convex sets** (convex-in-second-argument form,
via Ky Fan's inequality [fan1972]). Adapted; differs from [fan1972] in formalization scope. -/
@[main_result, cite fan1972 "pp. 103–113, Equilibrium existence for convex bifunctions"
  (relation := adapted)]
theorem exists_isEquilibriumSolution_compact {K : Set E}
    (hne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) {f : E → E → ℝ}
    (hd : ∀ x ∈ K, f x x = 0)
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ f x y) K)
    (hcv : ∀ x ∈ K, ConvexOn ℝ K (f x)) :
    ∃ x ∈ K, ∀ y ∈ K, 0 ≤ f x y := by
  refine exists_isEquilibriumSolution_of_convex_lt hne hc hv (fun x hx ↦ (hd x hx).ge) husc ?_
  intro x hx y hy z hz a b ha hb hab
  refine ⟨hv hy.1 hz.1 ha hb hab, ?_⟩
  have hle := (hcv x hx).2 hy.1 hz.1 ha hb hab
  simp only [smul_eq_mul] at hle
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hz.2
  · have h1 : a * f x y < 0 := mul_neg_of_pos_of_neg ha_pos hy.2
    have h2 : b * f x z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hz.2.le
    linarith

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- **Minty lemma for equilibrium problems**: on a convex set `K`, if `f u u ≥ 0`, `f u` is
convex on `K`, and `t ↦ f (u + t • (y - u)) y` is right-continuous at `0` within `(0, 1]`,
every Minty equilibrium solution solves `EP(f, K)`. -/
@[main_result, folklore]
theorem IsMintyEquilibriumSolution.isEquilibriumSolution {K : Set E} {f : E → E → ℝ} {x : E}
    (hv : Convex ℝ K) (hd : ∀ u ∈ K, 0 ≤ f u u)
    (hcv : ∀ u ∈ K, ConvexOn ℝ K (f u))
    (hhemi : ∀ u ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (u + t • (y - u)) y) (Ioc 0 1) 0)
    (hM : IsMintyEquilibriumSolution f K x) :
    IsEquilibriumSolution f K x := by
  refine ⟨hM.1, fun y hy ↦ ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ f (x + t • (y - x)) y) (𝓝[Ioc 0 1] 0) (𝓝 (f x y)) := by
    simpa using (hhemi x hM.1 y hy).tendsto
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  set xt : E := x + t • (y - x)
  have hxt_eq : xt = (1 - t) • x + t • y := by
    dsimp only [xt]; rw [sub_smul, one_smul, smul_sub]; abel
  have hxt_mem : xt ∈ K := by
    rw [hxt_eq]
    exact hv hM.1 hy (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have hdiag : 0 ≤ f xt xt := hd xt hxt_mem
  have hminty : f xt x ≤ 0 := hM.2 hxt_mem
  have hconv : f xt xt ≤ (1 - t) * f xt x + t * f xt y := by
    have h := (hcv xt hxt_mem).2 hM.1 hy (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    simpa only [← hxt_eq, smul_eq_mul] using h
  have hterm : (1 - t) * f xt x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hminty
  exact nonneg_of_mul_nonneg_right (by linarith) ht.1

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- **Blum–Oettli Minty equivalence for pseudomonotone bifunctions** on a convex set `K`. -/
@[main_result, folklore]
theorem isEquilibriumSolution_iff_isMintyEquilibriumSolution_of_pseudomonotone
    {K : Set E} {f : E → E → ℝ} {x : E}
    (hv : Convex ℝ K) (hd : ∀ u ∈ K, f u u = 0)
    (hpseudo : IsPseudomonotoneBifunctionOn f K)
    (hcv : ∀ u ∈ K, ConvexOn ℝ K (f u))
    (hhemi : ∀ u ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (u + t • (y - u)) y) (Ioc 0 1) 0) :
    IsEquilibriumSolution f K x ↔ IsMintyEquilibriumSolution f K x :=
  ⟨IsEquilibriumSolution.isMintyEquilibriumSolution hpseudo,
    IsMintyEquilibriumSolution.isEquilibriumSolution hv (fun u hu ↦ (hd u hu).ge) hcv hhemi⟩

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The solution set of a pseudomonotone, hemicontinuous equilibrium problem with convex,
lower-semicontinuous second argument on a closed convex set `K` is closed and convex. -/
theorem equilibriumSolutionSet_closedConvex {K : Set E} {f : E → E → ℝ}
    (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    (hd : ∀ u ∈ K, f u u = 0)
    (hpseudo : IsPseudomonotoneBifunctionOn f K)
    (hcv : ∀ u ∈ K, ConvexOn ℝ K (f u))
    (hlsc : ∀ y ∈ K, LowerSemicontinuousOn (fun x ↦ f y x) K)
    (hhemi : ∀ u ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (u + t • (y - u)) y) (Ioc 0 1) 0) :
    IsClosed {x | IsEquilibriumSolution f K x} ∧ Convex ℝ {x | IsEquilibriumSolution f K x} := by
  have heq : {x | IsEquilibriumSolution f K x} =
      K ∩ ⋂ y : K, {x ∈ K | f y x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [isEquilibriumSolution_iff_isMintyEquilibriumSolution_of_pseudomonotone
      hK_cv hd hpseudo hcv hhemi]
    constructor
    · intro h; exact ⟨h.1, fun y ↦ ⟨h.1, h.2 y.2⟩⟩
    · rintro ⟨hxK, h⟩; exact ⟨hxK, fun y hy ↦ (h ⟨y, hy⟩).2⟩
  rw [heq]
  exact ⟨hK_cl.inter (isClosed_iInter fun y ↦ isClosed_sublevel_of_lscOn hK_cl (hlsc y y.2)),
    hK_cv.inter (convex_iInter fun y ↦ (hcv y y.2).convex_le 0)⟩

end TopologicalExistenceAndMinty

section HilbertProximalResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proximal regularization of a bifunction `f` at center `z` with parameter `r > 0`:
`epRegBifunction r f z x y := f x y + r⁻¹ * ⟪y - x, x - z⟫_ℝ`. -/
noncomputable def epRegBifunction (r : ℝ) (f : H → H → ℝ) (z x y : H) : ℝ :=
  f x y + r⁻¹ * ⟪y - x, x - z⟫_ℝ

theorem epRegBifunction_diag {r : ℝ} {f : H → H → ℝ} {z x : H} (hd : f x x = 0) :
    epRegBifunction r f z x x = 0 := by
  simp [epRegBifunction, hd]

theorem isStronglyMonotoneBifunctionOn_epRegBifunction
    {r : ℝ} {f : H → H → ℝ} {K : Set H} {z : H}
    (hr : 0 < r) (hmono : IsMonotoneBifunctionOn f K) :
    IsStronglyMonotoneBifunctionOn r⁻¹ (epRegBifunction r f z) K := by
  intro x hx y hy
  have hm := hmono hx hy
  have hinner : ⟪y - x, x - z⟫_ℝ + ⟪x - y, y - z⟫_ℝ = -‖x - y‖ ^ 2 := by
    calc ⟪y - x, x - z⟫_ℝ + ⟪x - y, y - z⟫_ℝ
        = ⟪y - x, x - z⟫_ℝ - ⟪y - x, y - z⟫_ℝ := by
          rw [show x - y = -(y - x) by abel, inner_neg_left]; ring
      _ = ⟪y - x, (x - z) - (y - z)⟫_ℝ := (inner_sub_right _ _ _).symm
      _ = ⟪y - x, -(y - x)⟫_ℝ := by congr 1; abel
      _ = -‖y - x‖ ^ 2 := by rw [inner_neg_right, real_inner_self_eq_norm_sq]
      _ = -‖x - y‖ ^ 2 := by rw [norm_sub_rev]
  dsimp only [epRegBifunction]
  have hsum : (f x y + r⁻¹ * ⟪y - x, x - z⟫_ℝ) + (f y x + r⁻¹ * ⟪x - y, y - z⟫_ℝ) =
      (f x y + f y x) + r⁻¹ * (⟪y - x, x - z⟫_ℝ + ⟪x - y, y - z⟫_ℝ) := by ring
  rw [hsum, hinner]
  have : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  linarith

private lemma convexOn_epRegBifunction_snd {r : ℝ} {f : H → H → ℝ} {K : Set H} {z x : H}
    (hcv : ConvexOn ℝ K (f x)) :
    ConvexOn ℝ K (epRegBifunction r f z x) := by
  refine ⟨hcv.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have h1 := hcv.2 hu hv ha hb hab
  have haff : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
    calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
      _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only [epRegBifunction] at h1 ⊢
  simp only [smul_eq_mul] at h1 ⊢
  rw [haff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith

omit [InnerProductSpace ℝ H] in
private lemma isClosed_epigraph_of_lscOn {K : Set H} {g : H → ℝ}
    (hK_cl : IsClosed K) (hlsc : LowerSemicontinuousOn g K) :
    IsClosed {p : H × ℝ | p.1 ∈ K ∧ g p.1 ≤ p.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro p p₀ hp hlim
  have hp1_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 p₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hp2_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p₀.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hp1_mem : p₀.1 ∈ K := hK_cl.mem_of_tendsto hp1_lim (Eventually.of_forall fun n ↦ (hp n).1)
  refine ⟨hp1_mem, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hev1 : ∀ᶠ n in atTop, c < g (p n).1 := by
    have ht : Tendsto (fun n ↦ (⟨(p n).1, (hp n).1⟩ : K)) atTop (𝓝 ⟨p₀.1, hp1_mem⟩) :=
      tendsto_subtype_rng.mpr hp1_lim
    exact ht.eventually ((lowerSemicontinuous_restrict_iff.mpr hlsc) ⟨p₀.1, hp1_mem⟩ c hc2)
  have hev2 : ∀ᶠ n in atTop, (p n).2 < c := hp2_lim.eventually (Iio_mem_nhds hc1)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  linarith [(hp n).2]

/-- **Proximal equilibrium resolvent theorem** (Blum–Oettli / Combettes–Hirstoaga) on arbitrary
complete real Hilbert spaces: if `K` is nonempty, closed, and convex, `f` is monotone, vanishes
on the diagonal, is convex and lower semicontinuous in the second argument, and hemicontinuous
in the first argument along segments of `K`, then for every `r > 0` and `z ∈ H` the regularized
equilibrium problem `EP(epRegBifunction r f z, K)` has a unique solution.
No compactness of `K`, finite dimensionality, or weak upper semicontinuity in the first argument
is required. -/
@[main_result, folklore]
theorem ep_proximal_resolvent_existsUnique [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    {f : H → H → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ K, f x x = 0)
    (hmono : IsMonotoneBifunctionOn f K)
    (hcv : ∀ x ∈ K, ConvexOn ℝ K (f x))
    (hlsc : ∀ x ∈ K, LowerSemicontinuousOn (f x) K)
    (hhemi : ∀ x ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (x + t • (y - x)) y) (Ioc 0 1) 0) :
    ∀ z : H, ∃! x, IsEquilibriumSolution (epRegBifunction r f z) K x := by
  intro z
  have hsm := isStronglyMonotoneBifunctionOn_epRegBifunction (r := r) (z := z) hr hmono
  have hsp := hsm.isStronglyPseudomonotoneBifunctionOn
  have huniq : ∀ x y, IsEquilibriumSolution (epRegBifunction r f z) K x →
      IsEquilibriumSolution (epRegBifunction r f z) K y → x = y :=
    fun x y hx hy ↦ equilibrium_unique_of_strongPseudomonotonicity (inv_pos.mpr hr) hsp hx hy
  obtain ⟨a, haK⟩ := hne
  have hepi_a : IsClosed {p : H × ℝ | p.1 ∈ K ∧ f a p.1 ≤ p.2} :=
    isClosed_epigraph_of_lscOn hK_cl (hlsc a haK)
  obtain ⟨ℓ, d, haff⟩ := exists_affineMinorant_of_isClosed_epigraph (hcv a haK) ⟨a, haK⟩ hepi_a
  let A : ℝ := r * (‖ℓ‖ + r⁻¹ * ‖a - z‖)
  let B : ℝ := r * |ℓ z + d|
  let R : ℝ := max ‖a - z‖ (A + B + 1) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ ‖a - z‖ := norm_nonneg _
    have : ‖a - z‖ ≤ max ‖a - z‖ (A + B + 1) := le_max_left _ _
    linarith
  have ha_ball : a ∈ closedBall z R := by
    rw [mem_closedBall, dist_eq_norm]
    have : ‖a - z‖ ≤ max ‖a - z‖ (A + B + 1) := le_max_left _ _
    linarith
  let KR : Set H := K ∩ closedBall z R
  have hKR_ne : KR.Nonempty := ⟨a, haK, ha_ball⟩
  have hKR_cl : IsClosed KR := hK_cl.inter isClosed_closedBall
  have hKR_cv : Convex ℝ KR := hK_cv.inter (convex_closedBall z R)
  have hKR_bdd : Bornology.IsBounded KR := isBounded_closedBall.subset inter_subset_right
  -- Step 1: Apply Ky Fan's KKM lemma in the weak topology to find a Minty solution on `KR`.
  let g := epRegBifunction r f z
  let W : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' KR
  have hW_ne : W.Nonempty := hKR_ne.image _
  have hW_comp : IsCompact W :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image hKR_bdd hKR_cl hKR_cv
  have hW_cv : Convex ℝ W := hKR_cv.linear_image (toWeakSpace ℝ H).toLinearMap
  let F : KR → Set (WeakSpace ℝ H) :=
    fun y ↦ toWeakSpace ℝ H '' {x ∈ KR | g y.1 x ≤ 0}
  have hKKM : KKM.IsKKMMap (fun y : KR ↦ toWeakSpace ℝ H y.1) F := by
    intro J w hw
    have hw_mem : w ∈ W :=
      convexHull_min (by rintro _ ⟨y, -, rfl⟩; exact ⟨y.1, y.2, rfl⟩) hW_cv hw
    obtain ⟨x, hxKR, rfl⟩ := hw_mem
    by_contra hnot
    have hlt_all : ∀ y ∈ J, 0 < g y.1 x := by
      intro y hy
      by_contra hle
      push Not at hle
      exact hnot (mem_iUnion₂.mpr ⟨y, hy, ⟨x, ⟨hxKR, hle⟩, rfl⟩⟩)
    have hneg_all : ∀ y ∈ J, g x y.1 < 0 := by
      intro y hy
      have hm := hsm hxKR.1 y.2.1
      have hsq : 0 ≤ r⁻¹ * ‖x - y.1‖ ^ 2 := by positivity
      linarith [hlt_all y hy]
    have hx_hull : x ∈ convexHull ℝ ((fun y : KR ↦ y.1) '' (J : Set KR)) := by
      let e := (toWeakSpace ℝ H).symm.toLinearMap
      have := (mem_convexHull_iff_exists_fintype.mp hw)
      obtain ⟨ι, _, c, pt, hc_nn, hc_sum, hpt_mem, hcomb⟩ := this
      refine mem_convexHull_iff_exists_fintype.mpr ?_
      refine ⟨ι, inferInstance, c, fun i ↦ e (pt i), hc_nn, hc_sum, ?_, ?_⟩
      · intro i
        obtain ⟨y, hyJ, hy_eq⟩ := hpt_mem i
        exact ⟨y, hyJ, by dsimp only [e]; rw [← hy_eq]; simp⟩
      · have hlin := congrArg e hcomb
        simpa [e, map_sum, map_smul] using hlin
    have hcv_neg : Convex ℝ {y ∈ K | g x y < 0} := by
      intro u hu v hv s t hs ht hst
      refine ⟨hK_cv hu.1 hv.1 hs ht hst, ?_⟩
      have hle := (convexOn_epRegBifunction_snd (r := r) (z := z) (hcv x hxKR.1)).2
        hu.1 hv.1 hs ht hst
      simp only [smul_eq_mul] at hle
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        subst ht1; simpa using hv.2
      · have h1 : s * g x u < 0 := mul_neg_of_pos_of_neg hs_pos hu.2
        have h2 : t * g x v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hv.2.le
        linarith
    have hsub : ((fun y : KR ↦ y.1) '' (J : Set KR)) ⊆ {y ∈ K | g x y < 0} := by
      rintro _ ⟨y, hyJ, rfl⟩
      exact ⟨y.2.1, hneg_all y hyJ⟩
    have hx_neg : g x x < 0 := (convexHull_min hsub hcv_neg hx_hull).2
    have hx_zero : g x x = 0 := epRegBifunction_diag (hd x hxKR.1)
    linarith
  have hF_cl : ∀ y : KR, IsClosed (((↑) : W → WeakSpace ℝ H) ⁻¹' F y) := by
    intro y
    have hcl_norm : IsClosed {x ∈ KR | g y.1 x ≤ 0} := by
      have hlsc_y : LowerSemicontinuousOn (g y.1) KR := by
        intro x hx c hxc
        let q : H → ℝ := fun w ↦ r⁻¹ * ⟪w - y.1, y.1 - z⟫_ℝ
        have hq : Continuous q := by dsimp only [q]; fun_prop
        let δ : ℝ := (f y.1 x + q x - c) / 2
        have hδ : 0 < δ := half_pos (sub_pos.mpr hxc)
        have h1 : ∀ᶠ w in 𝓝[KR] x, f y.1 x - δ < f y.1 w :=
          (hlsc y.1 y.2.1).mono inter_subset_left x hx (f y.1 x - δ) (by linarith)
        have h2 : ∀ᶠ w in 𝓝[KR] x, q x - δ < q w :=
          hq.continuousWithinAt.eventually (Ioi_mem_nhds (by linarith))
        exact (h1.and h2).mono fun w ⟨hw1, hw2⟩ ↦ by
          dsimp only [g, epRegBifunction, q, δ] at *; linarith
      exact isClosed_sublevel_of_lscOn hKR_cl hlsc_y
    have hcv_norm : Convex ℝ {x ∈ KR | g y.1 x ≤ 0} :=
      ((convexOn_epRegBifunction_snd (r := r) (z := z) (hcv y.1 y.2.1)).subset
        inter_subset_left hKR_cv).convex_le 0
    exact (hcv_norm.isClosed_toWeakSpace_image hcl_norm).preimage continuous_subtype_val
  obtain ⟨wR, hwR_W, hwR_all⟩ := hKKM.exists_mem_forall_mem (s := W)
    (fun y ↦ ⟨y.1, y.2, rfl⟩) hW_ne hW_comp hW_cv hF_cl
  obtain ⟨xR, hxR_KR, rfl⟩ := hwR_W
  have hMinty_KR : IsMintyEquilibriumSolution g KR xR := by
    refine ⟨hxR_KR, fun y hyKR ↦ ?_⟩
    obtain ⟨u, hu, heq⟩ := hwR_all ⟨y, hyKR⟩
    have hux : u = xR := (toWeakSpace ℝ H).injective heq
    exact hux ▸ hu.2
  -- Step 2: Apply the Minty lemma to get a Stampacchia solution on `KR`.
  have hhemi_g : ∀ u ∈ KR, ∀ y ∈ KR,
      ContinuousWithinAt (fun t : ℝ ↦ g (u + t • (y - u)) y) (Ioc 0 1) 0 := by
    intro u hu y hy
    have h1 := hhemi u hu.1 y hy.1
    have h2 : Continuous (fun t : ℝ ↦ r⁻¹ * ⟪y - (u + t • (y - u)), (u + t • (y - u)) - z⟫_ℝ) := by
      fun_prop
    exact h1.add h2.continuousWithinAt
  have hSol_KR : IsEquilibriumSolution g KR xR :=
    hMinty_KR.isEquilibriumSolution hKR_cv
      (fun u hu ↦ (epRegBifunction_diag (hd u hu.1)).ge)
      (fun u hu ↦ (convexOn_epRegBifunction_snd (r := r) (z := z) (hcv u hu.1)).subset
        inter_subset_left hKR_cv)
      hhemi_g
  -- Step 3: Coercivity puts `xR` strictly inside `ball z R`.
  have hxR_lt_R : ‖xR - z‖ < R := by
    have h0 : 0 ≤ f xR a + r⁻¹ * ⟪a - xR, xR - z⟫_ℝ := hSol_KR.2 ⟨haK, ha_ball⟩
    have hmono_xa : f xR a ≤ -f a xR := by linarith [hmono hxR_KR.1 haK]
    have hminor : ℓ xR + d ≤ f a xR := haff xR hxR_KR.1
    have hℓ_bd : -(ℓ xR + d) ≤ ‖ℓ‖ * ‖xR - z‖ + |ℓ z + d| := by
      have hdecomp : ℓ xR + d = ℓ (xR - z) + (ℓ z + d) := by rw [map_sub]; ring
      rw [hdecomp]
      have h1 : -ℓ (xR - z) ≤ ‖ℓ‖ * ‖xR - z‖ :=
        (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (xR - z))
      have h2 : -(ℓ z + d) ≤ |ℓ z + d| := neg_le_abs _
      linarith
    have hprox_bd : ⟪a - xR, xR - z⟫_ℝ ≤ ‖a - z‖ * ‖xR - z‖ - ‖xR - z‖ ^ 2 := by
      have hsplit : a - xR = (a - z) - (xR - z) := by abel
      rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith [(le_abs_self _).trans (abs_real_inner_le_norm (a - z) (xR - z))]
    have hquad : ‖xR - z‖ ^ 2 ≤ A * ‖xR - z‖ + B := by
      have hinv : 0 < r⁻¹ := inv_pos.mpr hr
      have h1 : r⁻¹ * ‖xR - z‖ ^ 2 ≤ (‖ℓ‖ + r⁻¹ * ‖a - z‖) * ‖xR - z‖ + |ℓ z + d| := by
        have := mul_le_mul_of_nonneg_left hprox_bd hinv.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      have hcancel : r * (r⁻¹ * ‖xR - z‖ ^ 2) = ‖xR - z‖ ^ 2 := by field_simp [hr.ne']
      rw [hcancel] at h2
      dsimp only [A, B]
      linarith
    have hle_AB : ‖xR - z‖ ≤ A + B + 1 := by
      by_contra hgt
      push Not at hgt
      have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
      have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
      have hs1 : 1 ≤ ‖xR - z‖ := by linarith
      have hsA : B + 1 < ‖xR - z‖ - A := by linarith
      nlinarith
    have : A + B + 1 ≤ max ‖a - z‖ (A + B + 1) := le_max_right _ _
    linarith
  -- Step 4: Convexity extends the solution from `KR` to all of `K`.
  have hSol_K : IsEquilibriumSolution g K xR := by
    refine ⟨hxR_KR.1, fun y hyK ↦ ?_⟩
    by_cases hyx : y = xR
    · subst hyx; exact (epRegBifunction_diag (hd y hyK)).ge
    have hdy_pos : 0 < ‖y - xR‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    let t : ℝ := min 1 ((R - ‖xR - z‖) / (2 * ‖y - xR‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr hxR_lt_R) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let xt : H := (1 - t) • xR + t • y
    have hxt_K : xt ∈ K := hK_cv hxR_KR.1 hyK (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    have hxt_ball : xt ∈ closedBall z R := by
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : xt - z = (xR - z) + t • (y - xR) := by
        dsimp only [xt]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff]
      have ht_bd : t * ‖y - xR‖ ≤ (R - ‖xR - z‖) / 2 := by
        calc t * ‖y - xR‖ ≤ ((R - ‖xR - z‖) / (2 * ‖y - xR‖)) * ‖y - xR‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hdy_pos.le
          _ = (R - ‖xR - z‖) / 2 := by field_simp [hdy_pos.ne']
      calc ‖(xR - z) + t • (y - xR)‖ ≤ ‖xR - z‖ + ‖t • (y - xR)‖ := norm_add_le _ _
        _ = ‖xR - z‖ + t * ‖y - xR‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ R := by linarith
    have hge_xt : 0 ≤ g xR xt := hSol_KR.2 ⟨hxt_K, hxt_ball⟩
    have hconv_xt : g xR xt ≤ (1 - t) * g xR xR + t * g xR y := by
      have h := (convexOn_epRegBifunction_snd (r := r) (z := z) (hcv xR hxR_KR.1)).2
        hxR_KR.1 hyK (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
      simpa only [smul_eq_mul] using h
    have hdiag_xR : g xR xR = 0 := epRegBifunction_diag (hd xR hxR_KR.1)
    rw [hdiag_xR, mul_zero, zero_add] at hconv_xt
    exact nonneg_of_mul_nonneg_right (hge_xt.trans hconv_xt) ht_pos
  exact ⟨xR, hSol_K, fun y hy ↦ huniq y xR hy hSol_K⟩

/-- The single-valued equilibrium resolvent `J_r : H → H` associated with a monotone
bifunction `f` on `K`. -/
noncomputable def epResolvent [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    {f : H → H → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ K, f x x = 0)
    (hmono : IsMonotoneBifunctionOn f K)
    (hcv : ∀ x ∈ K, ConvexOn ℝ K (f x))
    (hlsc : ∀ x ∈ K, LowerSemicontinuousOn (f x) K)
    (hhemi : ∀ x ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (x + t • (y - x)) y) (Ioc 0 1) 0) (z : H) : H :=
  (ep_proximal_resolvent_existsUnique hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z).choose

theorem epResolvent_spec [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    {f : H → H → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ K, f x x = 0)
    (hmono : IsMonotoneBifunctionOn f K)
    (hcv : ∀ x ∈ K, ConvexOn ℝ K (f x))
    (hlsc : ∀ x ∈ K, LowerSemicontinuousOn (f x) K)
    (hhemi : ∀ x ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (x + t • (y - x)) y) (Ioc 0 1) 0) (z : H) :
    IsEquilibriumSolution (epRegBifunction r f z) K
      (epResolvent hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z) :=
  (ep_proximal_resolvent_existsUnique hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z).choose_spec.1

/-- **Firm nonexpansiveness of the equilibrium resolvent** (Combettes–Hirstoaga):
`‖J_r z₁ - J_r z₂‖² ≤ ⟪J_r z₁ - J_r z₂, z₁ - z₂⟫_ℝ` for all `z₁, z₂ ∈ H`. -/
@[main_result, folklore]
theorem epResolvent_firmlyNonexpansive [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    {f : H → H → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ K, f x x = 0)
    (hmono : IsMonotoneBifunctionOn f K)
    (hcv : ∀ x ∈ K, ConvexOn ℝ K (f x))
    (hlsc : ∀ x ∈ K, LowerSemicontinuousOn (f x) K)
    (hhemi : ∀ x ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (x + t • (y - x)) y) (Ioc 0 1) 0) :
    FirmlyNonexpansive
      (epResolvent hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi) := by
  intro z₁ z₂
  let J := epResolvent hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi
  have h1 := epResolvent_spec hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z₁
  have h2 := epResolvent_spec hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z₂
  have hi1 : 0 ≤ f (J z₁) (J z₂) + r⁻¹ * ⟪J z₂ - J z₁, J z₁ - z₁⟫_ℝ := h1.2 h2.1
  have hi2 : 0 ≤ f (J z₂) (J z₁) + r⁻¹ * ⟪J z₁ - J z₂, J z₂ - z₂⟫_ℝ := h2.2 h1.1
  have hm := hmono h1.1 h2.1
  have hcomb : 0 ≤ r⁻¹ * (⟪J z₂ - J z₁, J z₁ - z₁⟫_ℝ + ⟪J z₁ - J z₂, J z₂ - z₂⟫_ℝ) := by
    linarith
  have hnonneg : 0 ≤ ⟪J z₂ - J z₁, J z₁ - z₁⟫_ℝ + ⟪J z₁ - J z₂, J z₂ - z₂⟫_ℝ :=
    nonneg_of_mul_nonneg_right hcomb (inv_pos.mpr hr)
  have halg : ⟪J z₂ - J z₁, J z₁ - z₁⟫_ℝ + ⟪J z₁ - J z₂, J z₂ - z₂⟫_ℝ =
      ⟪J z₁ - J z₂, z₁ - z₂⟫_ℝ - ‖J z₁ - J z₂‖ ^ 2 := by
    calc ⟪J z₂ - J z₁, J z₁ - z₁⟫_ℝ + ⟪J z₁ - J z₂, J z₂ - z₂⟫_ℝ
        = ⟪J z₁ - J z₂, J z₂ - z₂⟫_ℝ - ⟪J z₁ - J z₂, J z₁ - z₁⟫_ℝ := by
          rw [show J z₂ - J z₁ = -(J z₁ - J z₂) by abel, inner_neg_left]; ring
      _ = ⟪J z₁ - J z₂, (J z₂ - z₂) - (J z₁ - z₁)⟫_ℝ := (inner_sub_right _ _ _).symm
      _ = ⟪J z₁ - J z₂, (z₁ - z₂) - (J z₁ - J z₂)⟫_ℝ := by congr 1; abel
      _ = ⟪J z₁ - J z₂, z₁ - z₂⟫_ℝ - ‖J z₁ - J z₂‖ ^ 2 := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- **Fixed points of the equilibrium resolvent are exactly the solutions of `EP(f, K)`**. -/
theorem epResolvent_fixedPoint_iff [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    {f : H → H → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ K, f x x = 0)
    (hmono : IsMonotoneBifunctionOn f K)
    (hcv : ∀ x ∈ K, ConvexOn ℝ K (f x))
    (hlsc : ∀ x ∈ K, LowerSemicontinuousOn (f x) K)
    (hhemi : ∀ x ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (x + t • (y - x)) y) (Ioc 0 1) 0) {z : H} :
    epResolvent hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z = z ↔
      IsEquilibriumSolution f K z := by
  have hspec := ep_proximal_resolvent_existsUnique hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z
  constructor
  · intro hfix
    have hsol := epResolvent_spec hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z
    rw [hfix] at hsol
    refine ⟨hsol.1, fun y hy ↦ ?_⟩
    have := hsol.2 hy
    simpa [epRegBifunction] using this
  · intro hsol
    refine hspec.unique (epResolvent_spec hne hK_cl hK_cv hr hd hmono hcv hlsc hhemi z) ?_
    refine ⟨hsol.1, fun y hy ↦ ?_⟩
    simpa [epRegBifunction] using hsol.2 hy

end HilbertProximalResolvent

end OptimizationDynamics.VI
