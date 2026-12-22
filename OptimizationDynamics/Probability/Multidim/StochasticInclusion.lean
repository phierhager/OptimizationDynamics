/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.SteinerSelection
public import OptimizationDynamics.Probability.Multidim.EulerGrid
public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud
import Mathlib.Probability.Independence.Integration
import OptimizationDynamics.Foundations.Probability.Ito.GaussianMoments
import OptimizationDynamics.Probability.Multidim.GlobalMultiSDE
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Nonautonomous
import OptimizationDynamics.Probability.StochasticInclusion

/-! # Multidimensional Stochastic Differential Inclusions (`4.22`)

This module extends scalar stochastic differential inclusions to multidimensional state spaces
`MultiState d := EuclideanSpace ℝ (Fin d)` driven by `m`-dimensional orthogonal filtered Brownian
systems `IsOrthogonalFilteredBrownian W ℱ μ` (canonically `multiWienerMeasure m`) starting from
arbitrary `ℱ₀`-measurable `L²` initial states `X₀`:

```text
dX_t ∈ F(t, ω, X_t) dt + G(t, ω, X_t) dW_t,   X₀ ∈ L²(ℱ₀).
```

## Main results

* `exists_multi_lipschitz_sdi` and `exists_global_multi_lipschitz_sdi`: finite-horizon and global
  `[0, ∞)` strong solutions for nonautonomous random predictable Hausdorff-Lipschitz compact convex
  correspondences via multidimensional Gaussian Steiner Lipschitz selection.
* `exists_predictable_control_of_multi_sdi`: multidimensional Filippov predictable measurable
  control selection for compact-action parameterized SDIs.
* `exists_multi_marchaud_euler_sdi`: Kuratowski–Ryll-Nardzewski Borel linear-growth selection and
  adapted multidimensional Euler–Maruyama approximations with uniform `L²` moment bounds for
  general non-Lipschitz closed-graph linear-growth correspondences.
* `exists_multi_marchaud_additive_sdi`: pathwise strong solutions of additive-noise Marchaud
  stochastic differential inclusions `dX_t ∈ F(X_t) dt + σ(t) dW_t` without Lipschitz assumptions
  on `F`, via deterministic shifted nonautonomous Marchaud differential inclusion existence.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- A strong solution of the multidimensional nonautonomous stochastic differential inclusion
`dX_t ∈ F(t, ω, X_t) dt + ∑ j G(t, ω, X_t, j) dW_t^j` on `[0, T]` with initial state `X₀`. -/
structure IsMultiSDISolution (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (F : ℝ≥0 → Ω → MultiState d → Set (MultiState d))
    (G : ℝ≥0 → Ω → MultiState d → Fin m → Set (MultiState d))
    (X₀ : Ω → MultiState d) (X : ℝ≥0 → Ω → MultiState d)
    (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T) : Prop where
  /-- `X` is strongly predictable in `ℱ`. -/
  predictable : IsStronglyPredictable ℱ X
  /-- Almost every path of `X` is continuous on `[0, T]`. -/
  continuousOn : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)
  /-- `X` is predictable square-integrable on `(0, T] × Ω`. -/
  memLp : MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T ℱ)
  /-- Drift integrand selects from `F(t, ω, X_t(ω))` a.e. on `(0, T] × Ω`. -/
  drift_mem : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
    WithLp.toLp 2 (fun a : Fin d ↦ ⇑(bZ a) z) ∈ F z.1 z.2 (X z.1 z.2)
  /-- Each diffusion column selects from `G(t, ω, X_t(ω), j)` a.e. on `(0, T] × Ω`. -/
  diff_mem : ∀ j : Fin m, ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
    WithLp.toLp 2 (fun a : Fin d ↦ ⇑(HZ a j) z) ∈ G z.1 z.2 (X z.1 z.2) j
  /-- The integral equation holds simultaneously for all `t ≤ T` a.s. -/
  equation : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = multiItoProcess hW T X₀ bZ HZ t ω

/-- A global `[0, ∞)` strong solution of a multidimensional nonautonomous SDI. -/
structure IsGlobalMultiSDISolution (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : ℝ≥0 → Ω → MultiState d → Set (MultiState d))
    (G : ℝ≥0 → Ω → MultiState d → Fin m → Set (MultiState d))
    (X₀ : Ω → MultiState d) (X : ℝ≥0 → Ω → MultiState d) : Prop where
  /-- On every finite horizon `[0, T]`, `X` is a strong SDI solution. -/
  horizon_solution : ∀ T : ℝ≥0,
    ∃ (bT : Fin d → PredictableL2 μ ℱ T) (HT : Fin d → Fin m → PredictableL2 μ ℱ T),
      IsMultiSDISolution hW T F G X₀ X bT HT
  /-- Almost every path is continuous on `[0, ∞)`. -/
  continuous : ∀ᵐ ω ∂μ, Continuous (fun t ↦ X t ω)

/-- Any multidimensional strong SDE solution whose drift and diffusion lie in `F` and `G` solves
the corresponding multidimensional SDI. -/
theorem IsMultiSDESolution.toSDISolution {hW : IsOrthogonalFilteredBrownian W ℱ μ} {T : ℝ≥0}
    {S : NonautonomousMultiSDEData ℱ μ d m}
    {F : ℝ≥0 → Ω → MultiState d → Set (MultiState d)}
    {G : ℝ≥0 → Ω → MultiState d → Fin m → Set (MultiState d)}
    (hF : ∀ t ω x, S.drift t ω x ∈ F t ω x)
    (hG : ∀ t ω x j, S.diff t ω x j ∈ G t ω x j)
    {X₀ : Ω → MultiState d} {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    IsMultiSDISolution hW T F G X₀ X bZ HZ where
  predictable := hX.predictable
  continuousOn := hcont
  memLp := hX.memLp
  drift_mem := by
    filter_upwards [ae_all_iff.mpr hX.drift_ae] with z hz
    have heq : WithLp.toLp 2 (fun a : Fin d ↦ ⇑(bZ a) z) = S.drift z.1 z.2 (X z.1 z.2) := by
      ext a; exact hz a
    rw [heq]; exact hF z.1 z.2 (X z.1 z.2)
  diff_mem j := by
    filter_upwards [ae_all_iff.mpr fun a ↦ hX.diff_ae a j] with z hz
    have heq : WithLp.toLp 2 (fun a : Fin d ↦ ⇑(HZ a j) z) = S.diff z.1 z.2 (X z.1 z.2) j := by
      ext a; exact hz a
    rw [heq]; exact hG z.1 z.2 (X z.1 z.2) j
  equation := hX.equation

end Definitions

section LipschitzSteinerSDI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Data for a nonautonomous random predictable Hausdorff-Lipschitz compact convex
multidimensional stochastic differential inclusion. -/
structure NonautonomousMultiSDIData (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (d m : ℕ) where
  /-- Drift set-valued correspondence `F(t, ω, x)`. -/
  drift : ℝ≥0 → Ω → MultiState d → Set (MultiState d)
  /-- Diffusion set-valued correspondence `G(t, ω, x, j)`. -/
  diff : ℝ≥0 → Ω → MultiState d → Fin m → Set (MultiState d)
  /-- Spatial Hausdorff-Lipschitz constant for `drift`. -/
  driftLip : ℝ≥0
  /-- Spatial Hausdorff-Lipschitz constant for `diff`. -/
  diffLip : ℝ≥0
  drift_nonempty : ∀ t ω x, (drift t ω x).Nonempty
  drift_compact : ∀ t ω x, IsCompact (drift t ω x)
  drift_convex : ∀ t ω x, Convex ℝ (drift t ω x)
  drift_lipschitz : ∀ t ω x y,
    Metric.hausdorffDist (drift t ω x) (drift t ω y) ≤ (driftLip : ℝ) * dist x y
  diff_nonempty : ∀ t ω x j, (diff t ω x j).Nonempty
  diff_compact : ∀ t ω x j, IsCompact (diff t ω x j)
  diff_convex : ∀ t ω x j, Convex ℝ (diff t ω x j)
  diff_lipschitz : ∀ t ω x y j,
    Metric.hausdorffDist (diff t ω x j) (diff t ω y j) ≤ (diffLip : ℝ) * dist x y
  /-- Strong predictability of the Gaussian Steiner drift selection along predictable processes. -/
  drift_steiner_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X →
    StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ gaussianSteinerPoint (drift z.1 z.2 (X z.1 z.2)))
  /-- Strong predictability of each Steiner diffusion selection along predictable processes. -/
  diff_steiner_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X →
    ∀ j : Fin m, StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ gaussianSteinerPoint (diff z.1 z.2 (X z.1 z.2) j))
  /-- Horizon `L²` integrability of the Steiner drift selection at `x = 0`. -/
  drift_steiner_zero_memLp : ∀ T : ℝ≥0,
    MemLp (fun z : ℝ≥0 × Ω ↦ gaussianSteinerPoint (drift z.1 z.2 0)) 2
      (trimMeasureT (μ := μ) T ℱ)
  /-- Horizon `L²` integrability of each Steiner diffusion selection at `x = 0`. -/
  diff_steiner_zero_memLp : ∀ (T : ℝ≥0) (j : Fin m),
    MemLp (fun z : ℝ≥0 × Ω ↦ gaussianSteinerPoint (diff z.1 z.2 0 j)) 2
      (trimMeasureT (μ := μ) T ℱ)

/-- Assemble the `NonautonomousMultiSDEData` obtained by selecting the Gaussian Steiner point of
each fiber. -/
def NonautonomousMultiSDIData.toSteinerSDEData (S : NonautonomousMultiSDIData ℱ μ d m) :
    NonautonomousMultiSDEData ℱ μ d m where
  drift t ω x := gaussianSteinerPoint (S.drift t ω x)
  diff t ω x j := gaussianSteinerPoint (S.diff t ω x j)
  driftLip := (d : ℝ≥0) * S.driftLip
  diffLip := (d : ℝ≥0) * S.diffLip
  drift_lipschitz t ω := (lipschitzWith_gaussianSteinerSelection (S.drift t ω)
    (S.drift_nonempty t ω) (S.drift_compact t ω) (S.drift_convex t ω)
    (S.drift_lipschitz t ω)).2
  diff_lipschitz t ω j := (lipschitzWith_gaussianSteinerSelection (fun x ↦ S.diff t ω x j)
    (fun x ↦ S.diff_nonempty t ω x j) (fun x ↦ S.diff_compact t ω x j)
    (fun x ↦ S.diff_convex t ω x j) (fun x y ↦ S.diff_lipschitz t ω x y j)).2
  drift_predictable := S.drift_steiner_predictable
  diff_predictable := S.diff_steiner_predictable
  drift_zero_memLp := S.drift_steiner_zero_memLp
  diff_zero_memLp := S.diff_steiner_zero_memLp

/-- **Finite-horizon strong existence for multidimensional Hausdorff-Lipschitz SDIs (`4.22`):**
For any nonautonomous random predictable compact-convex-valued Hausdorff-Lipschitz correspondence
`S : NonautonomousMultiSDIData ℱ μ d m`, any horizon `T ≥ 0`, and any `ℱ₀`-measurable `L²`
initial state `X₀`, there exists a continuous strong solution `(X, bZ, HZ)` on `[0, T]` driven by
any `m`-dimensional orthogonal filtered Brownian system `W`.

Adapted from [aubin1984]: differs from deterministic differential inclusions by constructing
adapted continuous strong solutions of `m`-noise nonautonomous stochastic differential inclusions
on `MultiState d` using the `d`-dimensional Gaussian Steiner Lipschitz selection. -/
@[main_result, cite aubin1984 "Lipschitz inclusions via Steiner selection" (relation := adapted)]
theorem exists_multi_lipschitz_sdi
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDIData ℱ μ d m) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ (X : ℝ≥0 → Ω → MultiState d)
      (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T),
      IsMultiSDISolution hW T S.drift S.diff X₀ X bZ HZ := by
  let S₀ := S.toSteinerSDEData
  obtain ⟨X, bZ, HZ, hX, hcont, -⟩ := existsUnique_multi_nonautonomous_sde hW T S₀ hX₀ hX₀_mem
  refine ⟨X, bZ, HZ, hX.toSDISolution (fun t ω x ↦ ?_) (fun t ω x j ↦ ?_) hcont⟩
  · change gaussianSteinerPoint (S.drift t ω x) ∈ S.drift t ω x
    exact gaussianSteinerPoint_mem (S.drift_nonempty t ω x) (S.drift_compact t ω x)
      (S.drift_convex t ω x)
  · change gaussianSteinerPoint (S.diff t ω x j) ∈ S.diff t ω x j
    exact gaussianSteinerPoint_mem (S.diff_nonempty t ω x j) (S.diff_compact t ω x j)
      (S.diff_convex t ω x j)

/-- **Global `[0, ∞)` strong existence for multidimensional Hausdorff-Lipschitz SDIs (`4.22`):**
Gluing the Gaussian Steiner SDE solutions across horizons produces a single continuous predictable
strong solution on all of `[0, ∞)` from any `ℱ₀`-measurable `L²` initial state `X₀`.

Adapted from [kisielewicz2013]: differs from local finite-horizon inclusion existence by
constructing a single global `[0, ∞)` strong solution for `d`-dimensional `m`-noise nonautonomous
Lipschitz stochastic differential inclusions. -/
@[main_result, cite kisielewicz2013 "Global strong solutions of Lipschitz SDIs"
  (relation := adapted)]
theorem exists_global_multi_lipschitz_sdi
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDIData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ X : ℝ≥0 → Ω → MultiState d,
      IsGlobalMultiSDISolution hW S.drift S.diff X₀ X := by
  let S₀ := S.toSteinerSDEData
  obtain ⟨X, hX, -⟩ := existsUnique_global_multi_nonautonomous_sde hW S₀ hX₀ hX₀_mem
  refine ⟨X, fun T ↦ ?_, hX.continuous⟩
  obtain ⟨bT, HT, hXT⟩ := hX.horizon_solution T
  have hcontT : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) :=
    hX.continuous.mono fun ω hω ↦ hω.continuousOn
  refine ⟨bT, HT, hXT.toSDISolution (fun t ω x ↦ ?_) (fun t ω x j ↦ ?_) hcontT⟩
  · change gaussianSteinerPoint (S.drift t ω x) ∈ S.drift t ω x
    exact gaussianSteinerPoint_mem (S.drift_nonempty t ω x) (S.drift_compact t ω x)
      (S.drift_convex t ω x)
  · change gaussianSteinerPoint (S.diff t ω x j) ∈ S.diff t ω x j
    exact gaussianSteinerPoint_mem (S.diff_nonempty t ω x j) (S.diff_compact t ω x j)
      (S.diff_convex t ω x j)

end LipschitzSteinerSDI

section FilippovControlSelection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- **Multidimensional Filippov predictable control selection (`4.22`):**
Given a compact metrizable action set `U_set ⊆ U` and jointly continuous controlled drift and
diffusion maps `b : ℝ≥0 → MultiState d → U → MultiState d` and
`σ : ℝ≥0 → MultiState d → U → Fin m → MultiState d`, any predictable pair `(bZ, HZ)` lying a.e.
in the joint control image `{(b(t, X_t, a), σ(t, X_t, a)) : a ∈ U_set}` is realized by a
strongly `ℱ.predictable`-measurable control process `u : ℝ≥0 × Ω → U` taking values in `U_set`.

Adapted from [aubin1984]: differs from deterministic Filippov selection by producing an
`ℱ.predictable`-measurable control realizing both a `d`-dimensional drift and all `m` diffusion
columns simultaneously almost everywhere on `(0, T] × Ω`. -/
@[main_result, cite aubin1984 "Filippov implicit measurable selection" (relation := adapted)]
theorem exists_predictable_control_of_multi_sdi {U : Type*} [TopologicalSpace U]
    [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    (T : ℝ≥0) (U_set : Set U) (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (b : ℝ≥0 → MultiState d → U → MultiState d)
    (σ : ℝ≥0 → MultiState d → U → Fin m → MultiState d)
    (hb_cont : Continuous (fun p : (ℝ≥0 × MultiState d) × U ↦ b p.1.1 p.1.2 p.2))
    (hσ_cont : ∀ j : Fin m, Continuous (fun p : (ℝ≥0 × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j))
    (X : ℝ≥0 → Ω → MultiState d) (hX_pred : IsStronglyPredictable ℱ X)
    (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (h_pair : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
      ∃ a ∈ U_set,
        WithLp.toLp 2 (fun i : Fin d ↦ ⇑(bZ i) z) = b z.1 (X z.1 z.2) a ∧
        ∀ j : Fin m, WithLp.toLp 2 (fun i : Fin d ↦ ⇑(HZ i j) z) = σ z.1 (X z.1 z.2) a j) :
    ∃ u : ℝ≥0 → Ω → U,
      Measurable[ℱ.predictable] (Function.uncurry u) ∧
      (∀ t ω, u t ω ∈ U_set) ∧
      (∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
        WithLp.toLp 2 (fun i : Fin d ↦ ⇑(bZ i) z) = b z.1 (X z.1 z.2) (u z.1 z.2) ∧
        ∀ j : Fin m,
          WithLp.toLp 2 (fun i : Fin d ↦ ⇑(HZ i j) z) = σ z.1 (X z.1 z.2) (u z.1 z.2) j) := by
  let P := ℝ≥0 × MultiState d × MultiState d × (Fin m → MultiState d)
  let M₀ : P → Set U := fun p ↦
    {a ∈ U_set | p.2.2.1 = b p.1 p.2.1 a ∧ ∀ j : Fin m, p.2.2.2 j = σ p.1 p.2.1 a j}
  have hM₀_graph : IsClosed {q : P × U | q.2 ∈ M₀ q.1} := by
    have h1 : IsClosed {q : P × U | q.2 ∈ U_set} := hUc.isClosed.preimage continuous_snd
    have h2 : IsClosed {q : P × U | q.1.2.2.1 = b q.1.1 q.1.2.1 q.2} :=
      isClosed_eq
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
        (hb_cont.comp ((continuous_fst.comp continuous_fst |>.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
    have h3 : IsClosed {q : P × U | ∀ j : Fin m, q.1.2.2.2 j = σ q.1.1 q.1.2.1 q.2 j} := by
      have heq : {q : P × U | ∀ j : Fin m, q.1.2.2.2 j = σ q.1.1 q.1.2.1 q.2 j} =
          ⋂ j : Fin m, {q : P × U | q.1.2.2.2 j = σ q.1.1 q.1.2.1 q.2 j} := by
        ext q; simp
      rw [heq]
      refine isClosed_iInter fun j ↦ isClosed_eq
        ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp continuous_fst))))
        ((hσ_cont j).comp ((continuous_fst.comp continuous_fst |>.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
    convert (h1.inter h2).inter h3 using 1
    ext q; simp only [M₀, mem_ofPred_eq, mem_inter_iff]; tauto
  have hK : ∀ {K : Set U}, IsCompact K → IsClosed {p : P | (M₀ p ∩ K).Nonempty} := by
    intro K hKc
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have hcl : IsClosed {q : P × K | (q.2 : U) ∈ M₀ q.1} :=
      hM₀_graph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ hcl using 1
    ext p
    simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right,
      Subtype.exists, exists_prop, Set.Nonempty, mem_inter_iff]
    exact ⟨fun ⟨a, haM, haK⟩ ↦ ⟨a, haK, haM⟩, fun ⟨a, haK, haM⟩ ↦ ⟨a, haM, haK⟩⟩
  have hne_closed : IsClosed {p : P | (M₀ p).Nonempty} := by
    have heq : {p : P | (M₀ p).Nonempty} = {p : P | (M₀ p ∩ U_set).Nonempty} := by
      ext p; simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha, ha.1⟩, fun ⟨a, ha, _⟩ ↦ ⟨a, ha⟩⟩
    rw [heq]; exact hK hUc
  classical
  let M : P → Set U := fun p ↦ if (M₀ p).Nonempty then M₀ p else U_set
  have hMc : ∀ p : P, IsClosed (M p) := fun p ↦ by
    dsimp only [M]
    split_ifs
    · exact hM₀_graph.preimage (continuous_const.prodMk continuous_id)
    · exact hUc.isClosed
  have hMne : ∀ p : P, (M p).Nonempty := fun p ↦ by
    dsimp only [M]
    by_cases hp : (M₀ p).Nonempty
    · rwa [ite_eq_left hp]
    · rwa [ite_eq_right hp]
  have hMEff : Correspondence.IsEffrosMeasurable M := by
    have h0Eff : ∀ V : Set U, IsOpen V → MeasurableSet {p : P | (M₀ p ∩ V).Nonempty} := by
      intro V hV
      let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric U
      obtain ⟨C, hCc, -, hCV, -⟩ := hV.exists_iUnion_isClosed
      have hKU : {p : P | (M₀ p ∩ V).Nonempty} =
          ⋃ n, {p : P | (M₀ p ∩ (C n ∩ U_set)).Nonempty} := by
        ext p
        simp only [mem_ofPred_eq, mem_iUnion, Set.Nonempty, mem_inter_iff]
        rw [← hCV]; simp only [mem_iUnion]
        exact ⟨fun ⟨a, haM, i, haC⟩ ↦ ⟨i, a, haM, haC, haM.1⟩,
          fun ⟨i, a, haM, haC, _⟩ ↦ ⟨a, haM, i, haC⟩⟩
      rw [hKU]
      exact MeasurableSet.iUnion fun n ↦ (hK (hUc.inter_left (hCc n))).measurableSet
    intro V hV
    have heq : {p : P | (M p ∩ V).Nonempty} =
        ({p : P | (M₀ p).Nonempty} ∩ {p : P | (M₀ p ∩ V).Nonempty}) ∪
        ({p : P | (M₀ p).Nonempty}ᶜ ∩ {p : P | (U_set ∩ V).Nonempty}) := by
      ext p; dsimp only [M]
      by_cases hp : (M₀ p).Nonempty <;> simp [hp]
    rw [heq]
    exact (hne_closed.measurableSet.inter (h0Eff V hV)).union
      (hne_closed.measurableSet.compl.inter
        (Correspondence.isEffrosMeasurable_const (Z := P) U_set V hV))
  obtain ⟨sel, hsel_meas, hsel_mem⟩ := Correspondence.exists_measurable_forall_mem hMc hMne hMEff
  let φ : ℝ≥0 × Ω → P := fun z ↦
    (z.1, X z.1 z.2, WithLp.toLp 2 (fun i ↦ ⇑(bZ i) z),
      fun j ↦ WithLp.toLp 2 (fun i ↦ ⇑(HZ i j) z))
  let u : ℝ≥0 → Ω → U := fun t ω ↦ sel (φ (t, ω))
  refine ⟨u, ?_, ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have ht_m : Measurable (fun z : ℝ≥0 × Ω ↦ z.1) := by
      have hreal : Measurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
        (continuous_fst_stronglyPredictable ℱ).measurable
      have heq : (fun z : ℝ≥0 × Ω ↦ z.1) = fun z ↦ (z.1 : ℝ).toNNReal := by
        ext z; simp
      rw [heq]
      exact continuous_real_toNNReal.measurable.comp hreal
    have hX_m : Measurable (Function.uncurry X) := hX_pred.measurable
    have htoLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → MultiState d) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous).measurable
    have hb_m : Measurable (fun z : ℝ≥0 × Ω ↦ WithLp.toLp 2 (fun i ↦ ⇑(bZ i) z)) :=
      htoLp.comp (Measurable.of_eval fun i ↦ (Lp.stronglyMeasurable (bZ i)).measurable)
    have hH_m : Measurable (fun z : ℝ≥0 × Ω ↦ fun j : Fin m ↦
        WithLp.toLp 2 (fun i ↦ ⇑(HZ i j) z)) :=
      Measurable.of_eval fun j ↦
        htoLp.comp (Measurable.of_eval fun i ↦ (Lp.stronglyMeasurable (HZ i j)).measurable)
    exact hsel_meas.comp (ht_m.prodMk (hX_m.prodMk (hb_m.prodMk hH_m)))
  · intro t ω
    have hm := hsel_mem (φ (t, ω))
    dsimp only [M] at hm
    by_cases hp : (M₀ (φ (t, ω))).Nonempty
    · rw [ite_eq_left hp] at hm; exact hm.1
    · rw [ite_eq_right hp] at hm; exact hm
  · filter_upwards [h_pair] with z hz
    obtain ⟨a, haU, hba, hσa⟩ := hz
    have hne_z : (M₀ (φ z)).Nonempty := ⟨a, haU, hba, hσa⟩
    have hm := hsel_mem (φ z)
    dsimp only [M] at hm
    rw [ite_eq_left hne_z] at hm
    exact hm.2

end FilippovControlSelection

section MarchaudAndEuler

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Kuratowski–Ryll-Nardzewski Borel linear-growth selection on `MultiState d`. -/
theorem exists_multi_measurable_selection_of_isClosed_graph
    {F : MultiState d → Set (MultiState d)}
    (hne : ∀ x, (F x).Nonempty)
    (hgraph : IsClosed {q : MultiState d × MultiState d | q.2 ∈ F q.1})
    {C : ℝ} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ C * (1 + ‖x‖)) :
    ∃ f : MultiState d → MultiState d,
      Measurable f ∧ (∀ x, f x ∈ F x) ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) := by
  have hclosed (x : MultiState d) : IsClosed (F x) :=
    hgraph.preimage (continuous_const.prodMk continuous_id)
  have hEff : Correspondence.IsEffrosMeasurable F :=
    isEffrosMeasurable_of_isClosed_graph hgraph
  obtain ⟨f, hf_meas, hf_mem⟩ := Correspondence.exists_measurable_forall_mem hclosed hne hEff
  exact ⟨f, hf_meas, hf_mem, fun x ↦ hbound x (f x) (hf_mem x)⟩

/-- **Adapted multidimensional Euler–Maruyama approximations for general closed-graph
Marchaud SDIs (`4.22`):** without any Lipschitz hypothesis on `F` or `G`,
Kuratowski–Ryll-Nardzewski extracts Borel measurable linear-growth selections `(b, σ)` and
`multiEulerState` generates adapted square-integrable inclusion approximations with a
step-independent uniform `L²` moment bound on `[0, T]`.

Adapted from [kisielewicz2013]: differs from Lipschitz strong SDI existence by handling arbitrary
closed-graph linear-growth correspondences on `MultiState d` driven by `m`-dimensional Brownian
noise without Lipschitz continuity. -/
@[main_result, cite kisielewicz2013 "Euler-Maruyama approximations for Marchaud SDIs"
  (relation := adapted)]
theorem exists_multi_marchaud_euler_sdi
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (F : MultiState d → Set (MultiState d))
    (G : Fin m → MultiState d → Set (MultiState d))
    (hFne : ∀ x, (F x).Nonempty)
    (hFgraph : IsClosed {q : MultiState d × MultiState d | q.2 ∈ F q.1})
    (hGne : ∀ j x, (G j x).Nonempty)
    (hGgraph : ∀ j, IsClosed {q : MultiState d × MultiState d | q.2 ∈ G j q.1})
    {C : ℝ}
    (hFbound : ∀ x v, v ∈ F x → ‖v‖ ≤ C * (1 + ‖x‖))
    (hGbound : ∀ j x v, v ∈ G j x → ‖v‖ ≤ C * (1 + ‖x‖))
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d),
      Measurable b ∧ (∀ j, Measurable (fun x ↦ σ x j)) ∧
      (∀ x, b x ∈ F x) ∧ (∀ x j, σ x j ∈ G j x) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ≥0) (k : ℕ), multiEulerTime h k ≤ T →
        StronglyMeasurable[ℱ (multiEulerTime h k)]
          (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k) ∧
        MemLp (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k) 2 μ ∧
        ∫ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k ω‖ ^ 2 ∂μ ≤ M := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨v, hv⟩ := hFne 0
    have h0 := hFbound 0 v hv
    simp only [norm_zero, add_zero, mul_one] at h0
    exact (norm_nonneg v).trans h0
  obtain ⟨b, hb_meas, hb_mem, hb_bd⟩ :=
    exists_multi_measurable_selection_of_isClosed_graph hFne hFgraph hFbound
  have hGsel : ∀ j : Fin m, ∃ g : MultiState d → MultiState d,
      Measurable g ∧ (∀ x, g x ∈ G j x) ∧ ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) := fun j ↦
    exists_multi_measurable_selection_of_isClosed_graph (hGne j) (hGgraph j) (hGbound j)
  choose σ_col hσ_meas hσ_mem hσ_bd using hGsel
  let σ : MultiState d → Fin m → MultiState d := fun x j ↦ σ_col j x
  let A : ℝ := 2 * C ^ 2 * (1 + (T : ℝ) + (m : ℝ) ^ 2)
  let B : ℝ := 1 + A
  let M₀ : ℝ := ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ
  let M : ℝ := (M₀ + (T : ℝ) * A) * Real.exp (B * (T : ℝ))
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Real.exp_pos _).le
  refine ⟨b, σ, hb_meas, hσ_meas, hb_mem, fun x j ↦ hσ_mem j x, M, hM_nn, ?_⟩
  have hstep : ∀ (h : ℝ≥0) (k : ℕ), multiEulerTime h k ≤ T →
      StronglyMeasurable[ℱ (multiEulerTime h k)]
        (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k) ∧
      MemLp (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k) 2 μ ∧
      ∫ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k ω‖ ^ 2 ∂μ ≤
        (M₀ + (multiEulerTime h k : ℝ) * A) * Real.exp (B * (multiEulerTime h k : ℝ)) := by
    intro h k
    induction k with
    | zero =>
      intro _
      refine ⟨by rw [multiEulerTime_zero]; exact hX₀, hX₀_mem, ?_⟩
      simp [multiEulerState, multiEulerTime_zero, M₀]
    | succ k ih =>
      intro hk1T
      have hkk1 : multiEulerTime h k ≤ multiEulerTime h (k + 1) :=
        multiEulerTime_mono h (Nat.le_succ k)
      have hkT : multiEulerTime h k ≤ T := hkk1.trans hk1T
      obtain ⟨hk_sm, hk_mem, hk_bnd⟩ := ih hkT
      let tk := multiEulerTime h k
      let tk1 := multiEulerTime h (k + 1)
      let Xk := multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k
      have hb_sm : StronglyMeasurable[ℱ tk] (fun ω ↦ b (Xk ω)) :=
        hb_meas.stronglyMeasurable.comp_measurable hk_sm.measurable
      have hσ_sm : ∀ j : Fin m, StronglyMeasurable[ℱ tk] (fun ω ↦ σ (Xk ω) j) := fun j ↦
        (hσ_meas j).stronglyMeasurable.comp_measurable hk_sm.measurable
      have hlin_mem : ∀ {f : Ω → MultiState d}, StronglyMeasurable[ℱ tk] f →
          (∀ ω, ‖f ω‖ ≤ C * (1 + ‖Xk ω‖)) → MemLp f 2 μ := fun {f} hf hbd ↦
        ((memLp_const (C : ℝ)).add (hk_mem.norm.const_mul C)).mono'
          (hf.mono (ℱ.le tk)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            change ‖f ω‖ ≤ C + C * ‖Xk ω‖
            linarith [hbd ω])
      have hb_memLp : MemLp (fun ω ↦ b (Xk ω)) 2 μ := hlin_mem hb_sm fun ω ↦ hb_bd (Xk ω)
      have hσ_memLp : ∀ j : Fin m, MemLp (fun ω ↦ σ (Xk ω) j) 2 μ := fun j ↦
        hlin_mem (hσ_sm j) fun ω ↦ hσ_bd j (Xk ω)
      let ΔW : Fin m → Ω → ℝ := fun j ω ↦ W j tk1 ω - W j tk ω
      have hΔW_mem4 : ∀ j : Fin m, MemLp (ΔW j) 4 μ := fun j ↦
        hW.increment_memLp_four j hkk1
      have hΔW_mem2 : ∀ j : Fin m, MemLp (ΔW j) 2 μ := fun j ↦
        (hΔW_mem4 j).mono_exponent (by norm_num)
      have hterm_sm : ∀ j : Fin m, StronglyMeasurable[ℱ tk1] (fun ω ↦ ΔW j ω • σ (Xk ω) j) :=
        fun j ↦ (((hW.brownian j).stronglyAdapted tk1).sub
          (((hW.brownian j).stronglyAdapted tk).mono (ℱ.mono hkk1))).smul
          ((hσ_sm j).mono (ℱ.mono hkk1))
      have hterm_mem : ∀ j : Fin m, MemLp (fun ω ↦ ΔW j ω • σ (Xk ω) j) 2 μ := by
        intro j
        have h_ind_fn : IndepFun (ΔW j) (fun ω ↦ σ (Xk ω) j) μ :=
          indep_of_indep_of_le_right ((hW.brownian j).indep tk tk1 hkk1)
            (hσ_sm j).measurable.comap_le
        have hsq_eq : ∀ᵐ ω ∂μ, ‖ΔW j ω • σ (Xk ω) j‖ ^ 2 = (ΔW j ω) ^ 2 * ‖σ (Xk ω) j‖ ^ 2 :=
          ae_of_all _ fun ω ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have h_int : Integrable (fun ω ↦ (ΔW j ω) ^ 2 * ‖σ (Xk ω) j‖ ^ 2) μ := by
          have hind_sq : IndepFun (fun ω ↦ (ΔW j ω) ^ 2) (fun ω ↦ ‖σ (Xk ω) j‖ ^ 2) μ :=
            h_ind_fn.comp (continuous_pow 2).measurable (continuous_norm.pow 2).measurable
          exact IndepFun.integrable_mul hind_sq
            (hΔW_mem2 j).integrable_sq (hσ_memLp j).norm.integrable_sq
        exact (memLp_two_iff_integrable_sq_norm
          ((hterm_sm j).mono (ℱ.le tk1)).aestronglyMeasurable).mpr (h_int.congr (hsq_eq.mono
            fun _ h ↦ h.symm))
      have hXk1_sm : StronglyMeasurable[ℱ tk1]
          (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ (k + 1)) := by
        let : MeasurableSpace Ω := ℱ tk1
        exact ((hk_sm.mono (ℱ.mono hkk1)).add ((hb_sm.mono (ℱ.mono hkk1)).const_smul (h : ℝ))).add
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hterm_sm j)
      have hXk1_mem : MemLp (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ (k + 1)) 2 μ :=
        (hk_mem.add (hb_memLp.const_smul (h : ℝ))).add
          (memLp_finsetSum Finset.univ fun j _ ↦ hterm_mem j)
      -- Expand `𝔼‖Xk1‖² = 𝔼‖Xk + h b(Xk)‖² + 𝔼‖∑ ΔW_j σ_j(Xk)‖²` by martingale orthogonality.
      let D : Ω → MultiState d := fun ω ↦ Xk ω + (h : ℝ) • b (Xk ω)
      let N : Ω → MultiState d := fun ω ↦ ∑ j : Fin m, ΔW j ω • σ (Xk ω) j
      have hD_sm : StronglyMeasurable[ℱ tk] D := hk_sm.add (hb_sm.const_smul (h : ℝ))
      have hD_mem : MemLp D 2 μ := hk_mem.add (hb_memLp.const_smul (h : ℝ))
      have hN_mem : MemLp N 2 μ := memLp_finsetSum Finset.univ fun j _ ↦ hterm_mem j
      have h_cross_int : ∀ j : Fin m, Integrable (fun ω ↦ ⟪D ω, ΔW j ω • σ (Xk ω) j⟫) μ :=
        fun j ↦ (hD_mem.norm.integrable_mul (hterm_mem j).norm).mono'
          ((hD_mem.aestronglyMeasurable.inner (hterm_mem j).aestronglyMeasurable))
          (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
      have h_cross_zero : ∀ j : Fin m, ∫ ω, ⟪D ω, ΔW j ω • σ (Xk ω) j⟫ ∂μ = 0 := fun j ↦ by
        have h_eq : (fun ω ↦ ⟪D ω, ΔW j ω • σ (Xk ω) j⟫) =
            fun ω ↦ ⟪D ω, σ (Xk ω) j⟫ * ΔW j ω := by
          ext ω; rw [inner_smul_right, mul_comm]
        rw [h_eq]
        have hf_sm : StronglyMeasurable[ℱ tk] (fun ω ↦ ⟪D ω, σ (Xk ω) j⟫) :=
          hD_sm.inner (hσ_sm j)
        have hf_int : Integrable (fun ω ↦ ⟪D ω, σ (Xk ω) j⟫) μ :=
          (hD_mem.norm.integrable_mul (hσ_memLp j).norm).mono'
            (hD_mem.aestronglyMeasurable.inner (hσ_memLp j).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
        have hΔW_int : Integrable (ΔW j) μ := (hΔW_mem2 j).integrable one_le_two
        have hind : IndepFun (fun ω ↦ ⟪D ω, σ (Xk ω) j⟫) (ΔW j) μ :=
          indep_of_indep_of_le_left ((hW.brownian j).indep tk tk1 hkk1).symm
            hf_sm.measurable.comap_le
        have hmean0 : ∫ ω, ΔW j ω ∂μ = 0 := by
          have hl := MathFin.hasLaw_increment (hW.brownian j).toIsPreBrownianReal hkk1
          rw [hl.integral_eq, integral_id_gaussianReal]
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind
          hf_int.aestronglyMeasurable hΔW_int.aestronglyMeasurable,
          hmean0, mul_zero]
      have h_diag : ∀ j : Fin m, ∫ ω, ‖ΔW j ω • σ (Xk ω) j‖ ^ 2 ∂μ =
          (h : ℝ) * ∫ ω, ‖σ (Xk ω) j‖ ^ 2 ∂μ := fun j ↦ by
        have h_eq : (fun ω ↦ ‖ΔW j ω • σ (Xk ω) j‖ ^ 2) =
            fun ω ↦ (ΔW j ω) ^ 2 * ‖σ (Xk ω) j‖ ^ 2 := by
          ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [h_eq]
        have hind : IndepFun (fun ω ↦ (ΔW j ω) ^ 2) (fun ω ↦ ‖σ (Xk ω) j‖ ^ 2) μ := by
          have hbase : IndepFun (ΔW j) (fun ω ↦ σ (Xk ω) j) μ :=
            indep_of_indep_of_le_right ((hW.brownian j).indep tk tk1 hkk1)
              (hσ_sm j).measurable.comap_le
          exact hbase.comp (φ := fun x : ℝ ↦ x ^ 2) (ψ := fun y : MultiState d ↦ ‖y‖ ^ 2)
            (continuous_pow 2).measurable (continuous_norm.pow 2).measurable
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind
          (hΔW_mem2 j).integrable_sq.aestronglyMeasurable
          (hσ_memLp j).norm.integrable_sq.aestronglyMeasurable]
        have hl := MathFin.hasLaw_increment (hW.brownian j).toIsPreBrownianReal hkk1
        have hvar : ∫ ω, (ΔW j ω) ^ 2 ∂μ = (h : ℝ) := by
          have hv := variance_id_gaussianReal (μ := 0) (v := tk1 - tk)
          have hm : ∫ x : ℝ, id x ∂(gaussianReal 0 (tk1 - tk)) = 0 := by
            simp [integral_id_gaussianReal]
          rw [variance_eq_integral aemeasurable_id, hm] at hv
          have hlaw_int : ∫ ω, (ΔW j ω) ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (tk1 - tk)) := by
            have := integral_map (μ := μ) (φ := ΔW j) hl.aemeasurable
              (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
            rw [hl.map_eq] at this
            exact this.symm
          rw [hlaw_int]
          have hsub : ((tk1 - tk : ℝ≥0) : ℝ) = (h : ℝ) := by
            rw [NNReal.coe_sub hkk1]; exact multiEulerTime_succ_sub h k
          simpa [hsub] using hv
        rw [hvar]
      have h_N_sq : ∫ ω, ‖N ω‖ ^ 2 ∂μ ≤
          (m : ℝ) * (h : ℝ) * ∑ j : Fin m, ∫ ω, ‖σ (Xk ω) j‖ ^ 2 ∂μ := by
        have h_pt : ∀ ω, ‖N ω‖ ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, ‖ΔW j ω • σ (Xk ω) j‖ ^ 2 := fun ω ↦ by
          have htri : ‖N ω‖ ≤ ∑ j : Fin m, ‖ΔW j ω • σ (Xk ω) j‖ := norm_sum_le _ _
          have hcs : (∑ j : Fin m, ‖ΔW j ω • σ (Xk ω) j‖) ^ 2 ≤
              (m : ℝ) * ∑ j : Fin m, ‖ΔW j ω • σ (Xk ω) j‖ ^ 2 := by
            let a : Fin m → ℝ := fun j ↦ ‖ΔW j ω • σ (Xk ω) j‖
            have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have hexp : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
                2 * (m : ℝ) * (∑ i : Fin m, a i ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
              have h1 : ∀ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
                  (m : ℝ) * a i ^ 2 - 2 * a i * (∑ j : Fin m, a j) + ∑ j : Fin m, a j ^ 2 := by
                intro i
                calc ∑ j : Fin m, (a i - a j) ^ 2
                    = ∑ j : Fin m, (a i ^ 2 - 2 * a i * a j + a j ^ 2) := by
                        refine Finset.sum_congr rfl fun j _ ↦ by ring
                  _ = (∑ _j : Fin m, a i ^ 2) - (∑ j : Fin m, 2 * a i * a j) +
                        ∑ j : Fin m, a j ^ 2 := by
                        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  _ = (m : ℝ) * a i ^ 2 - 2 * a i * (∑ j : Fin m, a j) + ∑ j : Fin m, a j ^ 2 := by
                        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              rw [← Finset.mul_sum]
              ring
            linarith
          have htri_sq : ‖N ω‖ ^ 2 ≤ (∑ j : Fin m, ‖ΔW j ω • σ (Xk ω) j‖) ^ 2 := by
            nlinarith [htri, norm_nonneg (N ω),
              Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m)))
                fun j _ ↦ norm_nonneg (ΔW j ω • σ (Xk ω) j)]
          exact htri_sq.trans hcs
        calc ∫ ω, ‖N ω‖ ^ 2 ∂μ
            ≤ ∫ ω, (m : ℝ) * ∑ j : Fin m, ‖ΔW j ω • σ (Xk ω) j‖ ^ 2 ∂μ :=
              integral_mono hN_mem.norm.integrable_sq
                ((integrable_finsetSum Finset.univ fun j _ ↦
                  (hterm_mem j).norm.integrable_sq).const_mul _) h_pt
          _ = (m : ℝ) * ∑ j : Fin m, ∫ ω, ‖ΔW j ω • σ (Xk ω) j‖ ^ 2 ∂μ := by
              rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
                (hterm_mem j).norm.integrable_sq]
          _ = (m : ℝ) * ((h : ℝ) * ∑ j : Fin m, ∫ ω, ‖σ (Xk ω) j‖ ^ 2 ∂μ) := by
              simp_rw [h_diag]; rw [← Finset.mul_sum]
          _ = _ := by ring
      have h_D_sq : ∫ ω, ‖D ω‖ ^ 2 ∂μ ≤
          (1 + (h : ℝ)) * (∫ ω, ‖Xk ω‖ ^ 2 ∂μ) +
            ((h : ℝ) + (h : ℝ) ^ 2) * ∫ ω, ‖b (Xk ω)‖ ^ 2 ∂μ := by
        have h_pt : ∀ ω, ‖D ω‖ ^ 2 ≤
            (1 + (h : ℝ)) * ‖Xk ω‖ ^ 2 + ((h : ℝ) + (h : ℝ) ^ 2) * ‖b (Xk ω)‖ ^ 2 := fun ω ↦ by
          have h1 := norm_add_sq_real (Xk ω) ((h : ℝ) • b (Xk ω))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.coe_nonneg, mul_pow,
            inner_smul_right] at h1
          have hcs : 2 * ((h : ℝ) * ⟪Xk ω, b (Xk ω)⟫) ≤
              (h : ℝ) * (‖Xk ω‖ ^ 2 + ‖b (Xk ω)‖ ^ 2) := by
            have := abs_real_inner_le_norm (Xk ω) (b (Xk ω))
            nlinarith [sq_nonneg (‖Xk ω‖ - ‖b (Xk ω)‖), h.coe_nonneg, le_abs_self ⟪Xk ω, b (Xk ω)⟫]
          linarith
        calc ∫ ω, ‖D ω‖ ^ 2 ∂μ
            ≤ ∫ ω, ((1 + (h : ℝ)) * ‖Xk ω‖ ^ 2 +
                ((h : ℝ) + (h : ℝ) ^ 2) * ‖b (Xk ω)‖ ^ 2) ∂μ :=
              integral_mono hD_mem.norm.integrable_sq
                ((hk_mem.norm.integrable_sq.const_mul _).add
                  (hb_memLp.norm.integrable_sq.const_mul _)) h_pt
          _ = _ := by
              rw [integral_add (hk_mem.norm.integrable_sq.const_mul _)
                (hb_memLp.norm.integrable_sq.const_mul _),
                integral_const_mul, integral_const_mul]
      have h_lin_sq : ∀ {f : Ω → MultiState d}, MemLp f 2 μ →
          (∀ ω, ‖f ω‖ ≤ C * (1 + ‖Xk ω‖)) →
          ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ 2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ) := fun {f} hf hbd ↦ by
        have h_pt : ∀ ω, ‖f ω‖ ^ 2 ≤ 2 * C ^ 2 * (1 + ‖Xk ω‖ ^ 2) := fun ω ↦ by
          have hsq : ‖f ω‖ ^ 2 ≤ (C * (1 + ‖Xk ω‖)) ^ 2 := by
            nlinarith [hbd ω, norm_nonneg (f ω), hC_nn, norm_nonneg (Xk ω)]
          nlinarith [hsq, sq_nonneg (1 - ‖Xk ω‖), sq_nonneg C]
        calc ∫ ω, ‖f ω‖ ^ 2 ∂μ
            ≤ ∫ ω, 2 * C ^ 2 * (1 + ‖Xk ω‖ ^ 2) ∂μ :=
              integral_mono hf.norm.integrable_sq
                (((integrable_const (1 : ℝ)).add hk_mem.norm.integrable_sq).const_mul _) h_pt
          _ = 2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ) := by
              rw [integral_const_mul,
                integral_add (integrable_const (1 : ℝ)) hk_mem.norm.integrable_sq,
                integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
                ENNReal.toReal_one]
      have h_Xk1_sq : ∫ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ (k + 1) ω‖ ^ 2 ∂μ =
          (∫ ω, ‖D ω‖ ^ 2 ∂μ) + ∫ ω, ‖N ω‖ ^ 2 ∂μ := by
        have h_id : ∀ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ (k + 1) ω‖ ^ 2 =
            ‖D ω‖ ^ 2 + ‖N ω‖ ^ 2 + 2 * ∑ j : Fin m, ⟪D ω, ΔW j ω • σ (Xk ω) j⟫ := fun ω ↦ by
          have hadd := norm_add_sq_real (D ω) (N ω)
          rw [show ⟪D ω, N ω⟫ = ∑ j : Fin m, ⟪D ω, ΔW j ω • σ (Xk ω) j⟫
            from inner_sum _ _ _] at hadd
          change ‖D ω + N ω‖ ^ 2 = _
          linarith
        have hDN_int : Integrable (fun ω ↦ ‖D ω‖ ^ 2 + ‖N ω‖ ^ 2) μ :=
          hD_mem.norm.integrable_sq.add hN_mem.norm.integrable_sq
        have hcross_sum_int : Integrable (fun ω ↦ 2 * ∑ j : Fin m, ⟪D ω, ΔW j ω • σ (Xk ω) j⟫) μ :=
          (integrable_finsetSum Finset.univ fun j _ ↦ h_cross_int j).const_mul 2
        rw [integral_congr_ae (ae_of_all _ h_id),
          integral_add hDN_int hcross_sum_int,
          integral_add hD_mem.norm.integrable_sq hN_mem.norm.integrable_sq,
          integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ h_cross_int j]
        simp [h_cross_zero]
      have h_hT : (h : ℝ) ≤ (T : ℝ) := by
        have h1 : (h : ℝ) = (tk1 : ℝ) - (tk : ℝ) := (multiEulerTime_succ_sub h k).symm
        have h2 : (tk1 : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hk1T
        linarith [tk.coe_nonneg]
      have h_rec : ∫ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ (k + 1) ω‖ ^ 2 ∂μ ≤
          (1 + (h : ℝ) * B) * (∫ ω, ‖Xk ω‖ ^ 2 ∂μ) + (h : ℝ) * A := by
        have hb_i := h_lin_sq hb_memLp fun ω ↦ hb_bd (Xk ω)
        have hσ_i : ∑ j : Fin m, ∫ ω, ‖σ (Xk ω) j‖ ^ 2 ∂μ ≤
            (m : ℝ) * (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) := by
          calc ∑ j : Fin m, ∫ ω, ‖σ (Xk ω) j‖ ^ 2 ∂μ
              ≤ ∑ _j : Fin m, (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) :=
                Finset.sum_le_sum fun j _ ↦ h_lin_sq (hσ_memLp j) fun ω ↦ hσ_bd j (Xk ω)
            _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hh_sq : (h : ℝ) ^ 2 ≤ (h : ℝ) * (T : ℝ) := by nlinarith [h.coe_nonneg]
        have h_u_nn : 0 ≤ ∫ ω, ‖Xk ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        have h_b_term : ((h : ℝ) + (h : ℝ) ^ 2) * ∫ ω, ‖b (Xk ω)‖ ^ 2 ∂μ ≤
            (h : ℝ) * (1 + (T : ℝ)) * (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) := by
          have h1 : (h : ℝ) + (h : ℝ) ^ 2 ≤ (h : ℝ) * (1 + (T : ℝ)) := by linarith
          exact mul_le_mul h1 hb_i (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        have h_σ_term : (m : ℝ) * (h : ℝ) * ∑ j : Fin m, ∫ ω, ‖σ (Xk ω) j‖ ^ 2 ∂μ ≤
            (h : ℝ) * (m : ℝ) ^ 2 * (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) := by
          have := mul_le_mul_of_nonneg_left hσ_i (mul_nonneg (Nat.cast_nonneg m) h.coe_nonneg)
          linarith
        have h_all : ∫ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ (k + 1) ω‖ ^ 2 ∂μ ≤
            (1 + (h : ℝ)) * (∫ ω, ‖Xk ω‖ ^ 2 ∂μ) +
              (h : ℝ) * (1 + (T : ℝ)) * (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) +
              (h : ℝ) * (m : ℝ) ^ 2 * (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) := by
          have h_D2 := h_D_sq.trans (add_le_add le_rfl h_b_term)
          have h_N2 := h_N_sq.trans h_σ_term
          linarith [h_Xk1_sq]
        have h_rhs_eq : (1 + (h : ℝ)) * (∫ ω, ‖Xk ω‖ ^ 2 ∂μ) +
            (h : ℝ) * (1 + (T : ℝ)) * (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) +
            (h : ℝ) * (m : ℝ) ^ 2 * (2 * C ^ 2 * (1 + ∫ ω, ‖Xk ω‖ ^ 2 ∂μ)) =
            (1 + (h : ℝ) * B) * (∫ ω, ‖Xk ω‖ ^ 2 ∂μ) + (h : ℝ) * A := by
          dsimp only [B, A]; ring
        exact h_all.trans_eq h_rhs_eq
      refine ⟨hXk1_sm, hXk1_mem, ?_⟩
      have hexp : 1 + (h : ℝ) * B ≤ Real.exp (B * (h : ℝ)) := by
        linarith [Real.add_one_le_exp (B * (h : ℝ))]
      have htk1_eq : (tk1 : ℝ) = (tk : ℝ) + (h : ℝ) := by
        linarith [multiEulerTime_succ_sub h k]
      calc ∫ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ (k + 1) ω‖ ^ 2 ∂μ
          ≤ (1 + (h : ℝ) * B) * ((M₀ + (tk : ℝ) * A) * Real.exp (B * (tk : ℝ))) + (h : ℝ) * A :=
            h_rec.trans (add_le_add (mul_le_mul_of_nonneg_left hk_bnd (by positivity)) le_rfl)
        _ ≤ Real.exp (B * (h : ℝ)) * ((M₀ + (tk : ℝ) * A) * Real.exp (B * (tk : ℝ))) +
              (h : ℝ) * A * Real.exp (B * (tk1 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_right hexp (mul_nonneg (by positivity)
              (Real.exp_pos _).le)) (le_mul_of_one_le_right (by positivity)
              (Real.one_le_exp (mul_nonneg hB_nn tk1.coe_nonneg)))
        _ = (M₀ + (tk1 : ℝ) * A) * Real.exp (B * (tk1 : ℝ)) := by
            rw [htk1_eq, mul_add, Real.exp_add]; ring
  intro h k hkT
  obtain ⟨hsm, hmem, hbnd⟩ := hstep h k hkT
  refine ⟨hsm, hmem, hbnd.trans ?_⟩
  exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr hkT) hA_nn))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hkT) hB_nn))
    (Real.exp_pos _).le (by positivity)

/-- **Pathwise strong existence for non-Lipschitz additive-noise Marchaud SDIs (`4.22`):**
For ANY `ODE.IsMarchaudMap F` on `MultiState d` (compact convex upper-hemicontinuous with linear
growth, NO Lipschitz assumption!) and ANY predictable square-integrable diffusion
`σ : Fin d → Fin m → PredictableL2 μ ℱ T`, letting `M_t = multiItoIntegralAt hW T σ t` be the
continuous Itô martingale integral, there exists a pathwise continuous process `X` on `[0, T]` such
that `Y_t := X_t - M_t` is a.s. locally Lipschitz and absolutely continuous with `Y_0 = X₀` and
`Y'(t) ∈ F(X_t)` for Lebesgue-a.e. `t ∈ [0, T]` (so `dX_t ∈ F(X_t) dt + σ(t) dW_t`).

Adapted from [aubin1984]: differs from deterministic Marchaud differential inclusions by shifting
the upper-hemicontinuous correspondence along almost every continuous multidimensional Itô integral
path `M_t(ω)`. -/
@[main_result, cite aubin1984 "Marchaud differential inclusions" (relation := adapted)]
theorem exists_multi_marchaud_additive_sdi
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (hT : 0 < T)
    {F : MultiState d → Set (MultiState d)} (hF : ODE.IsMarchaudMap F)
    (hFgraph : IsClosed {q : MultiState d × MultiState d | q.2 ∈ F q.1})
    (σ : Fin d → Fin m → PredictableL2 μ ℱ T) (X₀ : Ω → MultiState d) :
    let M := multiItoIntegralAt hW T σ
    ∃ X : ℝ≥0 → Ω → MultiState d,
      ∀ᵐ ω ∂μ,
        X 0 ω = X₀ ω ∧
        ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T) ∧
        AbsolutelyContinuousOnInterval (fun r : ℝ ↦ X r.toNNReal ω - M r.toNNReal ω) 0 (T : ℝ) ∧
        ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))),
          ∃ v : MultiState d,
            HasDerivAt (fun s : ℝ ↦ X s.toNNReal ω - M s.toNNReal ω) v r ∧
            v ∈ F (X r.toNNReal ω) := by
  intro M
  have hM_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ M t ω) (Set.Icc 0 T) :=
    multiItoIntegralAt_continuousOn hW T σ
  have h_each : ∀ ω : Ω, ContinuousOn (fun t : ℝ≥0 ↦ M t ω) (Set.Icc 0 T) →
      ∃ γ : ℝ → MultiState d, γ 0 = X₀ ω ∧
        (∃ K : ℝ≥0, LipschitzWith K γ) ∧
        AbsolutelyContinuousOnInterval γ 0 (T : ℝ) ∧
        ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))),
          ∃ v, HasDerivAt γ v r ∧ v ∈ F (γ r + M r.toNNReal ω) := by
    intro ω hMc
    let clamp : ℝ → ℝ≥0 := fun r ↦ min T r.toNNReal
    have hclamp_cont : Continuous clamp :=
      continuous_const.min continuous_real_toNNReal
    have hclamp_mem : ∀ r : ℝ, clamp r ∈ Set.Icc 0 T := fun r ↦ ⟨bot_le, min_le_left _ _⟩
    have hMcl_cont : Continuous (fun r : ℝ ↦ M (clamp r) ω) :=
      hMc.comp_continuous hclamp_cont hclamp_mem
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image_of_continuousOn
      hMc |>.isBounded.subset_closedBall (0 : MultiState d)
    have hB_nn : 0 ≤ B := by
      have h0 : M 0 ω ∈ closedBall 0 B := hB ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
      exact (norm_nonneg (M 0 ω)).trans (by simpa [mem_closedBall, dist_zero_right] using h0)
    let C_shift : ℝ≥0 := ⟨(hF.growthCoefficient : ℝ) * (1 + B), by positivity⟩
    let F_ω : ℝ → MultiState d → Set (MultiState d) := fun r y ↦ F (y + M (clamp r) ω)
    have h_sol := ODE.exists_nonautonomous_differential_inclusion_solution (F := F_ω)
      (fun r y ↦ hF.nonempty (y + M (clamp r) ω))
      (fun r y ↦ hF.convex (y + M (clamp r) ω))
      (hFgraph.preimage
        (((continuous_snd.comp continuous_fst).add
          (hMcl_cont.comp (continuous_fst.comp continuous_fst))).prodMk continuous_snd))
      (a := 0) (b := (T : ℝ)) (NNReal.coe_pos.mpr hT) (C := C_shift)
      (fun r _ y v hv ↦ by
        have h1 := hF.norm_le_growthCoefficient (y + M (clamp r) ω) v hv
        have hM_le : ‖M (clamp r) ω‖ ≤ B := by
          have := hB ⟨clamp r, hclamp_mem r, rfl⟩
          simpa [mem_closedBall, dist_zero_right] using this
        have htri : ‖y + M (clamp r) ω‖ ≤ ‖y‖ + B :=
          (norm_add_le _ _).trans (add_le_add le_rfl hM_le)
        calc ‖v‖ ≤ (hF.growthCoefficient : ℝ) * (1 + ‖y + M (clamp r) ω‖) := h1
          _ ≤ (hF.growthCoefficient : ℝ) * (1 + B) * (1 + ‖y‖) := by
              nlinarith [hF.growthCoefficient.coe_nonneg, mul_nonneg hB_nn (norm_nonneg y)])
      (X₀ ω)
    obtain ⟨γ, hγ0, hγlip, hγac, hγder⟩ := h_sol
    refine ⟨γ, hγ0, hγlip, hγac, ?_⟩
    filter_upwards [hγder, (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun r hr ↦ hr)] with r ⟨v, hv_d, hv_m⟩ hr
    have hcl_eq : clamp r = r.toNNReal :=
      min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    dsimp only [F_ω] at hv_m
    exact ⟨v, hv_d, by rwa [hcl_eq] at hv_m⟩
  classical
  let γ_sel : Ω → ℝ → MultiState d := fun ω ↦
    if h : ContinuousOn (fun t : ℝ≥0 ↦ M t ω) (Set.Icc 0 T) then (h_each ω h).choose
    else fun _ ↦ X₀ ω
  let X : ℝ≥0 → Ω → MultiState d := fun t ω ↦ γ_sel ω (t : ℝ) + M t ω
  refine ⟨X, ?_⟩
  filter_upwards [hM_cont] with ω hMc
  have hspec := (h_each ω hMc).choose_spec
  have hγ_eq : γ_sel ω = (h_each ω hMc).choose := by simp [γ_sel, hMc]
  have hM0 : M 0 ω = 0 := multiItoIntegralAt_zero hW T σ ω
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [X, hγ_eq, hspec.1, hM0]
  · obtain ⟨K, hK⟩ := hspec.2.1
    exact ((hK.continuous.comp NNReal.continuous_coe).continuousOn.add hMc).congr fun t _ ↦ by
      dsimp only [X]
      rw [hγ_eq]
      rfl
  · have heq : (fun r : ℝ ↦ X r.toNNReal ω - M r.toNNReal ω) = fun r ↦ γ_sel ω (r.toNNReal : ℝ) :=
      by ext r; simp [X]
    rw [heq, hγ_eq]
    have heq_on : Set.EqOn (h_each ω hMc).choose
        (fun r : ℝ ↦ (h_each ω hMc).choose (r.toNNReal : ℝ)) (Set.uIcc 0 (T : ℝ)) := fun r hr ↦ by
      rw [Set.uIcc_of_le T.coe_nonneg] at hr
      dsimp only
      rw [Real.coe_toNNReal r hr.1]
    exact hspec.2.2.1.congr heq_on
  · have h_ne0 : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))), r ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by
        rw [show {r : ℝ | ¬r ≠ 0} = {0} by ext r; simp]
        exact Real.volume_singleton))
    filter_upwards [hspec.2.2.2, (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun r hr ↦ hr), h_ne0] with r ⟨v, hv_d, hv_m⟩ hr hne0
    have hr0 : 0 < r := lt_of_le_of_ne hr.1 hne0.symm
    have h_ev : (fun s : ℝ ↦ X s.toNNReal ω - M s.toNNReal ω) =ᶠ[𝓝 r]
        (h_each ω hMc).choose := by
      filter_upwards [Ioi_mem_nhds hr0] with s hs
      simp [X, hγ_eq, Real.coe_toNNReal s hs.le]
    exact ⟨v, hv_d.congr_of_eventuallyEq h_ev,
      by simpa [X, hγ_eq, Real.coe_toNNReal r hr.1] using hv_m⟩

end MarchaudAndEuler

end OptimizationDynamics.Probability.Multidim
