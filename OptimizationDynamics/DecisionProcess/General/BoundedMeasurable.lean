/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Bounded measurable real-valued functions

On an arbitrary measurable space `S`, `BoundedMeasurable S` is the Banach space of bounded
measurable real-valued functions equipped with the supremum norm. It hosts the Bellman
expectation and optimality operators in the Carathéodory / setwise-continuous setting without
assuming a topology on the state space. When `S` carries a topology with measurable open sets,
every bounded continuous function `S →ᵇ ℝ` embeds into `BoundedMeasurable S`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace OptimizationDynamics

/-- Wrapper carrying the discrete topology so `Discrete S →ᵇ ℝ` is the Banach space of all bounded
real-valued functions on `S` without introducing a competing topology instance on `S`. -/
structure DiscreteCopy (S : Type*) where
  /-- Underlying point. -/
  val : S

instance {S : Type*} : TopologicalSpace (DiscreteCopy S) := ⊥

instance {S : Type*} : DiscreteTopology (DiscreteCopy S) := ⟨rfl⟩

/-- Bounded measurable real-valued functions on an arbitrary measurable space. -/
structure BoundedMeasurable (S : Type*) [MeasurableSpace S] where
  /-- The underlying function. -/
  toFun : S → ℝ
  /-- Measurability with respect to the source sigma-algebra. -/
  measurable_toFun : Measurable toFun
  /-- Uniform boundedness across all states. -/
  exists_bound : ∃ C : ℝ, ∀ s, |toFun s| ≤ C

namespace BoundedMeasurable

variable {S : Type*} [MeasurableSpace S]

instance : FunLike (BoundedMeasurable S) S ℝ where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp] theorem coe_mk (f : S → ℝ) (hm : Measurable f) (hb : ∃ C : ℝ, ∀ s, |f s| ≤ C) :
    ((⟨f, hm, hb⟩ : BoundedMeasurable S) : S → ℝ) = f := rfl

@[ext] theorem ext {f g : BoundedMeasurable S} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext f g h

theorem measurable (f : BoundedMeasurable S) : Measurable (f : S → ℝ) := f.measurable_toFun

theorem stronglyMeasurable (f : BoundedMeasurable S) : StronglyMeasurable (f : S → ℝ) :=
  f.measurable_toFun.stronglyMeasurable

theorem exists_nonneg_bound (f : BoundedMeasurable S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := f.exists_bound
  exact ⟨max C 0, le_max_right _ _, fun s ↦ (hC s).trans (le_max_left _ _)⟩

/-- A constant function as a bounded measurable function. -/
def const (S : Type*) [MeasurableSpace S] (c : ℝ) : BoundedMeasurable S where
  toFun _ := c
  measurable_toFun := measurable_const
  exists_bound := ⟨|c|, fun _ ↦ le_rfl⟩

@[simp] theorem const_apply (c : ℝ) (s : S) : const S c s = c := rfl

/-- Embed `BoundedMeasurable S` into the ambient Banach space `DiscreteCopy S →ᵇ ℝ`. -/
noncomputable def toDisc (f : BoundedMeasurable S) : DiscreteCopy S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun d ↦ f.toFun d.val, continuous_of_discreteTopology⟩
    (2 * Classical.choose f.exists_nonneg_bound)
    (fun d e ↦ by
      rw [Real.dist_eq]
      have hd := (Classical.choose_spec f.exists_nonneg_bound).2 d.val
      have he := (Classical.choose_spec f.exists_nonneg_bound).2 e.val
      exact (abs_sub _ _).trans (by change |f d.val| + |f e.val| ≤ _; linarith))

@[simp] theorem toDisc_apply (f : BoundedMeasurable S) (s : S) :
    f.toDisc ⟨s⟩ = f s := rfl

theorem toDisc_injective : Function.Injective (toDisc (S := S)) := by
  intro f g h
  ext s
  have := congrArg (fun u : DiscreteCopy S →ᵇ ℝ ↦ u ⟨s⟩) h
  exact this

instance : Zero (BoundedMeasurable S) := ⟨const S 0⟩

instance : Add (BoundedMeasurable S) where
  add f g :=
    { toFun := fun s ↦ f.toFun s + g.toFun s
      measurable_toFun := f.measurable_toFun.add g.measurable_toFun
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        obtain ⟨Cg, hCg⟩ := g.exists_bound
        exact ⟨Cf + Cg, fun s ↦ (abs_add_le _ _).trans (add_le_add (hCf s) (hCg s))⟩ }

instance : Neg (BoundedMeasurable S) where
  neg f :=
    { toFun := fun s ↦ -f.toFun s
      measurable_toFun := f.measurable_toFun.neg
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        exact ⟨Cf, fun s ↦ by rw [abs_neg]; exact hCf s⟩ }

instance : Sub (BoundedMeasurable S) where
  sub f g :=
    { toFun := fun s ↦ f.toFun s - g.toFun s
      measurable_toFun := f.measurable_toFun.sub g.measurable_toFun
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        obtain ⟨Cg, hCg⟩ := g.exists_bound
        exact ⟨Cf + Cg, fun s ↦ (abs_sub _ _).trans (add_le_add (hCf s) (hCg s))⟩ }

instance : SMul ℕ (BoundedMeasurable S) where
  smul n f :=
    { toFun := fun s ↦ (n : ℝ) * f.toFun s
      measurable_toFun := f.measurable_toFun.const_mul (n : ℝ)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨(n : ℝ) * Cf, fun s ↦ ?_⟩
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left (hCf s) (Nat.cast_nonneg n) }

instance : SMul ℤ (BoundedMeasurable S) where
  smul z f :=
    { toFun := fun s ↦ (z : ℝ) * f.toFun s
      measurable_toFun := f.measurable_toFun.const_mul (z : ℝ)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨|(z : ℝ)| * Cf, fun s ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hCf s) (abs_nonneg _) }

instance : SMul ℝ (BoundedMeasurable S) where
  smul r f :=
    { toFun := fun s ↦ r * f.toFun s
      measurable_toFun := f.measurable_toFun.const_mul r
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨|r| * Cf, fun s ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hCf s) (abs_nonneg r) }

@[simp] theorem zero_apply (s : S) : (0 : BoundedMeasurable S) s = 0 := rfl
@[simp] theorem add_apply (f g : BoundedMeasurable S) (s : S) : (f + g) s = f s + g s := rfl
@[simp] theorem neg_apply (f : BoundedMeasurable S) (s : S) : (-f) s = -f s := rfl
@[simp] theorem sub_apply (f g : BoundedMeasurable S) (s : S) : (f - g) s = f s - g s := rfl
@[simp] theorem smul_apply (r : ℝ) (f : BoundedMeasurable S) (s : S) : (r • f) s = r * f s := rfl

instance : AddCommGroup (BoundedMeasurable S) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by funext s; change (n : ℝ) * f.toFun s = n • f.toFun s; simp [nsmul_eq_mul])
    (fun f z ↦ by funext s; change (z : ℝ) * f.toFun s = z • f.toFun s; simp [zsmul_eq_mul])

instance : Module ℝ (BoundedMeasurable S) where
  one_smul f := ext fun s ↦ one_mul (f s)
  mul_smul r t f := ext fun s ↦ mul_assoc r t (f s)
  smul_zero r := ext fun _ ↦ mul_zero r
  smul_add r f g := ext fun s ↦ mul_add r (f s) (g s)
  add_smul r t f := ext fun s ↦ add_mul r t (f s)
  zero_smul f := ext fun s ↦ zero_mul (f s)

/-- Linear embedding of `BoundedMeasurable S` into `DiscreteCopy S →ᵇ ℝ`. -/
noncomputable def toDiscLinearMap (S : Type*) [MeasurableSpace S] :
    BoundedMeasurable S →ₗ[ℝ] (DiscreteCopy S →ᵇ ℝ) where
  toFun := toDisc
  map_add' f g := by ext ⟨s⟩; rfl
  map_smul' r f := by ext ⟨s⟩; rfl

noncomputable instance : NormedAddCommGroup (BoundedMeasurable S) :=
  NormedAddCommGroup.induced (BoundedMeasurable S) (DiscreteCopy S →ᵇ ℝ)
    (toDiscLinearMap S).toAddMonoidHom toDisc_injective

theorem norm_eq_toDisc (f : BoundedMeasurable S) : ‖f‖ = ‖f.toDisc‖ := rfl

theorem norm_le_iff {f : BoundedMeasurable S} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ s, |f s| ≤ C := by
  rw [norm_eq_toDisc, BoundedContinuousFunction.norm_le hC]
  constructor
  · intro h s
    simpa only [Real.norm_eq_abs, toDisc_apply] using h ⟨s⟩
  · intro h ⟨s⟩
    simpa only [Real.norm_eq_abs, toDisc_apply] using h s

theorem abs_apply_le_norm (f : BoundedMeasurable S) (s : S) : |f s| ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mp le_rfl s

theorem dist_le_iff {f g : BoundedMeasurable S} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ s, |f s - g s| ≤ C := by
  rw [dist_eq_norm]
  exact norm_le_iff hC

noncomputable instance : NormedSpace ℝ (BoundedMeasurable S) where
  norm_smul_le r f := by
    rw [norm_eq_toDisc, norm_eq_toDisc]
    have h : (r • f).toDisc = r • f.toDisc := (toDiscLinearMap S).map_smul r f
    rw [h]
    exact norm_smul_le r f.toDisc

/-- Uniform limits of bounded measurable functions are bounded and measurable, so
`BoundedMeasurable S` is a Banach space. -/
instance : CompleteSpace (BoundedMeasurable S) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hdisc : CauchySeq (fun n ↦ (u n).toDisc) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    exact hN m hm n hn
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hdisc
  have hpt (s : S) : Tendsto (fun n ↦ u n s) atTop (𝓝 (g ⟨s⟩)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg).tendsto_at ⟨s⟩
  have hgm : Measurable (fun s : S ↦ g ⟨s⟩) :=
    measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable) (tendsto_pi_nhds.mpr hpt)
  let f : BoundedMeasurable S :=
    ⟨fun s ↦ g ⟨s⟩, hgm, ⟨‖g‖, fun s ↦ by
      simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g ⟨s⟩⟩⟩
  have hfg : f.toDisc = g := by ext ⟨s⟩; rfl
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← hfg] at hN
  exact hN n hn

/-- Pointwise order on bounded measurable functions. -/
instance : PartialOrder (BoundedMeasurable S) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

theorem le_def {f g : BoundedMeasurable S} : f ≤ g ↔ ∀ s, f s ≤ g s := Iff.rfl

/-- Indicator function of a measurable set as a bounded measurable function. -/
noncomputable def indicator (B : Set S) (hB : MeasurableSet B) : BoundedMeasurable S where
  toFun := B.indicator 1
  measurable_toFun := measurable_const.indicator hB
  exists_bound := ⟨1, fun s ↦ by by_cases hs : s ∈ B <;> simp [hs]⟩

@[simp] theorem indicator_apply (B : Set S) (hB : MeasurableSet B) (s : S) :
    indicator B hB s = B.indicator 1 s := rfl

/-- Every bounded measurable function is integrable with respect to any finite measure. -/
theorem integrable (f : BoundedMeasurable S) (μ : Measure S) [IsFiniteMeasure μ] :
    Integrable (f : S → ℝ) μ :=
  Integrable.of_bound f.stronglyMeasurable.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using f.abs_apply_le_norm s)

/-- Integrating a bounded measurable function against a probability measure is bounded by its
supremum norm. -/
theorem abs_integral_le_norm (f : BoundedMeasurable S) (μ : Measure S) [IsProbabilityMeasure μ] :
    |∫ s, f s ∂μ| ≤ ‖f‖ := by
  calc
    |∫ s, f s ∂μ| = ‖∫ s, f s ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ‖f s‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _s, ‖f‖ ∂μ :=
      integral_mono (f.integrable μ).norm (integrable_const _) fun s ↦ by
        simpa only [Real.norm_eq_abs] using f.abs_apply_le_norm s
    _ = ‖f‖ := by simp

/-- Embed a bounded continuous function into `BoundedMeasurable S` when open sets are measurable. -/
def ofBoundedContinuous [TopologicalSpace S] [OpensMeasurableSpace S] (f : S →ᵇ ℝ) :
    BoundedMeasurable S where
  toFun := f
  measurable_toFun := f.continuous.measurable
  exists_bound := ⟨‖f‖, fun s ↦ by
    simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f s⟩

@[simp] theorem ofBoundedContinuous_apply [TopologicalSpace S] [OpensMeasurableSpace S]
    (f : S →ᵇ ℝ) (s : S) : ofBoundedContinuous f s = f s := rfl

end BoundedMeasurable

end OptimizationDynamics
