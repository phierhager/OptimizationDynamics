/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Dynamics.SpectralStability
public import OptimizationDynamics.PDE.Elliptic.Variational
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OptimizationDynamics.Meta.Provenance

/-! # Infinite-dimensional observability–controllability duality and Lions' HUM

For an abstract continuous-time linear control–observation system driven by a `C₀`-semigroup
`T` on an arbitrary real Hilbert space `H` with explicit dual `C₀`-semigroup `Tadj`
(`Tadj.op t = (T.op t).adjoint` for `t ≥ 0`), bounded control operator `B : U →L[ℝ] H`,
and bounded observation operator `C : H →L[ℝ] Y`, this module establishes:

1. **Mild trajectories and bounded `L²` operators**: joint continuity of `C₀`-semigroups on
   `[0, ∞) × H`, the reachability map `reachabilityMap : L²(0, τ; U) →L[ℝ] H`, the
   observability map `observabilityMap : H →L[ℝ] L²(0, τ; Y)`, the time-reversal linear
   isometry `timeReverseL2`, and the exact adjoint identity
   `(reachabilityMap sys hτ).adjoint = revObservabilityMap sys.dual hτ`.
2. **Infinite-dimensional duality (no `FiniteDimensional` hypothesis)**:
   - Approximate controllability iff dual approximate observability (`DenseRange L ↔ Injective L†`).
   - Exact controllability iff dual exact observability (Dolecki–Russell duality via the Banach
     open mapping theorem and Lions' HUM Lax–Milgram steering).
   - Null controllability iff dual final-state observability (Douglas' range-inclusion lemma in
     Hilbert spaces via Hahn–Banach and closed-graph projection).
3. **Lions' Hilbert Uniqueness Method (HUM)**:
   the self-adjoint positive semidefinite Gramian/HUM operator `humOperator = L ∘ L†` and
   constructive minimum-energy exact steering `u*(t) = B† T*(τ - t) φ*` where `φ*` solves
   `Λ_τ φ* = x₁ - T(τ) x₀` via `PDE.Elliptic.solutionOperator`.

## References

* [pazy1983]
* [engel2000]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open OptimizationDynamics.PDE.Elliptic
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section SemigroupHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform operator-norm upper bound for a `C₀`-semigroup on `[0, τ]`. -/
def semigroupBoundOn (T : C0Semigroup ℝ H) (τ : ℝ) : ℝ :=
  let M := Classical.choose T.exists_growthBound
  let ω := Classical.choose (Classical.choose_spec T.exists_growthBound)
  M * Real.exp (max ω 0 * max τ 0)

lemma semigroupBoundOn_pos (T : C0Semigroup ℝ H) (τ : ℝ) : 0 < semigroupBoundOn T τ := by
  dsimp only [semigroupBoundOn]
  have hM : 0 < Classical.choose T.exists_growthBound :=
    (Classical.choose_spec (Classical.choose_spec T.exists_growthBound)).1
  exact mul_pos hM (Real.exp_pos _)

lemma semigroup_op_norm_le_boundOn (T : C0Semigroup ℝ H) {τ t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    ‖T.op t‖ ≤ semigroupBoundOn T τ := by
  dsimp only [semigroupBoundOn]
  set M := Classical.choose T.exists_growthBound
  set ω := Classical.choose (Classical.choose_spec T.exists_growthBound)
  obtain ⟨hM, hgb⟩ := Classical.choose_spec (Classical.choose_spec T.exists_growthBound)
  refine (hgb t ht0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le)
  calc ω * t ≤ max ω 0 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
    _ ≤ max ω 0 * max τ 0 :=
      mul_le_mul_of_nonneg_left (htτ.trans (le_max_left _ _)) (le_max_right _ _)

/-- Joint continuity of `(t, x) ↦ T.op t x` on `[0, ∞) × H` from the uniform growth bound
and strong continuity. -/
theorem continuousOn_c0Semigroup_joint (T : C0Semigroup ℝ H) :
    ContinuousOn (fun p : ℝ × H ↦ T.op p.1 p.2) (Ici (0 : ℝ) ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let B : ℝ := semigroupBoundOn T (t₀ + 1)
  have hB : 0 < B := semigroupBoundOn_pos T (t₀ + 1)
  have hsc := Metric.continuousWithinAt_iff.mp (T.strong_continuous x₀ t₀ ht₀) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hsc
  let δ : ℝ := min (min δ₁ 1) (ε / (2 * B))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (div_pos hε (by positivity))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, ?_⟩
  rintro ⟨t, x⟩ ⟨hdist, ht, _⟩
  have hdt : |t - t₀| < δ := by
    have := (le_max_left (dist t t₀) (dist x x₀)).trans_lt hdist
    rwa [Real.dist_eq] at this
  have hdx : ‖x - x₀‖ < δ := by
    have := (le_max_right (dist t t₀) (dist x x₀)).trans_lt hdist
    rwa [dist_eq_norm] at this
  have ht_le : t ≤ t₀ + 1 := by
    have := (abs_lt.mp (hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).2
    linarith
  have h1 : ‖T.op t (x - x₀)‖ < ε / 2 := by
    calc ‖T.op t (x - x₀)‖
        ≤ ‖T.op t‖ * ‖x - x₀‖ := (T.op t).le_opNorm _
      _ ≤ B * ‖x - x₀‖ := mul_le_mul_of_nonneg_right
          (semigroup_op_norm_le_boundOn T ht ht_le) (norm_nonneg _)
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left (hdx.trans_le (min_le_right _ _)) hB
      _ = ε / 2 := by field_simp [hB.ne']
  have h2 : ‖T.op t x₀ - T.op t₀ x₀‖ < ε / 2 := by
    have := hball₁ ht (by
      rw [Real.dist_eq]
      exact hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rwa [dist_eq_norm] at this
  change dist (T.op t x) (T.op t₀ x₀) < ε
  rw [dist_eq_norm]
  calc ‖T.op t x - T.op t₀ x₀‖
      = ‖T.op t (x - x₀) + (T.op t x₀ - T.op t₀ x₀)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖T.op t (x - x₀)‖ + ‖T.op t x₀ - T.op t₀ x₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Globally continuous extension `(t, x) ↦ T.op (max t 0) x` used for Bochner measurability. -/
theorem continuous_c0Semigroup_max (T : C0Semigroup ℝ H) :
    Continuous (fun p : ℝ × H ↦ T.op (max p.1 0) p.2) := by
  have hc := continuousOn_c0Semigroup_joint T
  have hmap : Continuous (fun p : ℝ × H ↦ (max p.1 0, p.2)) :=
    (continuous_fst.max continuous_const).prodMk continuous_snd
  have hsub : ∀ p : ℝ × H, (max p.1 0, p.2) ∈ Ici (0 : ℝ) ×ˢ univ :=
    fun p ↦ ⟨le_max_right _ _, mem_univ _⟩
  exact hc.comp_continuous hmap hsub

end SemigroupHelpers

section L2Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz bound `∫ s in 0..τ, ‖u s‖ ≤ √τ * ‖u‖` for `u ∈ L²(0, τ; E)`. -/
lemma intervalIntegral_norm_lp_le {τ : ℝ} (hτ : 0 ≤ τ)
    (u : Lp E 2 (volume.restrict (Icc 0 τ))) :
    ∫ s in (0 : ℝ)..τ, ‖u s‖ ≤ Real.sqrt τ * ‖u‖ := by
  have hc1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc 0 τ)) := memLp_const (1 : ℝ)
  have hnu : MemLp (fun s : ℝ ↦ ‖u s‖) 2 (volume.restrict (Icc 0 τ)) := (Lp.memLp u).norm
  let L1 : Lp ℝ 2 (volume.restrict (Icc 0 τ)) := hc1.toLp (fun _ ↦ (1 : ℝ))
  let Lu : Lp ℝ 2 (volume.restrict (Icc 0 τ)) := hnu.toLp (fun s ↦ ‖u s‖)
  have hL1_sq : ‖L1‖ ^ 2 = τ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun s : ℝ ↦ ⟪L1 s, L1 s⟫_ℝ) =ᵐ[volume.restrict (Icc 0 τ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [MemLp.coeFn_toLp hc1] with s hs
      dsimp only [L1]; rw [hs]; norm_num
    rw [integral_congr_ae hcongr, integral_const]
    simp [Measure.real, Real.volume_Icc, hτ]
  have hL1 : ‖L1‖ = Real.sqrt τ := by
    calc ‖L1‖ = Real.sqrt (‖L1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt τ := congrArg Real.sqrt hL1_sq
  have hLu : ‖Lu‖ = ‖u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hnu] with s hs
    dsimp only [Lu]; rw [hs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_norm]
  have hinner : ∫ s in (0 : ℝ)..τ, ‖u s‖ = ⟪L1, Lu⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hτ,
      setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hc1, MemLp.coeFn_toLp hnu] with s hs1 hsu
    dsimp only [L1, Lu]; rw [hs1, hsu]; simp
  rw [hinner, ← hL1, ← hLu]
  exact real_inner_le_norm L1 Lu

omit [InnerProductSpace ℝ E] in
lemma memLp_sub_left {τ : ℝ} {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 τ))) :
    MemLp (fun s ↦ f (τ - s)) 2 (volume.restrict (Icc 0 τ)) := by
  have hpre : (fun s : ℝ ↦ τ - s) ⁻¹' Icc 0 τ = Icc 0 τ := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) τ).restrict_preimage
    (s := Icc 0 τ) measurableSet_Icc
  rw [hpre] at hmp
  exact hf.comp_measurePreserving hmp

/-- Time-reversal linear isometry `f ↦ (s ↦ f (τ - s))` on `L²(0, τ; E)`. -/
def timeReverseL2 {τ : ℝ} :
    Lp E 2 (volume.restrict (Icc 0 τ)) →ₗᵢ[ℝ] Lp E 2 (volume.restrict (Icc 0 τ)) where
  toFun f := (memLp_sub_left (Lp.memLp f)).toLp (fun s ↦ f (τ - s))
  map_add' f g := by
    apply Lp.ext
    have hpre : (fun s : ℝ ↦ τ - s) ⁻¹' Icc 0 τ = Icc 0 τ := by
      ext s; simp only [mem_preimage, mem_Icc]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) τ).restrict_preimage
      (s := Icc 0 τ) measurableSet_Icc
    rw [hpre] at hmp
    have hadd_ae := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [MemLp.coeFn_toLp (memLp_sub_left (Lp.memLp (f + g))),
      MemLp.coeFn_toLp (memLp_sub_left (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_sub_left (Lp.memLp g)),
      Lp.coeFn_add ((memLp_sub_left (Lp.memLp f)).toLp _) ((memLp_sub_left (Lp.memLp g)).toLp _),
      hadd_ae] with s hfg hf hg hadd hcomp
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    exact hcomp
  map_smul' c f := by
    apply Lp.ext
    have hpre : (fun s : ℝ ↦ τ - s) ⁻¹' Icc 0 τ = Icc 0 τ := by
      ext s; simp only [mem_preimage, mem_Icc]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) τ).restrict_preimage
      (s := Icc 0 τ) measurableSet_Icc
    rw [hpre] at hmp
    have hsm_ae := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [MemLp.coeFn_toLp (memLp_sub_left (Lp.memLp (c • f))),
      MemLp.coeFn_toLp (memLp_sub_left (Lp.memLp f)),
      Lp.coeFn_smul c ((memLp_sub_left (Lp.memLp f)).toLp _),
      hsm_ae] with s hcf hf hsm hcomp
    rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, hf]
    exact hcomp
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have hcongr : (fun s : ℝ ↦
        ⟪((memLp_sub_left (Lp.memLp f)).toLp (fun r ↦ f (τ - r)) : ℝ → E) s,
          ((memLp_sub_left (Lp.memLp f)).toLp (fun r ↦ f (τ - r)) : ℝ → E) s⟫_ℝ)
        =ᵐ[volume.restrict (Icc 0 τ)]
        fun s : ℝ ↦ ⟪f (τ - s), f (τ - s)⟫_ℝ := by
      filter_upwards [MemLp.coeFn_toLp (memLp_sub_left (Lp.memLp f))] with s hs
      rw [hs]
    change ∫ a in Icc 0 τ,
        ⟪((memLp_sub_left (Lp.memLp f)).toLp (fun r ↦ f (τ - r)) : ℝ → E) a,
          ((memLp_sub_left (Lp.memLp f)).toLp (fun r ↦ f (τ - r)) : ℝ → E) a⟫_ℝ = _
    rw [integral_congr_ae hcongr]
    by_cases hτ : 0 ≤ τ
    · rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
        ← intervalIntegral.integral_of_le hτ,
        intervalIntegral.integral_comp_sub_left (fun r ↦ ⟪f r, f r⟫_ℝ) τ,
        sub_self, sub_zero, intervalIntegral.integral_of_le hτ,
        setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    · have hempty : Icc (0 : ℝ) τ = ∅ := Set.Icc_eq_empty (by linarith)
      simp [hempty]

lemma timeReverseL2_ae_eq {τ : ℝ} (f : Lp E 2 (volume.restrict (Icc 0 τ))) :
    (timeReverseL2 f : ℝ → E) =ᵐ[volume.restrict (Icc 0 τ)] fun s ↦ f (τ - s) :=
  MemLp.coeFn_toLp (memLp_sub_left (Lp.memLp f))

private lemma norm_toLp_le_sqrt_mul {τ C : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 τ))) (hb : ∀ t ∈ Icc 0 τ, ‖f t‖ ≤ C) :
    ‖hf.toLp f‖ ≤ Real.sqrt τ * C := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hle : (fun t : ℝ ↦ ⟪(hf.toLp f) t, (hf.toLp f) t⟫_ℝ) ≤ᵐ[volume.restrict (Icc 0 τ)]
      fun _ ↦ C ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp hf, ae_restrict_mem measurableSet_Icc] with t ht1 ht2
    rw [ht1, real_inner_self_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (f t), hb t ht2]) (hb t ht2)
  calc ∫ t, ⟪(hf.toLp f) t, (hf.toLp f) t⟫_ℝ ∂(volume.restrict (Icc 0 τ))
      ≤ ∫ _ : ℝ, C ^ 2 ∂(volume.restrict (Icc 0 τ)) :=
        integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) hle
    _ = τ * C ^ 2 := by rw [integral_const]; simp [Measure.real, Real.volume_Icc, hτ]
    _ = (Real.sqrt τ * C) ^ 2 := by rw [mul_pow, Real.sq_sqrt hτ]

end L2Helpers

section InfDimSystem

/-- Abstract infinite-dimensional continuous-time linear control–observation system
with a `C₀`-semigroup `T`, an explicit dual `C₀`-semigroup `Tadj` satisfying
`Tadj.op t = (T.op t).adjoint` for `t ≥ 0`, and bounded input/output operators `B`, `C`. -/
structure InfDimLTISystem (H U Y : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] where
  /-- Strongly continuous state semigroup `t ↦ T(t)`. -/
  T : C0Semigroup ℝ H
  /-- Strongly continuous adjoint semigroup `t ↦ T(t)†`. -/
  Tadj : C0Semigroup ℝ H
  /-- Exact adjoint relation on `[0, ∞)`. -/
  Tadj_eq : ∀ t : ℝ, 0 ≤ t → Tadj.op t = (T.op t).adjoint
  /-- Bounded control input operator. -/
  B : U →L[ℝ] H
  /-- Bounded state observation operator. -/
  C : H →L[ℝ] Y

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Dual infinite-dimensional LTI system `(T†, T, C†, B†)`. -/
def InfDimLTISystem.dual (sys : InfDimLTISystem H U Y) : InfDimLTISystem H Y U where
  T := sys.Tadj
  Tadj := sys.T
  Tadj_eq := fun t ht ↦ by rw [sys.Tadj_eq t ht, ContinuousLinearMap.adjoint_adjoint]
  B := sys.C.adjoint
  C := sys.B.adjoint

private lemma integrableOn_reachIntegrand (sys : InfDimLTISystem H U Y) {τ : ℝ}
    (u : Lp U 2 (volume.restrict (Icc 0 τ))) :
    IntegrableOn (fun s ↦ sys.T.op (τ - s) (sys.B (u s))) (Icc 0 τ) := by
  have hBu : IntegrableOn (fun s ↦ sys.B (u s)) (Icc 0 τ) :=
    sys.B.integrable_comp ((Lp.memLp u).integrable one_le_two)
  have hcont := continuous_c0Semigroup_max sys.T
  have hmeas : AEStronglyMeasurable (fun s ↦ sys.T.op (max (τ - s) 0) (sys.B (u s)))
      (volume.restrict (Icc 0 τ)) :=
    hcont.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hBu.aestronglyMeasurable)
  have hcongr : (fun s ↦ sys.T.op (max (τ - s) 0) (sys.B (u s))) =ᵐ[volume.restrict (Icc 0 τ)]
      (fun s ↦ sys.T.op (τ - s) (sys.B (u s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [max_eq_left (sub_nonneg.mpr hs.2)]
  refine (hBu.norm.const_mul (semigroupBoundOn sys.T τ)).mono' (hmeas.congr hcongr) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ((sys.T.op (τ - s)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      (semigroup_op_norm_le_boundOn sys.T (sub_nonneg.mpr hs.2) (sub_le_self τ hs.1))
      (norm_nonneg _))

/-- Mild terminal state `∫₀^τ T(τ - s) B u(s) ds` from zero initial state. -/
def mildReach (sys : InfDimLTISystem H U Y) (τ : ℝ)
    (u : Lp U 2 (volume.restrict (Icc 0 τ))) : H :=
  ∫ s in (0 : ℝ)..τ, sys.T.op (τ - s) (sys.B (u s))

/-- Mild state at time `τ` starting from `x₀` under control `u ∈ L²(0, τ; U)`. -/
def mildState (sys : InfDimLTISystem H U Y) (x₀ : H) (τ : ℝ)
    (u : Lp U 2 (volume.restrict (Icc 0 τ))) : H :=
  sys.T.op τ x₀ + mildReach sys τ u

private lemma mildReach_ae_congr (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ)
    {u₁ u₂ : ℝ → U} (hu : u₁ =ᵐ[volume.restrict (Icc 0 τ)] u₂) :
    (∫ s in (0 : ℝ)..τ, sys.T.op (τ - s) (sys.B (u₁ s))) =
      ∫ s in (0 : ℝ)..τ, sys.T.op (τ - s) (sys.B (u₂ s)) := by
  rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine integral_congr_ae ?_
  filter_upwards [hu] with s hs
  rw [hs]

/-- Bounded linear finite-horizon reachability operator `L_τ : L²(0, τ; U) →L[ℝ] H`. -/
def reachabilityMap (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    Lp U 2 (volume.restrict (Icc 0 τ)) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ mildReach sys τ u
      map_add' := fun u₁ u₂ ↦ by
        have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr
          (integrableOn_reachIntegrand sys u₁)
        have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr
          (integrableOn_reachIntegrand sys u₂)
        change (∫ s in (0 : ℝ)..τ, sys.T.op (τ - s) (sys.B ((u₁ + u₂) s))) = _
        rw [mildReach_ae_congr sys hτ (Lp.coeFn_add u₁ u₂)]
        simp only [Pi.add_apply, map_add]
        exact intervalIntegral.integral_add h1 h2
      map_smul' := fun c u ↦ by
        change (∫ s in (0 : ℝ)..τ, sys.T.op (τ - s) (sys.B ((c • u) s))) = _
        rw [RingHom.id_apply, mildReach_ae_congr sys hτ (Lp.coeFn_smul c u)]
        simp only [Pi.smul_apply, map_smul]
        exact intervalIntegral.integral_smul c _ }
    (semigroupBoundOn sys.T τ * ‖sys.B‖ * Real.sqrt τ)
    (fun u ↦ by
      change ‖∫ s in (0 : ℝ)..τ, sys.T.op (τ - s) (sys.B (u s))‖ ≤ _
      have hK_nn : 0 ≤ semigroupBoundOn sys.T τ := (semigroupBoundOn_pos sys.T τ).le
      have hnu : IntervalIntegrable (fun s ↦ ‖u s‖) volume 0 τ :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr
          ((Lp.memLp u).integrable one_le_two)).norm
      have hle := intervalIntegral.norm_integral_le_of_norm_le hτ
        (f := fun s ↦ sys.T.op (τ - s) (sys.B (u s)))
        (g := fun s ↦ (semigroupBoundOn sys.T τ * ‖sys.B‖) * ‖u s‖)
        (by
          filter_upwards with s hs
          have hs0 : 0 ≤ s := hs.1.le
          have hsτ : s ≤ τ := hs.2
          calc ‖sys.T.op (τ - s) (sys.B (u s))‖
              ≤ ‖sys.T.op (τ - s)‖ * ‖sys.B (u s)‖ := (sys.T.op _).le_opNorm _
            _ ≤ semigroupBoundOn sys.T τ * (‖sys.B‖ * ‖u s‖) := mul_le_mul
                (semigroup_op_norm_le_boundOn sys.T (sub_nonneg.mpr hsτ) (sub_le_self τ hs0))
                (sys.B.le_opNorm _) (norm_nonneg _) hK_nn
            _ = semigroupBoundOn sys.T τ * ‖sys.B‖ * ‖u s‖ := by ring)
        (hnu.const_mul _)
      rw [intervalIntegral.integral_const_mul] at hle
      exact hle.trans
        ((mul_le_mul_of_nonneg_left (intervalIntegral_norm_lp_le hτ u)
          (mul_nonneg hK_nn (norm_nonneg sys.B))).trans_eq (by ring)))

lemma memLp_obsIntegrand (sys : InfDimLTISystem H U Y) {τ : ℝ} (x₀ : H) :
    MemLp (fun s ↦ sys.C (sys.T.op s x₀)) 2 (volume.restrict (Icc 0 τ)) := by
  have hc : ContinuousOn (fun s ↦ sys.C (sys.T.op s x₀)) (Icc 0 τ) :=
    sys.C.continuous.comp_continuousOn ((sys.T.strong_continuous x₀).mono Icc_subset_Ici_self)
  refine MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc)
    (‖sys.C‖ * semigroupBoundOn sys.T τ * ‖x₀‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc ‖sys.C (sys.T.op s x₀)‖
      ≤ ‖sys.C‖ * ‖sys.T.op s x₀‖ := sys.C.le_opNorm _
    _ ≤ ‖sys.C‖ * (‖sys.T.op s‖ * ‖x₀‖) :=
        mul_le_mul_of_nonneg_left ((sys.T.op s).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖sys.C‖ * (semigroupBoundOn sys.T τ * ‖x₀‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (semigroup_op_norm_le_boundOn sys.T hs.1 hs.2) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖sys.C‖ * semigroupBoundOn sys.T τ * ‖x₀‖ := by ring

/-- Bounded linear finite-horizon observability operator
`Ψ_τ : H →L[ℝ] L²(0, τ; Y)`, `x₀ ↦ (s ↦ C (T(s) x₀))`. -/
def observabilityMap (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    H →L[ℝ] Lp Y 2 (volume.restrict (Icc 0 τ)) :=
  LinearMap.mkContinuous
    { toFun := fun x₀ ↦ (memLp_obsIntegrand sys x₀).toLp (fun s ↦ sys.C (sys.T.op s x₀))
      map_add' := fun x₁ x₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_obsIntegrand sys (x₁ + x₂)),
          MemLp.coeFn_toLp (memLp_obsIntegrand sys x₁),
          MemLp.coeFn_toLp (memLp_obsIntegrand sys x₂),
          Lp.coeFn_add ((memLp_obsIntegrand sys x₁).toLp _)
            ((memLp_obsIntegrand sys x₂).toLp _)] with s h12 h1 h2 hadd
        rw [h12, hadd, Pi.add_apply, h1, h2, map_add, map_add]
      map_smul' := fun c x₀ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_obsIntegrand sys (c • x₀)),
          MemLp.coeFn_toLp (memLp_obsIntegrand sys x₀),
          Lp.coeFn_smul c ((memLp_obsIntegrand sys x₀).toLp _)] with s hc h0 hsm
        rw [RingHom.id_apply, hc, hsm, Pi.smul_apply, h0, map_smul, map_smul] }
    (Real.sqrt τ * (‖sys.C‖ * semigroupBoundOn sys.T τ))
    (fun x₀ ↦ by
      have hle := norm_toLp_le_sqrt_mul hτ
        (mul_nonneg (mul_nonneg (norm_nonneg sys.C) (semigroupBoundOn_pos sys.T τ).le)
          (norm_nonneg x₀))
        (memLp_obsIntegrand sys x₀)
        (fun s hs ↦ by
          calc ‖sys.C (sys.T.op s x₀)‖
              ≤ ‖sys.C‖ * ‖sys.T.op s x₀‖ := sys.C.le_opNorm _
            _ ≤ ‖sys.C‖ * (‖sys.T.op s‖ * ‖x₀‖) :=
                mul_le_mul_of_nonneg_left ((sys.T.op s).le_opNorm _) (norm_nonneg _)
            _ ≤ ‖sys.C‖ * (semigroupBoundOn sys.T τ * ‖x₀‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (semigroup_op_norm_le_boundOn sys.T hs.1 hs.2) (norm_nonneg _))
                  (norm_nonneg _)
            _ = ‖sys.C‖ * semigroupBoundOn sys.T τ * ‖x₀‖ := by ring)
      exact hle.trans_eq (by ring))

lemma observabilityMap_ae_eq (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) (x₀ : H) :
    (observabilityMap sys hτ x₀ : ℝ → Y) =ᵐ[volume.restrict (Icc 0 τ)]
      fun s ↦ sys.C (sys.T.op s x₀) :=
  MemLp.coeFn_toLp (memLp_obsIntegrand sys x₀)

/-- Time-reversed observability operator `x₀ ↦ (s ↦ C (T(τ - s) x₀))`. -/
def revObservabilityMap (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    H →L[ℝ] Lp Y 2 (volume.restrict (Icc 0 τ)) :=
  (timeReverseL2.toContinuousLinearMap).comp (observabilityMap sys hτ)

/-- Time reversal preserves the `L²` observability norm pointwise. -/
theorem norm_revObservabilityMap (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) (x₀ : H) :
    ‖revObservabilityMap sys hτ x₀‖ = ‖observabilityMap sys hτ x₀‖ :=
  timeReverseL2.norm_map _

/-- Exact squared `L²` norm formula for the observability map. -/
theorem norm_sq_observabilityMap (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) (x₀ : H) :
    ‖observabilityMap sys hτ x₀‖ ^ 2 = ∫ s in (0 : ℝ)..τ, ‖sys.C (sys.T.op s x₀)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hτ,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine integral_congr_ae ?_
  filter_upwards [observabilityMap_ae_eq sys hτ x₀] with s hs
  rw [hs, real_inner_self_eq_norm_sq]

/-- **Exact Hilbert adjoint of the reachability operator**:
`(reachabilityMap sys hτ).adjoint = revObservabilityMap sys.dual hτ`. -/
@[main_result, folklore]
theorem reachabilityMap_adjoint (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    (reachabilityMap sys hτ).adjoint = revObservabilityMap sys.dual hτ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro φ u
  rw [L2.inner_def]
  have hpre : (fun s : ℝ ↦ τ - s) ⁻¹' Icc 0 τ = Icc 0 τ := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) τ).restrict_preimage
    (s := Icc 0 τ) measurableSet_Icc
  rw [hpre] at hmp
  have hobs_rev : (revObservabilityMap sys.dual hτ φ : ℝ → U) =ᵐ[volume.restrict (Icc 0 τ)]
      fun s ↦ sys.B.adjoint (sys.Tadj.op (τ - s) φ) := by
    have h1 := timeReverseL2_ae_eq (observabilityMap sys.dual hτ φ)
    have h2 := hmp.quasiMeasurePreserving.ae_eq_comp (observabilityMap_ae_eq sys.dual hτ φ)
    exact h1.trans h2
  have hlhs : ∫ s, ⟪(revObservabilityMap sys.dual hτ φ) s, u s⟫_ℝ ∂(volume.restrict (Icc 0 τ)) =
      ∫ s, ⟪φ, sys.T.op (τ - s) (sys.B (u s))⟫_ℝ ∂(volume.restrict (Icc 0 τ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hobs_rev, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    rw [hs, ContinuousLinearMap.adjoint_inner_left, sys.Tadj_eq (τ - s) (sub_nonneg.mpr hs_mem.2),
      ContinuousLinearMap.adjoint_inner_left]
  rw [hlhs]
  change _ = ⟪φ, ∫ s in (0 : ℝ)..τ, sys.T.op (τ - s) (sys.B (u s))⟫_ℝ
  rw [intervalIntegral.integral_of_le hτ,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  exact (innerSL ℝ φ).integral_comp_comm (integrableOn_reachIntegrand sys u)

/-- Exact norm identity between adjoint reachability and dual observability. -/
theorem norm_reachabilityMap_adjoint (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) (φ : H) :
    ‖(reachabilityMap sys hτ).adjoint φ‖ = ‖observabilityMap sys.dual hτ φ‖ := by
  rw [reachabilityMap_adjoint, norm_revObservabilityMap]

end InfDimSystem

section DualityAndHUM

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Approximate controllability iff dual approximate observability** on arbitrary real
Hilbert spaces: `DenseRange L_τ ↔ Injective Ψ_τ^dual`. -/
@[main_result, folklore]
theorem isApproxControllable_iff_dual_isApproxObservable
    (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    DenseRange (reachabilityMap sys hτ) ↔
      Function.Injective (observabilityMap sys.dual hτ) := by
  let L := reachabilityMap sys hτ
  have hker : ∀ φ : H, φ ∈ (LinearMap.range L.toLinearMap)ᗮ ↔ L.adjoint φ = 0 := fun φ ↦ by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      have h0 : ∀ u : Lp U 2 (volume.restrict (Icc 0 τ)), ⟪L.adjoint φ, u⟫_ℝ = 0 := fun u ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
        exact h (L u) ⟨u, rfl⟩
      exact inner_self_eq_zero.mp (h0 (L.adjoint φ))
    · rintro h _ ⟨u, rfl⟩
      change ⟪L u, φ⟫_ℝ = 0
      rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left L u φ, h, inner_zero_left]
  have hker_eq : ∀ φ : H, L.adjoint φ = 0 ↔ observabilityMap sys.dual hτ φ = 0 := fun φ ↦ by
    rw [← norm_eq_zero (a := L.adjoint φ),
      ← norm_eq_zero (a := observabilityMap sys.dual hτ φ),
      norm_reachabilityMap_adjoint]
  constructor
  · intro hd φ₁ φ₂ h
    apply sub_eq_zero.mp
    have hsub : observabilityMap sys.dual hτ (φ₁ - φ₂) = 0 := by rw [map_sub, h, sub_self]
    have horth : φ₁ - φ₂ ∈ (LinearMap.range L.toLinearMap)ᗮ :=
      (hker (φ₁ - φ₂)).mpr ((hker_eq (φ₁ - φ₂)).mpr hsub)
    have hzero_all : ∀ x : H, ⟪x, φ₁ - φ₂⟫_ℝ = 0 := fun x ↦ by
      have hc : Continuous (fun y : H ↦ ⟪y, φ₁ - φ₂⟫_ℝ) := continuous_id.inner continuous_const
      refine (isClosed_singleton.preimage hc).closure_subset_iff.mpr ?_ (hd x)
      rintro _ ⟨u, rfl⟩
      exact (Submodule.mem_orthogonal (LinearMap.range L.toLinearMap) (φ₁ - φ₂)).mp
        horth (L u) ⟨u, rfl⟩
    exact inner_self_eq_zero.mp (hzero_all (φ₁ - φ₂))
  · intro hinj x
    have horth_bot : (LinearMap.range L.toLinearMap).topologicalClosureᗮ = ⊥ := by
      ext φ
      simp only [Submodule.mem_bot]
      constructor
      · intro hφ
        have hφ' : φ ∈ (LinearMap.range L.toLinearMap)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          exact (Submodule.mem_orthogonal _ φ).mp hφ y (Submodule.le_topologicalClosure _ hy)
        exact hinj (by rw [map_zero]; exact (hker_eq φ).mp ((hker φ).mp hφ'))
      · rintro rfl; exact Submodule.zero_mem _
    have hcl : (LinearMap.range L.toLinearMap).topologicalClosure = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp horth_bot
    have hmem : x ∈ (LinearMap.range L.toLinearMap).topologicalClosure := hcl.symm ▸ trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, L] using hmem

/-- The self-adjoint positive semidefinite Lions HUM / controllability Gramian operator
`Λ_τ = L_τ ∘ L_τ† : H →L[ℝ] H`. -/
def humOperator (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) : H →L[ℝ] H :=
  (reachabilityMap sys hτ).comp (reachabilityMap sys hτ).adjoint

/-- Bilinear form associated with Lions' HUM operator: `(φ, ψ) ↦ ⟪φ, Λ_τ ψ⟫_ℝ`. -/
def humBilin (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) : H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ ⟪φ, humOperator sys hτ ψ⟫_ℝ
          map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c ψ ↦ by
            rw [RingHom.id_apply, map_smul, real_inner_smul_right, smul_eq_mul] }
      map_add' := fun φ₁ φ₂ ↦ by ext ψ; exact inner_add_left _ _ _
      map_smul' := fun c φ ↦ by ext ψ; exact real_inner_smul_left _ _ _ }
    ‖humOperator sys hτ‖
    (fun φ ψ ↦ (abs_real_inner_le_norm _ _).trans (by
      calc ‖φ‖ * ‖humOperator sys hτ ψ‖
          ≤ ‖φ‖ * (‖humOperator sys hτ‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left ((humOperator sys hτ).le_opNorm ψ) (norm_nonneg φ)
        _ = ‖humOperator sys hτ‖ * ‖φ‖ * ‖ψ‖ := by ring))

/-- Quadratic form of the HUM operator equals the squared dual observability norm. -/
theorem humOperator_inner_self (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) (φ : H) :
    ⟪φ, humOperator sys hτ φ⟫_ℝ = ‖observabilityMap sys.dual hτ φ‖ ^ 2 := by
  dsimp only [humOperator]
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, norm_reachabilityMap_adjoint]

/-- Self-adjointness of Lions' HUM operator. -/
theorem humOperator_isSelfAdjoint (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsSelfAdjoint (humOperator sys hτ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪reachabilityMap sys hτ ((reachabilityMap sys hτ).adjoint φ), ψ⟫_ℝ =
    ⟪φ, reachabilityMap sys hτ ((reachabilityMap sys hτ).adjoint ψ)⟫_ℝ
  calc ⟪reachabilityMap sys hτ ((reachabilityMap sys hτ).adjoint φ), ψ⟫_ℝ
      = ⟪(reachabilityMap sys hτ).adjoint φ, (reachabilityMap sys hτ).adjoint ψ⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪φ, reachabilityMap sys hτ ((reachabilityMap sys hτ).adjoint ψ)⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Coercivity of the HUM bilinear form is equivalent to dual exact observability. -/
theorem humBilin_isCoercive_iff_isExactObservable
    (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsCoercive (humBilin sys hτ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ φ : H, c * ‖φ‖ ≤ ‖observabilityMap sys.dual hτ φ‖ := by
  constructor
  · rintro ⟨μ, hμ, hco⟩
    refine ⟨Real.sqrt μ, Real.sqrt_pos.mpr hμ, fun φ ↦ ?_⟩
    have h1 : μ * ‖φ‖ ^ 2 ≤ ‖observabilityMap sys.dual hτ φ‖ ^ 2 := by
      have := hco φ
      change μ * ‖φ‖ * ‖φ‖ ≤ ⟪φ, humOperator sys hτ φ⟫_ℝ at this
      rw [humOperator_inner_self] at this
      linarith
    have hsq : (Real.sqrt μ * ‖φ‖) ^ 2 ≤ ‖observabilityMap sys.dual hτ φ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hμ.le]; exact h1
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · rintro ⟨c, hc, hobs⟩
    refine ⟨c ^ 2, sq_pos_of_pos hc, fun φ ↦ ?_⟩
    change c ^ 2 * ‖φ‖ * ‖φ‖ ≤ ⟪φ, humOperator sys hτ φ⟫_ℝ
    rw [humOperator_inner_self]
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg φ)) (hobs φ) 2
    rw [mul_pow] at hsq
    linarith

/-- **Lions' Hilbert Uniqueness Method (HUM) minimum-energy exact steering**:
under dual exact observability `c ‖φ‖ ≤ ‖Ψ_τ^dual φ‖`, Lax–Milgram constructs a unique
`φ* ∈ H` solving `Λ_τ φ* = x₁ - T(τ) x₀`, and the HUM control
`u* = L_τ† φ* = revObservabilityMap sys.dual hτ φ*` steers `x₀` to `x₁` at time `τ`
with minimal `L²(0, τ; U)` norm among all steering controls and satisfies the energy bound
`‖u*‖² ≤ c⁻² ‖x₁ - T(τ) x₀‖²`. -/
@[main_result, folklore]
theorem hum_minimum_energy_steering (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ)
    {c : ℝ} (hc : 0 < c)
    (hobs : ∀ φ : H, c * ‖φ‖ ≤ ‖observabilityMap sys.dual hτ φ‖) (x₀ x₁ : H) :
    ∃ (φStar : H) (uStar : Lp U 2 (volume.restrict (Icc 0 τ))),
      humOperator sys hτ φStar = x₁ - sys.T.op τ x₀ ∧
      uStar = revObservabilityMap sys.dual hτ φStar ∧
      sys.T.op τ x₀ + reachabilityMap sys hτ uStar = x₁ ∧
      ‖uStar‖ ^ 2 ≤ c⁻¹ ^ 2 * ‖x₁ - sys.T.op τ x₀‖ ^ 2 ∧
      ∀ u : Lp U 2 (volume.restrict (Icc 0 τ)),
        sys.T.op τ x₀ + reachabilityMap sys hτ u = x₁ → ‖uStar‖ ≤ ‖u‖ := by
  have hco : IsCoercive (humBilin sys hτ) :=
    (humBilin_isCoercive_iff_isExactObservable sys hτ).mpr ⟨c, hc, hobs⟩
  let d : H := x₁ - sys.T.op τ x₀
  let φStar : H := solutionOperator (humBilin sys hτ) hco (innerSL ℝ d)
  let uStar : Lp U 2 (volume.restrict (Icc 0 τ)) := (reachabilityMap sys hτ).adjoint φStar
  have hspec : ∀ ψ : H, ⟪φStar, humOperator sys hτ ψ⟫_ℝ = ⟪d, ψ⟫_ℝ := fun ψ ↦
    solutionOperator_spec (humBilin sys hτ) hco (innerSL ℝ d) ψ
  have hhum_eq : humOperator sys hτ φStar = d := by
    refine ext_inner_right ℝ fun ψ ↦ ?_
    have hsym : ⟪humOperator sys hτ φStar, ψ⟫_ℝ = ⟪φStar, humOperator sys hτ ψ⟫_ℝ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (humOperator_isSelfAdjoint sys hτ)) φStar ψ
    exact hsym.trans (hspec ψ)
  have hsteer : sys.T.op τ x₀ + reachabilityMap sys hτ uStar = x₁ := by
    have : reachabilityMap sys hτ uStar = d := hhum_eq
    rw [this]; dsimp only [d]; abel
  have hφ_norm : c ^ 2 * ‖φStar‖ ≤ ‖d‖ := by
    have h1 : c ^ 2 * ‖φStar‖ * ‖φStar‖ ≤ ⟪d, φStar⟫_ℝ := by
      rw [← hspec φStar, humOperator_inner_self]
      have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg φStar)) (hobs φStar) 2
      rw [mul_pow] at hsq; linarith
    have h2 : ⟪d, φStar⟫_ℝ ≤ ‖d‖ * ‖φStar‖ := real_inner_le_norm d φStar
    by_cases h0 : ‖φStar‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg d
    · have hp : 0 < ‖φStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have henergy : ‖uStar‖ ^ 2 ≤ c⁻¹ ^ 2 * ‖d‖ ^ 2 := by
    have hu_sq : ‖uStar‖ ^ 2 = ⟪d, φStar⟫_ℝ := by
      dsimp only [uStar]
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]
      exact (real_inner_comm _ _).trans (by
        rw [show reachabilityMap sys hτ ((reachabilityMap sys hτ).adjoint φStar) =
          humOperator sys hτ φStar from rfl, hhum_eq])
    calc ‖uStar‖ ^ 2
        = ⟪d, φStar⟫_ℝ := hu_sq
      _ ≤ ‖d‖ * ‖φStar‖ := real_inner_le_norm d φStar
      _ ≤ ‖d‖ * (c⁻¹ ^ 2 * ‖d‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg d)
          have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
          calc ‖φStar‖ = c⁻¹ ^ 2 * (c ^ 2 * ‖φStar‖) := by field_simp [hc.ne']
            _ ≤ c⁻¹ ^ 2 * ‖d‖ := mul_le_mul_of_nonneg_left hφ_norm (by positivity)
      _ = c⁻¹ ^ 2 * ‖d‖ ^ 2 := by ring
  refine ⟨φStar, uStar, hhum_eq, ?_, hsteer, henergy, ?_⟩
  · dsimp only [uStar]; rw [reachabilityMap_adjoint]
  · intro u hu
    have hdiff : reachabilityMap sys hτ (u - uStar) = 0 := by
      rw [map_sub]
      have h1 : reachabilityMap sys hτ u = d := by dsimp only [d]; exact eq_sub_of_add_eq' hu
      have h2 : reachabilityMap sys hτ uStar = d := by
        dsimp only [d]; exact eq_sub_of_add_eq' hsteer
      rw [h1, h2, sub_self]
    have horth : ⟪uStar, u - uStar⟫_ℝ = 0 := by
      dsimp only [uStar]
      rw [ContinuousLinearMap.adjoint_inner_left, hdiff, inner_zero_right]
    have hpyth : ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + ‖u - uStar‖ ^ 2 := by
      have hsplit : u = uStar + (u - uStar) := by abel
      conv_lhs => rw [hsplit, norm_add_sq_real]
      rw [horth]; ring
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖u - uStar‖]) (norm_nonneg u)

/-- **Infinite-dimensional exact controllability iff dual exact observability**
(Dolecki–Russell / Tucsnak–Weiss duality, with no `FiniteDimensional` assumption). -/
@[main_result, folklore]
theorem isExactControllable_iff_dual_isExactObservable
    (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    Function.Surjective (reachabilityMap sys hτ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ φ : H, c * ‖φ‖ ≤ ‖observabilityMap sys.dual hτ φ‖ := by
  constructor
  · intro hsurj
    obtain ⟨C, hC, hpre⟩ := (reachabilityMap sys hτ).exists_preimage_norm_le hsurj
    refine ⟨C⁻¹, inv_pos.mpr hC, fun φ ↦ ?_⟩
    obtain ⟨u, hu_eq, hu_le⟩ := hpre φ
    have hsq : ‖φ‖ ^ 2 ≤ C * ‖φ‖ * ‖observabilityMap sys.dual hτ φ‖ := by
      calc ‖φ‖ ^ 2
          = ⟪φ, φ⟫_ℝ := (real_inner_self_eq_norm_sq φ).symm
        _ = ⟪φ, reachabilityMap sys hτ u⟫_ℝ := by rw [hu_eq]
        _ = ⟪(reachabilityMap sys hτ).adjoint φ, u⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ ≤ ‖(reachabilityMap sys hτ).adjoint φ‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ ‖observabilityMap sys.dual hτ φ‖ * (C * ‖φ‖) := by
            rw [norm_reachabilityMap_adjoint]
            exact mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
        _ = C * ‖φ‖ * ‖observabilityMap sys.dual hτ φ‖ := by ring
    by_cases h0 : ‖φ‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hp : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : ‖φ‖ ≤ C * ‖observabilityMap sys.dual hτ φ‖ := by nlinarith
      calc C⁻¹ * ‖φ‖ ≤ C⁻¹ * (C * ‖observabilityMap sys.dual hτ φ‖) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hC.le)
        _ = ‖observabilityMap sys.dual hτ φ‖ := by field_simp [hC.ne']
  · rintro ⟨c, hc, hobs⟩ x₁
    obtain ⟨_, uStar, _, _, hsteer, _, _⟩ := hum_minimum_energy_steering sys hτ hc hobs 0 x₁
    exact ⟨uStar, by simpa only [map_zero, zero_add] using hsteer⟩

/-- **Infinite-dimensional null controllability iff dual final-state observability**
(Douglas' range-inclusion lemma in arbitrary real Hilbert spaces). -/
@[main_result, folklore]
theorem isNullControllable_iff_dual_finalStateObservable
    (sys : InfDimLTISystem H U Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    Set.range (sys.T.op τ) ⊆ Set.range (reachabilityMap sys hτ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ φ : H, c * ‖sys.Tadj.op τ φ‖ ≤ ‖observabilityMap sys.dual hτ φ‖ := by
  let A : H →L[ℝ] H := sys.T.op τ
  let L : Lp U 2 (volume.restrict (Icc 0 τ)) →L[ℝ] H := reachabilityMap sys hτ
  have hA_adj : A.adjoint = sys.Tadj.op τ := (sys.Tadj_eq τ hτ).symm
  constructor
  · intro hrange
    let K : Submodule ℝ (Lp U 2 (volume.restrict (Icc 0 τ))) := LinearMap.ker L.toLinearMap
    have : CompleteSpace K := (isClosed_singleton.preimage L.continuous).completeSpace_coe
    let Korth : Submodule ℝ (Lp U 2 (volume.restrict (Icc 0 τ))) := Kᗮ
    have : CompleteSpace Korth := (Submodule.isClosed_orthogonal K).completeSpace_coe
    let F : H × Korth →L[ℝ] H :=
      A.comp (ContinuousLinearMap.fst ℝ H Korth) -
        (L.comp Korth.subtypeL).comp (ContinuousLinearMap.snd ℝ H Korth)
    let E : Submodule ℝ (H × Korth) := LinearMap.ker F.toLinearMap
    have : CompleteSpace E := (isClosed_singleton.preimage F.continuous).completeSpace_coe
    let p₁ : E →L[ℝ] H := (ContinuousLinearMap.fst ℝ H Korth).comp E.subtypeL
    have hp₁_surj : Function.Surjective p₁ := by
      intro x
      obtain ⟨u, hu⟩ := hrange ⟨x, rfl⟩
      let u₀ : K := K.orthogonalProjectionOnto u
      have hmem_orth : u - u₀.val ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [inner_sub_right]
        have hproj := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w, hw⟩ u
        exact sub_eq_zero.mpr hproj.symm
      let u₁ : Korth := ⟨u - u₀.val, hmem_orth⟩
      have hLu₁ : L u₁.val = A x := by
        change L (u - u₀.val) = A x
        rw [map_sub, hu, show L u₀.val = 0 from u₀.property, sub_zero]
      have hmem : (x, u₁) ∈ E := by
        change F (x, u₁) = 0
        change A x - L u₁.val = 0
        rw [hLu₁, sub_self]
      exact ⟨⟨(x, u₁), hmem⟩, rfl⟩
    obtain ⟨C, hC, hpre⟩ := p₁.exists_preimage_norm_le hp₁_surj
    refine ⟨C⁻¹, inv_pos.mpr hC, fun φ ↦ ?_⟩
    obtain ⟨⟨⟨x, u₁⟩, hmem⟩, hpx, he_le⟩ := hpre (A.adjoint φ)
    change x = A.adjoint φ at hpx
    subst hpx
    have hLu₁ : L u₁.val = A (A.adjoint φ) := by
      have h0 : A (A.adjoint φ) - L u₁.val = 0 := hmem
      exact (sub_eq_zero.mp h0).symm
    have hu_le : ‖u₁.val‖ ≤ C * ‖A.adjoint φ‖ :=
      (le_max_right ‖A.adjoint φ‖ ‖u₁‖).trans he_le
    have hsq : ‖A.adjoint φ‖ ^ 2 ≤ C * ‖A.adjoint φ‖ * ‖L.adjoint φ‖ := by
      calc ‖A.adjoint φ‖ ^ 2
          = ⟪A.adjoint φ, A.adjoint φ⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪φ, A (A.adjoint φ)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A _ _
        _ = ⟪φ, L u₁.val⟫_ℝ := by rw [hLu₁]
        _ = ⟪L.adjoint φ, u₁.val⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left L _ _).symm
        _ ≤ ‖L.adjoint φ‖ * ‖u₁.val‖ := real_inner_le_norm _ _
        _ ≤ ‖L.adjoint φ‖ * (C * ‖A.adjoint φ‖) :=
            mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
        _ = C * ‖A.adjoint φ‖ * ‖L.adjoint φ‖ := by ring
    rw [← hA_adj, ← norm_reachabilityMap_adjoint sys hτ φ]
    by_cases h0 : ‖A.adjoint φ‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hp : 0 < ‖A.adjoint φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : ‖A.adjoint φ‖ ≤ C * ‖L.adjoint φ‖ := by nlinarith
      calc C⁻¹ * ‖A.adjoint φ‖ ≤ C⁻¹ * (C * ‖L.adjoint φ‖) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hC.le)
        _ = ‖L.adjoint φ‖ := by field_simp [hC.ne']
  · rintro ⟨c, hc, hobs⟩ _ ⟨x₀, rfl⟩
    have hobs' : ∀ φ : H, c * ‖A.adjoint φ‖ ≤ ‖L.adjoint φ‖ := fun φ ↦ by
      rw [hA_adj, norm_reachabilityMap_adjoint sys hτ φ]; exact hobs φ
    let P : Subspace ℝ (Lp U 2 (volume.restrict (Icc 0 τ))) := LinearMap.range L.adjoint.toLinearMap
    have hwd : ∀ φ₁ φ₂ : H, L.adjoint φ₁ = L.adjoint φ₂ →
        ⟪A.adjoint φ₁, x₀⟫_ℝ = ⟪A.adjoint φ₂, x₀⟫_ℝ := fun φ₁ φ₂ h ↦ by
      have h0 : ‖A.adjoint (φ₁ - φ₂)‖ = 0 := by
        have := hobs' (φ₁ - φ₂)
        rw [map_sub, map_sub, h, sub_self, norm_zero] at this
        rw [map_sub]
        exact le_antisymm (by nlinarith) (norm_nonneg _)
      have heq : A.adjoint φ₁ = A.adjoint φ₂ :=
        sub_eq_zero.mp (by rw [← map_sub]; exact norm_eq_zero.mp h0)
      rw [heq]
    let f₀ : P →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ⟪A.adjoint (Classical.choose w.property), x₀⟫_ℝ
        map_add' := fun w₁ w₂ ↦ by
          set φ₁ := Classical.choose w₁.property
          set φ₂ := Classical.choose w₂.property
          have h1 : L.adjoint φ₁ = w₁.val := Classical.choose_spec w₁.property
          have h2 : L.adjoint φ₂ = w₂.val := Classical.choose_spec w₂.property
          have hsum : L.adjoint (φ₁ + φ₂) = (w₁ + w₂).val := by rw [map_add, h1, h2]; rfl
          calc ⟪A.adjoint (Classical.choose (w₁ + w₂).property), x₀⟫_ℝ
              = ⟪A.adjoint (φ₁ + φ₂), x₀⟫_ℝ :=
                hwd _ _ ((Classical.choose_spec (w₁ + w₂).property).trans hsum.symm)
            _ = ⟪A.adjoint φ₁, x₀⟫_ℝ + ⟪A.adjoint φ₂, x₀⟫_ℝ := by rw [map_add, inner_add_left]
        map_smul' := fun r w ↦ by
          set φ := Classical.choose w.property
          have h1 : L.adjoint φ = w.val := Classical.choose_spec w.property
          have hsm : L.adjoint (r • φ) = (r • w).val := by rw [map_smul, h1]; rfl
          rw [RingHom.id_apply]
          calc ⟪A.adjoint (Classical.choose (r • w).property), x₀⟫_ℝ
              = ⟪A.adjoint (r • φ), x₀⟫_ℝ :=
                hwd _ _ ((Classical.choose_spec (r • w).property).trans hsm.symm)
            _ = r * ⟪A.adjoint φ, x₀⟫_ℝ := by rw [map_smul, real_inner_smul_left] }
    let f : StrongDual ℝ P := f₀.mkContinuous (c⁻¹ * ‖x₀‖) fun w ↦ by
      set φ := Classical.choose w.property
      have hspec : L.adjoint φ = w.val := Classical.choose_spec w.property
      change |⟪A.adjoint φ, x₀⟫_ℝ| ≤ c⁻¹ * ‖x₀‖ * ‖w.val‖
      calc |⟪A.adjoint φ, x₀⟫_ℝ|
          ≤ ‖A.adjoint φ‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (c⁻¹ * ‖L.adjoint φ‖) * ‖x₀‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x₀)
            calc ‖A.adjoint φ‖ = c⁻¹ * (c * ‖A.adjoint φ‖) := by field_simp [hc.ne']
              _ ≤ c⁻¹ * ‖L.adjoint φ‖ := mul_le_mul_of_nonneg_left (hobs' φ) (inv_nonneg.mpr hc.le)
        _ = c⁻¹ * ‖x₀‖ * ‖w.val‖ := by rw [hspec]; ring
    obtain ⟨g, hg_ext, _⟩ := exists_extension_norm_eq P f
    let u : Lp U 2 (volume.restrict (Icc 0 τ)) := (InnerProductSpace.toDual ℝ _).symm g
    refine ⟨u, ext_inner_right ℝ fun φ ↦ ?_⟩
    have hl : ⟪L u, φ⟫_ℝ = g (L.adjoint φ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact InnerProductSpace.toDual_symm_apply (E := Lp U 2 (volume.restrict (Icc 0 τ)))
        (x := L.adjoint φ) (y := g)
    have hr : g (L.adjoint φ) = ⟪A.adjoint φ, x₀⟫_ℝ := by
      rw [hg_ext ⟨L.adjoint φ, ⟨φ, rfl⟩⟩]
      exact hwd _ φ (Classical.choose_spec (⟨φ, rfl⟩ : ∃ ψ, L.adjoint ψ = L.adjoint φ))
    rw [hl, hr, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

end DualityAndHUM

end OptimizationDynamics.OptimalControl
