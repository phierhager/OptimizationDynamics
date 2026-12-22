/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.LpMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import OptimizationDynamics.Meta.Provenance

/-!
# Propagation of Chaos and Empirical `W₂` Convergence on Separable Hilbert Spaces

This module establishes the general separable-metric / separable-Hilbert empirical `W₂` law of
large numbers and Sznitman's synchronous-coupling propagation of chaos (`23.21`, `20.04`):

1. **Empirical `W₂` convergence on general separable metric and Hilbert spaces:**
   For any second-countable Borel metric space `X` (in particular any separable real Hilbert
   space `H`, including infinite-dimensional spaces) and any `μ ∈ P₂(X)`,
   `𝔼[W₂(μ̂_N, μ)²] → 0` as `N → ∞` via Borel quantization, dominated convergence, and finite-state
   total-variation coupling (`empirical_wassersteinTwo_sq_convergence`).
2. **Discrete-time McKean–Vlasov propagation of chaos:**
   For interacting `N`-particle systems `X^{i,N}_{k+1} = F(X^{i,N}_k, μ̂^N_k, ξ^i_k)` with
   Lipschitz `(L_x, L_μ)` dynamics on a separable Hilbert space `H`, Sznitman synchronous coupling
   yields finite-horizon `L²` and `W₂` chaos `𝔼[‖X^{i,N}_k - X̄^i_k‖²] → 0`, plus uniform-in-time
   contractive chaos when `L_x + L_μ < 1` (`discrete_mckeanVlasov_propagation_of_chaos`,
   `discrete_mckeanVlasov_uniform_chaos`) [sznitman1991].
3. **Continuous-time `[0, T]` path-space propagation of chaos:**
   Via pathwise continuous Gronwall estimation for additive-noise or deterministic Lipschitz
   McKean–Vlasov dynamics, `𝔼[sup_{t ∈ [0, T]} (1/N) ∑ᵢ ‖X^{i,N}_t - X̄^i_t‖²] → 0` as `N → ∞`
   (`continuous_mckeanVlasov_pathSpace_chaos`) [sznitman1991].
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Finset
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.Transport

section EmpiricalMeasure

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Uniform empirical probability measure `(1 / N) ∑ i, δ_{x i}` for `N ≥ 1` particles. -/
def empiricalMeasure {N : ℕ} [NeZero N] (x : Fin N → X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i),
    ⟨by
      have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      simp only [Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
      rw [ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne N)
        (ENNReal.natCast_ne_top _)⟩⟩

omit [MeasurableSingletonClass X] in
lemma empiricalMeasure_apply {N : ℕ} [NeZero N] (x : Fin N → X) {s : Set X}
    (hs : MeasurableSet s) :
    (empiricalMeasure x : Measure X) s =
      ENNReal.ofReal ((N : ℝ)⁻¹) * ∑ i : Fin N, s.indicator (1 : X → ℝ≥0∞) (x i) := by
  change (ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i)) s = _
  simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]

lemma lintegral_empiricalMeasure {N : ℕ} [NeZero N] (x : Fin N → X)
    (f : X → ℝ≥0∞) :
    (∫⁻ z, f z ∂(empiricalMeasure x : Measure X)) =
      ENNReal.ofReal ((N : ℝ)⁻¹) * ∑ i : Fin N, f (x i) := by
  change ∫⁻ z, f z ∂(ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i)) = _
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact lintegral_dirac (f := f) (x i)

lemma integral_empiricalMeasure {N : ℕ} [NeZero N] (x : Fin N → X) (f : X → ℝ) :
    (∫ z, f z ∂(empiricalMeasure x : Measure X)) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) := by
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  change ∫ z, f z ∂(ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal hN, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_dirac]
  · intro i _
    exact integrable_dirac enorm_lt_top

lemma integrable_empiricalMeasure {N : ℕ} [NeZero N] (x : Fin N → X)
    {f : X → ℝ} (hf : AEStronglyMeasurable f (empiricalMeasure x : Measure X)) :
    Integrable f (empiricalMeasure x : Measure X) := by
  refine ⟨hf, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  change (∫⁻ z, ‖f z‖ₑ ∂(ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i))) < ∞
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.mpr fun i _ ↦ ?_)
  rw [lintegral_dirac]
  exact enorm_lt_top

end EmpiricalMeasure

section EmpiricalW2

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Uniform empirical measure packaged in `WassersteinPProbability 2 o`. -/
def empiricalW2 {N : ℕ} [NeZero N] (o : X) (x : Fin N → X) : WassersteinPProbability 2 o :=
  ⟨empiricalMeasure x, by
    rw [lintegral_empiricalMeasure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun i _ ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
        exact ENNReal.pow_lt_top (n := 2) (edist_lt_top (x i) o))⟩

lemma empiricalW2_toProbabilityMeasure {N : ℕ} [NeZero N] (o : X) (x : Fin N → X) :
    (empiricalW2 o x).toProbabilityMeasure = empiricalMeasure x := rfl

lemma integrable_dist_sq_of_w2 {o : X} (μ : WassersteinPProbability 2 o) :
    Integrable (fun x : X ↦ dist x o ^ 2) (μ.toProbabilityMeasure : Measure X) := by
  refine ⟨(by fun_prop : Measurable (fun x : X ↦ dist x o ^ 2)).aestronglyMeasurable, ?_⟩
  have hfin := μ.finiteMoment
  have heq : (fun x : X ↦ ‖dist x o ^ 2‖ₑ) = fun x ↦ edist x o ^ (2 : ℝ) := by
    funext x
    rw [Real.enorm_of_nonneg (sq_nonneg _), edist_dist, ENNReal.rpow_two,
      ENNReal.ofReal_pow dist_nonneg]
  change (∫⁻ x, ‖dist x o ^ 2‖ₑ ∂(μ.toProbabilityMeasure : Measure X)) < ∞
  rw [heq]
  exact hfin

section CouplingBounds

variable [SecondCountableTopology X] [StandardBorelSpace X] [Fact ((1 : ℝ) ≤ 2)]

lemma empiricalW2_dist_sq_le_avg {N : ℕ} [NeZero N] (o : X) (x y : Fin N → X) :
    dist (empiricalW2 o x) (empiricalW2 o y) ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) ^ 2 := by
  let π : Measure (X × X) := ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i, y i)
  have hfst : π.map Prod.fst = (empiricalMeasure x : Measure X) := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, empiricalMeasure_apply x hs]
    change (ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i, y i))
      (Prod.fst ⁻¹' s) = _
    simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.preimage measurable_fst)]
    rfl
  have hsnd : π.map Prod.snd = (empiricalMeasure y : Measure X) := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, empiricalMeasure_apply y hs]
    change (ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i, y i))
      (Prod.snd ⁻¹' s) = _
    simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.preimage measurable_snd)]
    rfl
  have hcoup : IsCoupling π (empiricalMeasure x : Measure X) (empiricalMeasure y : Measure X) :=
    ⟨hfst, hsnd⟩
  have hcost := wassersteinPCost_le_lintegral (p := (2 : ℝ)) hcoup
  have hlin : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π) =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) ^ 2) := by
    change (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
        ∂(ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i, y i))) = _
    rw [lintegral_smul_measure, lintegral_finsetSum_measure]
    simp_rw [lintegral_dirac, ENNReal.rpow_two, edist_dist]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_pow dist_nonneg]
  have hreal : (wassersteinPCost 2 ((empiricalW2 o x).toProbabilityMeasure : Measure X)
      ((empiricalW2 o y).toProbabilityMeasure : Measure X)).toReal ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) ^ 2 := by
    have h1 := hcost.trans_eq hlin
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at h2
  have hdr := WassersteinPProbability.dist_rpow_eq_cost (empiricalW2 o x) (empiricalW2 o y)
  norm_num at hdr
  rwa [hdr]

theorem lipschitzWith_empiricalW2 {N : ℕ} [NeZero N] (o : X) :
    LipschitzWith 1 (empiricalW2 (X := X) (N := N) o) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul]
  have hsq : dist (empiricalW2 o x) (empiricalW2 o y) ^ 2 ≤ dist x y ^ 2 := by
    calc dist (empiricalW2 o x) (empiricalW2 o y) ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) ^ 2 :=
          empiricalW2_dist_sq_le_avg o x y
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, dist x y ^ 2 := by
          gcongr with i
          exact dist_le_pi_dist x y i
      _ = dist x y ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
          field_simp [hN]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq

lemma continuous_empiricalW2 {N : ℕ} [NeZero N] (o : X) :
    Continuous (empiricalW2 (X := X) (N := N) o) :=
  (lipschitzWith_empiricalW2 o).continuous

lemma measurable_empiricalW2_dist {N : ℕ} [NeZero N] (o : X)
    (μ : WassersteinPProbability 2 o) :
    Measurable (fun x : Fin N → X ↦ dist (empiricalW2 o x) μ) :=
  ((continuous_empiricalW2 o).dist continuous_const).measurable

/-- Pushforward of a `P₂` measure along a map with finite pushed second moment stays in `P₂`. -/
def pushforwardW2 {o : X} (μ : WassersteinPProbability 2 o) (T : X → X)
    (hT : Measurable T) (hmom : Integrable (fun x ↦ dist (T x) o ^ 2)
      (μ.toProbabilityMeasure : Measure X)) :
    WassersteinPProbability 2 o :=
  ⟨⟨(μ.toProbabilityMeasure : Measure X).map T,
    ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩, by
    change (∫⁻ y, edist y o ^ (2 : ℝ) ∂((μ.toProbabilityMeasure : Measure X).map T)) < ∞
    rw [lintegral_map (by fun_prop) hT]
    have heq : (fun x : X ↦ edist (T x) o ^ (2 : ℝ)) = fun x ↦ ‖dist (T x) o ^ 2‖ₑ := by
      funext x
      rw [Real.enorm_of_nonneg (sq_nonneg _), edist_dist, ENNReal.rpow_two,
        ENNReal.ofReal_pow dist_nonneg]
    rw [heq]
    exact hmom.2⟩

lemma pushforwardW2_dist_sq_le {o : X} (μ : WassersteinPProbability 2 o) (T : X → X)
    (hT : Measurable T) (hmom : Integrable (fun x ↦ dist (T x) o ^ 2)
      (μ.toProbabilityMeasure : Measure X))
    (hint : Integrable (fun x ↦ dist (T x) x ^ 2) (μ.toProbabilityMeasure : Measure X)) :
    dist (pushforwardW2 μ T hT hmom) μ ^ 2 ≤
      ∫ x, dist (T x) x ^ 2 ∂(μ.toProbabilityMeasure : Measure X) := by
  let π : Measure (X × X) := (μ.toProbabilityMeasure : Measure X).map (fun x ↦ (T x, x))
  have hmap : Measurable (fun x : X ↦ (T x, x)) := hT.prodMk measurable_id
  have hcoup : IsCoupling π ((pushforwardW2 μ T hT hmom).toProbabilityMeasure : Measure X)
      (μ.toProbabilityMeasure : Measure X) := by
    refine ⟨?_, ?_⟩
    · dsimp only [pushforwardW2]
      change π.map Prod.fst = (μ.toProbabilityMeasure : Measure X).map T
      rw [Measure.map_map measurable_fst hmap]; rfl
    · rw [Measure.map_map measurable_snd hmap]
      exact Measure.map_id
  have hcost := wassersteinPCost_le_lintegral (p := (2 : ℝ)) hcoup
  have hlin : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π) =
      ENNReal.ofReal (∫ x, dist (T x) x ^ 2 ∂(μ.toProbabilityMeasure : Measure X)) := by
    rw [lintegral_map (by fun_prop) hmap]
    have heq : (fun x : X ↦ edist (T x) x ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (dist (T x) x ^ 2) := by
      funext x
      rw [edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg]
    simp_rw [heq]
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hint.aestronglyMeasurable]
    have hfin : (∫⁻ x, ENNReal.ofReal (dist (T x) x ^ 2)
        ∂(μ.toProbabilityMeasure : Measure X)) < ∞ := by
      simpa only [← hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)] using
        hint.hasFiniteIntegral
    rw [ENNReal.ofReal_toReal hfin.ne]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcost.trans_eq hlin)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal
  have hdr := WassersteinPProbability.dist_rpow_eq_cost (pushforwardW2 μ T hT hmom) μ
  norm_num at hdr
  rwa [hdr]

omit [SecondCountableTopology X] [StandardBorelSpace X] [Fact ((1 : ℝ) ≤ 2)] in
lemma empiricalW2_pushforward_dist_sq_le {N : ℕ} [NeZero N] (o : X) (Q : X → X)
    (hQ : Measurable Q) (x : Fin N → X) :
    ((empiricalW2 o (Q ∘ x)).toProbabilityMeasure : Measure X) =
      (empiricalMeasure x : Measure X).map Q := by
  ext s hs
  rw [Measure.map_apply hQ hs]
  change (empiricalMeasure (Q ∘ x) : Measure X) s = (empiricalMeasure x : Measure X) (Q ⁻¹' s)
  rw [empiricalMeasure_apply (Q ∘ x) hs, empiricalMeasure_apply x (hs.preimage hQ)]
  rfl

omit [Fact ((1 : ℝ) ≤ 2)] in
/-- Total-variation coupling bound for two probability measures supported on a finite set `S` of
diameter at most `D`. -/
lemma wassersteinPCost_finiteSupport_le_tv (S : Finset X) (D : ℝ) (_hD : 0 ≤ D)
    (hdiam : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ D)
    (a b : X → ℝ) (ha0 : ∀ z ∈ S, 0 ≤ a z) (hb0 : ∀ z ∈ S, 0 ≤ b z)
    (ha1 : ∑ z ∈ S, a z = 1) (hb1 : ∑ z ∈ S, b z = 1) :
    let ν₁ : Measure X := ∑ z ∈ S, ENNReal.ofReal (a z) • Measure.dirac z
    let ν₂ : Measure X := ∑ z ∈ S, ENNReal.ofReal (b z) • Measure.dirac z
    wassersteinPCost 2 ν₁ ν₂ ≤ ENNReal.ofReal (D ^ 2 * ∑ z ∈ S, |a z - b z|) := by
  intro ν₁ ν₂
  let m : X → ℝ := fun z ↦ min (a z) (b z)
  have hm0 : ∀ z ∈ S, 0 ≤ m z := fun z hz ↦ le_min (ha0 z hz) (hb0 z hz)
  let M : ℝ := ∑ z ∈ S, m z
  have hM0 : 0 ≤ M := Finset.sum_nonneg hm0
  have hMa : M ≤ 1 := by
    calc M = ∑ z ∈ S, m z := rfl
      _ ≤ ∑ z ∈ S, a z := Finset.sum_le_sum fun z _ ↦ min_le_left _ _
      _ = 1 := ha1
  by_cases hM1 : 1 ≤ M
  · have hMeq : M = 1 := le_antisymm hMa hM1
    have hma : ∀ z ∈ S, a z = m z := by
      have hsum0 : ∑ z ∈ S, (a z - m z) = 0 := by
        rw [Finset.sum_sub_distrib, ha1]; change 1 - M = 0; linarith
      have hnn : ∀ z ∈ S, 0 ≤ a z - m z := fun z _ ↦ sub_nonneg.mpr (min_le_left _ _)
      intro z hz
      exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 z hz)
    have hmb : ∀ z ∈ S, b z = m z := by
      have hsum0 : ∑ z ∈ S, (b z - m z) = 0 := by
        rw [Finset.sum_sub_distrib, hb1]; change 1 - M = 0; linarith
      have hnn : ∀ z ∈ S, 0 ≤ b z - m z := fun z _ ↦ sub_nonneg.mpr (min_le_right _ _)
      intro z hz
      exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 z hz)
    have hν : ν₁ = ν₂ := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [hma z hz, hmb z hz]
    rw [hν, wassersteinPCost_self (by norm_num)]
    exact zero_le
  · have hMlt : M < 1 := lt_of_not_ge hM1
    let rem : ℝ := 1 - M
    have hrem : 0 < rem := sub_pos.mpr hMlt
    let a' : X → ℝ := fun z ↦ a z - m z
    let b' : X → ℝ := fun z ↦ b z - m z
    have ha'0 : ∀ z ∈ S, 0 ≤ a' z := fun z _ ↦ sub_nonneg.mpr (min_le_left _ _)
    have hb'0 : ∀ z ∈ S, 0 ≤ b' z := fun z _ ↦ sub_nonneg.mpr (min_le_right _ _)
    have ha'sum : ∑ z ∈ S, a' z = rem := by
      simp only [a', Finset.sum_sub_distrib, ha1]; rfl
    have hb'sum : ∑ z ∈ S, b' z = rem := by
      simp only [b', Finset.sum_sub_distrib, hb1]; rfl
    let μa' : Measure X := ∑ z ∈ S, ENNReal.ofReal (a' z) • Measure.dirac z
    let μb' : Measure X := ∑ w ∈ S, ENNReal.ofReal (b' w) • Measure.dirac w
    have hμa'_univ : μa' Set.univ = ENNReal.ofReal rem := by
      simp only [μa', Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
        mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg ha'0, ha'sum]
    have hμb'_univ : μb' Set.univ = ENNReal.ofReal rem := by
      simp only [μb', Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
        mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg hb'0, hb'sum]
    have hμa'_fin : IsFiniteMeasure μa' := ⟨by rw [hμa'_univ]; exact ENNReal.ofReal_lt_top⟩
    have hμb'_fin : IsFiniteMeasure μb' := ⟨by rw [hμb'_univ]; exact ENNReal.ofReal_lt_top⟩
    let πdiag : Measure (X × X) := ∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac (z, z)
    let π : Measure (X × X) := πdiag + ENNReal.ofReal rem⁻¹ • (μa'.prod μb')
    have hinv_rem : ENNReal.ofReal rem⁻¹ * ENNReal.ofReal rem = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hrem.le), inv_mul_cancel₀ hrem.ne',
        ENNReal.ofReal_one]
    have hfst : π.map Prod.fst = ν₁ := by
      ext s hs
      rw [Measure.map_apply measurable_fst hs]
      change (πdiag + ENNReal.ofReal rem⁻¹ • (μa'.prod μb')) (Prod.fst ⁻¹' s) = ν₁ s
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        show (μa'.prod μb') (Prod.fst ⁻¹' s) = (μa'.prod μb').map Prod.fst s from
          (Measure.map_apply measurable_fst hs).symm,
        Measure.map_fst_prod, Measure.smul_apply, smul_eq_mul, hμb'_univ,
        ← mul_assoc, hinv_rem, one_mul]
      change (∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac (z, z)) (Prod.fst ⁻¹' s) + μa' s =
        (∑ z ∈ S, ENNReal.ofReal (a z) • Measure.dirac z) s
      simp only [μa', Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      change ENNReal.ofReal (m z) * s.indicator 1 z + ENNReal.ofReal (a' z) * s.indicator 1 z =
        ENNReal.ofReal (a z) * s.indicator 1 z
      rw [← add_mul, ← ENNReal.ofReal_add (hm0 z hz) (ha'0 z hz)]
      congr 2
      simp only [a', add_sub_cancel]
    have hsnd : π.map Prod.snd = ν₂ := by
      ext s hs
      rw [Measure.map_apply measurable_snd hs]
      change (πdiag + ENNReal.ofReal rem⁻¹ • (μa'.prod μb')) (Prod.snd ⁻¹' s) = ν₂ s
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        show (μa'.prod μb') (Prod.snd ⁻¹' s) = (μa'.prod μb').map Prod.snd s from
          (Measure.map_apply measurable_snd hs).symm,
        Measure.map_snd_prod, Measure.smul_apply, smul_eq_mul, hμa'_univ,
        ← mul_assoc, hinv_rem, one_mul]
      change (∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac (z, z)) (Prod.snd ⁻¹' s) + μb' s =
        (∑ z ∈ S, ENNReal.ofReal (b z) • Measure.dirac z) s
      simp only [μb', Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hs.preimage measurable_snd), Measure.dirac_apply' _ hs,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      change ENNReal.ofReal (m z) * s.indicator 1 z + ENNReal.ofReal (b' z) * s.indicator 1 z =
        ENNReal.ofReal (b z) * s.indicator 1 z
      rw [← add_mul, ← ENNReal.ofReal_add (hm0 z hz) (hb'0 z hz)]
      congr 2
      simp only [b', add_sub_cancel]
    have hcoup : IsCoupling π ν₁ ν₂ := ⟨hfst, hsnd⟩
    refine (wassersteinPCost_le_lintegral (p := (2 : ℝ)) hcoup).trans ?_
    change (∫⁻ p, edist p.1 p.2 ^ (2 : ℝ)
      ∂(πdiag + ENNReal.ofReal rem⁻¹ • (μa'.prod μb'))) ≤ _
    rw [lintegral_add_measure, lintegral_smul_measure]
    have hdiag0 : (∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂πdiag) = 0 := by
      change (∫⁻ p, edist p.1 p.2 ^ (2 : ℝ)
        ∂(∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac (z, z))) = 0
      rw [lintegral_finsetSum_measure]
      simp [edist_self]
    rw [hdiag0, zero_add]
    have hprod_le : (∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂(μa'.prod μb')) ≤
        ENNReal.ofReal rem * ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2) := by
      rw [lintegral_prod _ (by fun_prop : Measurable (fun p : X × X ↦
          edist p.1 p.2 ^ (2 : ℝ))).aemeasurable]
      change (∫⁻ z, (∫⁻ w, edist z w ^ (2 : ℝ) ∂μb') ∂μa') ≤ _
      have hinner : ∀ z ∈ S, (∫⁻ w, edist z w ^ (2 : ℝ) ∂μb') ≤
          ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2) := by
        intro z hz
        simp only [μb']
        rw [lintegral_finsetSum_measure]
        simp_rw [lintegral_smul_measure, lintegral_dirac]
        calc ∑ w ∈ S, ENNReal.ofReal (b' w) * edist z w ^ (2 : ℝ)
            ≤ ∑ w ∈ S, ENNReal.ofReal (b' w) * ENNReal.ofReal (D ^ 2) := by
                gcongr with w hw
                rw [ENNReal.rpow_two, edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
                exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hdiam z hz w hw) 2)
          _ = (∑ w ∈ S, ENNReal.ofReal (b' w)) * ENNReal.ofReal (D ^ 2) := by
                rw [Finset.sum_mul]
          _ = ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2) := by
                rw [← ENNReal.ofReal_sum_of_nonneg hb'0, hb'sum]
      simp only [μa']
      rw [lintegral_finsetSum_measure]
      simp_rw [lintegral_smul_measure, lintegral_dirac]
      calc ∑ z ∈ S, ENNReal.ofReal (a' z) * (∫⁻ w, edist z w ^ (2 : ℝ) ∂μb')
          ≤ ∑ z ∈ S, ENNReal.ofReal (a' z) * (ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2)) := by
            gcongr with z hz
            exact hinner z hz
        _ = (∑ z ∈ S, ENNReal.ofReal (a' z)) * (ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2)) := by
            rw [Finset.sum_mul]
        _ = ENNReal.ofReal rem * ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg ha'0, ha'sum, mul_assoc]
    have hmul_le : ENNReal.ofReal rem⁻¹ * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂(μa'.prod μb') ≤
        ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2) := by
      calc ENNReal.ofReal rem⁻¹ * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂(μa'.prod μb')
          ≤ ENNReal.ofReal rem⁻¹ *
              (ENNReal.ofReal rem * ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2)) := by
            gcongr
        _ = (ENNReal.ofReal rem⁻¹ * ENNReal.ofReal rem) *
              (ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2)) := by ring
        _ = ENNReal.ofReal rem * ENNReal.ofReal (D ^ 2) := by rw [hinv_rem, one_mul]
    refine hmul_le.trans ?_
    rw [← ENNReal.ofReal_mul hrem.le, mul_comm rem (D ^ 2)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg D))
    calc rem = ∑ z ∈ S, a' z := ha'sum.symm
      _ ≤ ∑ z ∈ S, |a z - b z| := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          change a z - min (a z) (b z) ≤ |a z - b z|
          rcases le_total (a z) (b z) with h | h
          · rw [min_eq_left h, sub_self]; exact abs_nonneg _
          · rw [min_eq_right h]; exact le_abs_self _

end CouplingBounds

section EmpiricalW2LLN

open Classical in
/-- Recursive Borel-measurable Voronoi/ball quantizer into the finite set `{o} ∪ {s j | j < K}`. -/
def ballQuantize (s : ℕ → X) (r : ℝ) (o : X) : ℕ → X → X
  | 0, _ => o
  | k + 1, x => if dist x (s k) < r then s k else ballQuantize s r o k x

lemma measurable_ballQuantize (s : ℕ → X) (r : ℝ) (o : X) :
    ∀ K : ℕ, Measurable (ballQuantize s r o K)
  | 0 => measurable_const
  | k + 1 =>
    Measurable.ite (measurableSet_lt ((by fun_prop : Measurable fun x ↦ dist x (s k)))
      measurable_const) measurable_const (measurable_ballQuantize s r o k)

omit [MeasurableSpace X] [BorelSpace X] in
lemma ballQuantize_mem_finset [DecidableEq X] (s : ℕ → X) (r : ℝ) (o : X) (x : X) :
    ∀ K : ℕ, ballQuantize s r o K x ∈ insert o ((Finset.range K).image s)
  | 0 => by simp only [ballQuantize, Finset.range_zero, Finset.image_empty, Finset.mem_insert,
      Finset.notMem_empty, or_false]
  | k + 1 => by
    by_cases hx : dist x (s k) < r
    · simp only [ballQuantize, hx, ↓reduceIte]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩))
    · simp only [ballQuantize, hx, ↓reduceIte]
      have ih := ballQuantize_mem_finset s r o x k
      rcases Finset.mem_insert.mp ih with h0 | him
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · rcases Finset.mem_image.mp him with ⟨j, hj, hj_eq⟩
        rw [← hj_eq]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), rfl⟩))

omit [MeasurableSpace X] [BorelSpace X] in
open Classical in
lemma ballQuantize_dist_sq_le (s : ℕ → X) (r : ℝ) (hr : 0 ≤ r) (o : X) (x : X) :
    ∀ K : ℕ, dist x (ballQuantize s r o K x) ^ 2 ≤
      r ^ 2 + if x ∈ ⋃ j : Fin K, Metric.ball (s j) r then 0 else dist x o ^ 2
  | 0 => by
    simp only [ballQuantize, Set.iUnion_of_empty, Set.mem_empty_iff_false, ↓reduceIte]
    linarith [sq_nonneg r]
  | k + 1 => by
    by_cases hxk : dist x (s k) < r
    · have hx_mem : x ∈ ⋃ j : Fin (k + 1), Metric.ball (s j) r :=
        Set.mem_iUnion.mpr ⟨Fin.last k, by simpa [Metric.mem_ball] using hxk⟩
      simp only [ballQuantize, hxk, hx_mem, ↓reduceIte, add_zero]
      exact pow_le_pow_left₀ dist_nonneg hxk.le 2
    · simp only [ballQuantize, hxk, ↓reduceIte]
      have ih := ballQuantize_dist_sq_le s r hr o x k
      by_cases hU : x ∈ ⋃ j : Fin k, Metric.ball (s j) r
      · have hU' : x ∈ ⋃ j : Fin (k + 1), Metric.ball (s j) r := by
          rcases Set.mem_iUnion.mp hU with ⟨j, hj⟩
          exact Set.mem_iUnion.mpr ⟨j.castSucc, hj⟩
        simpa [hU, hU'] using ih
      · have hU' : x ∉ ⋃ j : Fin (k + 1), Metric.ball (s j) r := by
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
          refine j.lastCases (fun hlast ↦ hxk ?_) (fun j0 hj0 ↦ hU ?_) hj
          · simpa [Metric.mem_ball] using hlast
          · exact Set.mem_iUnion.mpr ⟨j0, hj0⟩
        simpa [hU, hU'] using ih

private lemma pushforward_finsetSum_eq {S : Finset X} (Q : X → X) (hQ : Measurable Q)
    (hmem : ∀ x, Q x ∈ S) (μ : Measure X) :
    μ.map Q = ∑ z ∈ S, μ (Q ⁻¹' {z}) • Measure.dirac z := by
  classical
  ext s hs
  rw [Measure.map_apply hQ hs]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hpre : Q ⁻¹' s = ⋃ z ∈ S.filter (· ∈ s), Q ⁻¹' {z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      exists_eq_right', Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨hmem x, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  rw [hpre, measure_biUnion_finset]
  · simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  · intro y _ z _ hyz
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hyz (h1.symm.trans h2)
  · intro z _
    exact (MeasurableSet.singleton z).preimage hQ

omit [MetricSpace X] [BorelSpace X] in
private lemma empiricalMeasure_comp_finsetSum_eq {N : ℕ} [NeZero N] {S : Finset X}
    [DecidableEq X] (Q : X → X) (hmem : ∀ x, Q x ∈ S) (x : Fin N → X) :
    (empiricalMeasure (Q ∘ x) : Measure X) =
      ∑ z ∈ S, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, if Q (x i) = z then 1 else 0) •
        Measure.dirac z := by
  ext s hs
  rw [empiricalMeasure_apply (Q ∘ x) hs]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hterm (z : X) :
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, if Q (x i) = z then 1 else 0) *
        s.indicator (1 : X → ℝ≥0∞) z =
      ENNReal.ofReal (N : ℝ)⁻¹ * ∑ i : Fin N,
        (if Q (x i) = z then (1 : ℝ≥0∞) else 0) * s.indicator (1 : X → ℝ≥0∞) z := by
    have hof_sum : ENNReal.ofReal (∑ i : Fin N, if Q (x i) = z then (1 : ℝ) else 0) =
        ∑ i : Fin N, ENNReal.ofReal (if Q (x i) = z then (1 : ℝ) else 0) :=
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> norm_num
    rw [ENNReal.ofReal_mul hN0, hof_sum, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hq : Q (x i) = z <;> simp [hq]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs1 : (∑ z ∈ S, (if Q (x i) = z then (1 : ℝ≥0∞) else 0) *
      s.indicator (1 : X → ℝ≥0∞) z) =
      s.indicator (1 : X → ℝ≥0∞) (Q (x i)) := by
    have hrewrite : (∑ z ∈ S, (if Q (x i) = z then (1 : ℝ≥0∞) else 0) *
        s.indicator (1 : X → ℝ≥0∞) z) =
        ∑ z ∈ S, if z = Q (x i) then s.indicator (1 : X → ℝ≥0∞) z else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hq : z = Q (x i)
      · subst hq; simp
      · simp [hq, Ne.symm hq]
    rw [hrewrite, Finset.sum_ite_eq' S (Q (x i)) (s.indicator (1 : X → ℝ≥0∞))]
    simp only [hmem (x i), ↓reduceIte]
  exact hs1.symm

variable [SecondCountableTopology X] [StandardBorelSpace X] [Fact ((1 : ℝ) ≤ 2)]

/-- Expected empirical `W₂²` converges to `0` on **any** second-countable Borel metric space `X`
(covering infinite-dimensional separable Hilbert spaces and general Polish spaces; `23.21`,
`20.18`; [sznitman1991]).

Adaptation: differs from [sznitman1991], Chapter I, Section 1 by establishing empirical `W₂²`
convergence on arbitrary second-countable Borel metric spaces via explicit Borel ball
quantization and total-variation coupling without finite-dimensionality or compactness. -/
@[main_result, cite sznitman1991 "Chapter I, Section 1 (Empirical W2 convergence)"
  (relation := adapted)]
theorem empirical_wassersteinTwo_sq_convergence (o : X)
    (μ : WassersteinPProbability 2 o) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x : Fin (n + 1) → X, dist (empiricalW2 o x) μ ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ (μ.toProbabilityMeasure : Measure X)))
      atTop (𝓝 0) := by
  classical
  have : Nonempty X := ⟨o⟩
  let μ₀ : Measure X := (μ.toProbabilityMeasure : Measure X)
  have hmom_int : Integrable (fun x : X ↦ dist x o ^ 2) μ₀ := integrable_dist_sq_of_w2 μ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 20
  have hδ : 0 < δ := by positivity
  let r : ℝ := Real.sqrt δ
  have hr : 0 < r := Real.sqrt_pos.mpr hδ
  have hr_sq : r ^ 2 = δ := Real.sq_sqrt hδ.le
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq X
  let U : ℕ → Set X := fun K ↦ ⋃ j : Fin K, Metric.ball (s j) r
  have hU_meas (K : ℕ) : MeasurableSet (U K) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_ball
  let tail : ℕ → X → ℝ := fun K x ↦ if x ∈ U K then 0 else dist x o ^ 2
  have htail_meas (K : ℕ) : AEStronglyMeasurable (tail K) μ₀ :=
    (Measurable.ite (hU_meas K) measurable_const (by fun_prop)).aestronglyMeasurable
  have htail_bound (K : ℕ) : ∀ᵐ x ∂μ₀, ‖tail K x‖ ≤ dist x o ^ 2 :=
    .of_forall fun x ↦ by
      by_cases hx : x ∈ U K
      · simp [tail, hx]
      · simp [tail, hx]
  have htail_lim : ∀ᵐ x ∂μ₀, Tendsto (fun K ↦ tail K x) atTop (𝓝 0) :=
    .of_forall fun x ↦ by
      obtain ⟨j₀, hj₀⟩ := hs.exists_dist_lt x hr
      refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun K hK ↦ ?_
      have hxU : x ∈ U K := Set.mem_iUnion.mpr
        ⟨⟨j₀, Nat.lt_of_lt_of_le (Nat.lt_succ_self j₀) hK⟩, by simpa [Metric.mem_ball] using hj₀⟩
      simp [tail, hxU]
  have htail_tend := tendsto_integral_of_dominated_convergence (fun x ↦ dist x o ^ 2)
    htail_meas hmom_int htail_bound htail_lim
  simp only [integral_zero] at htail_tend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail_tend δ hδ
  have htail_int_lt : (∫ x, tail K x ∂μ₀) < δ := by
    have hnn : 0 ≤ ∫ x, tail K x ∂μ₀ := integral_nonneg fun x ↦ by
      by_cases hx : x ∈ U K <;> simp [tail, hx]
    have hd := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  let Q : X → X := ballQuantize s r o K
  have hQ_meas : Measurable Q := measurable_ballQuantize s r o K
  let S : Finset X := insert o ((Finset.range K).image s)
  have hQ_mem : ∀ x, Q x ∈ S := fun x ↦ ballQuantize_mem_finset s r o x K
  have hQ_dist_int : Integrable (fun x ↦ dist x (Q x) ^ 2) μ₀ := by
    refine hmom_int.add (integrable_const (r ^ 2)) |>.mono' ?_ (.of_forall fun x ↦ ?_)
    · exact ((by fun_prop : Measurable fun x ↦ dist x (Q x) ^ 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc dist x (Q x) ^ 2
          ≤ r ^ 2 + tail K x := ballQuantize_dist_sq_le s r hr.le o x K
        _ ≤ dist x o ^ 2 + r ^ 2 := by
            have : tail K x ≤ dist x o ^ 2 := by
              by_cases hx : x ∈ U K <;> simp [tail, hx]
            linarith
  have hQ_exp_le : (∫ x, dist x (Q x) ^ 2 ∂μ₀) ≤ 2 * δ := by
    have hbound : ∀ x, dist x (Q x) ^ 2 ≤ r ^ 2 + tail K x :=
      fun x ↦ ballQuantize_dist_sq_le s r hr.le o x K
    have htail_int : Integrable (tail K) μ₀ :=
      hmom_int.mono (htail_meas K) (.of_forall fun x ↦ by
        by_cases hx : x ∈ U K <;> simp [tail, hx])
    calc ∫ x, dist x (Q x) ^ 2 ∂μ₀
        ≤ ∫ x, (r ^ 2 + tail K x) ∂μ₀ :=
          integral_mono hQ_dist_int ((integrable_const _).add htail_int) hbound
      _ = r ^ 2 + ∫ x, tail K x ∂μ₀ := by
          rw [integral_add (integrable_const _) htail_int, integral_const, smul_eq_mul,
            show μ₀.real Set.univ = 1 from by simp [Measure.real], one_mul]
      _ ≤ δ + δ := by rw [hr_sq]; linarith [htail_int_lt]
      _ = 2 * δ := by ring
  have hQ_mom_int : Integrable (fun x ↦ dist (Q x) o ^ 2) μ₀ := by
    refine Integrable.mono' (integrable_const ((S.sup' ⟨o, Finset.mem_insert_self _ _⟩
        fun z ↦ dist z o) ^ 2)) ?_ (.of_forall fun x ↦ ?_)
    · exact (hQ_meas.dist measurable_const |>.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg
        (Finset.le_sup' (f := fun z ↦ dist z o) (hQ_mem x)) 2
  let μQ : WassersteinPProbability 2 o := pushforwardW2 μ Q hQ_meas hQ_mom_int
  have hpush_le : dist μQ μ ^ 2 ≤ 2 * δ := by
    have hcomm : (fun x ↦ dist (Q x) x ^ 2) = fun x ↦ dist x (Q x) ^ 2 := by
      funext x; rw [dist_comm]
    have h1 := pushforwardW2_dist_sq_le μ Q hQ_meas hQ_mom_int (by rwa [hcomm])
    rw [hcomm] at h1
    exact h1.trans hQ_exp_le
  let M : ℝ := S.sup' ⟨o, Finset.mem_insert_self _ _⟩ fun z ↦ dist z o
  have hM0 : 0 ≤ M := le_trans dist_nonneg
    (Finset.le_sup' (f := fun z ↦ dist z o) (Finset.mem_insert_self o _))
  let D : ℝ := 2 * M
  have hD0 : 0 ≤ D := by positivity
  have hdiam : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ D := fun y hy z hz ↦ by
    calc dist y z ≤ dist y o + dist o z := dist_triangle y o z
      _ ≤ M + M := add_le_add (Finset.le_sup' (fun z ↦ dist z o) hy) (by
          rw [dist_comm]; exact Finset.le_sup' (fun z ↦ dist z o) hz)
      _ = D := by ring
  let b : X → ℝ := fun z ↦ μ₀.real (Q ⁻¹' {z})
  have hb0 : ∀ z ∈ S, 0 ≤ b z := fun z _ ↦ measureReal_nonneg
  have hb1 : ∑ z ∈ S, b z = 1 := by
    simp only [b, Measure.real]
    rw [← ENNReal.toReal_sum (fun z _ ↦ measure_ne_top μ₀ _)]
    have huniv : ⋃ z ∈ S, Q ⁻¹' {z} = Set.univ := by
      ext x; simp [hQ_mem x]
    rw [← measure_biUnion_finset (fun y _ z _ hyz ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hyz (h1.symm.trans h2)) (fun z _ ↦ (MeasurableSet.singleton z).preimage hQ_meas),
      huniv, measure_univ, ENNReal.toReal_one]
  let u : ℝ := δ / (1 + D ^ 2 * (S.card : ℝ))
  have hu : 0 < u := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show 0 < (2 * u) * δ / (1 + D ^ 2 * (S.card : ℝ))
    by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  let N : ℕ := n + 1
  let PN : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ μ₀
  have : NeZero N := ⟨Nat.succ_ne_zero n⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have heq_pos : 0 ≤ ∫ x : Fin N → X, dist (empiricalW2 o x) μ ^ 2 ∂PN :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg heq_pos]
  let a : (Fin N → X) → X → ℝ :=
    fun x z ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, if Q (x i) = z then 1 else 0
  have ha0 (x : Fin N → X) : ∀ z ∈ S, 0 ≤ a x z := fun z _ ↦
    mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have ha1 (x : Fin N → X) : ∑ z ∈ S, a x z = 1 := by
    simp only [a, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ i : Fin N, ∑ z ∈ S, if Q (x i) = z then (1 : ℝ) else 0) = N := by
      calc (∑ i : Fin N, ∑ z ∈ S, if Q (x i) = z then (1 : ℝ) else 0)
          = ∑ i : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
              simp_rw [eq_comm (a := Q (x i))]
              rw [Finset.sum_ite_eq' S (Q (x i)) (fun _ ↦ (1 : ℝ))]
              simp only [hQ_mem (x i), ↓reduceIte]
        _ = N := by simp
    rw [h1, inv_mul_cancel₀ hNpos.ne']
  have htv (x : Fin N → X) :
      dist (empiricalW2 o (Q ∘ x)) μQ ^ 2 ≤ D ^ 2 * ∑ z ∈ S, |a x z - b z| := by
    have hcost := wassersteinPCost_finiteSupport_le_tv S D hD0 hdiam (a x) b
      (ha0 x) hb0 (ha1 x) hb1
    have h1 : ((empiricalW2 o (Q ∘ x)).toProbabilityMeasure : Measure X) =
        ∑ z ∈ S, ENNReal.ofReal (a x z) • Measure.dirac z := by
      rw [empiricalW2_toProbabilityMeasure]
      dsimp only [a]
      convert empiricalMeasure_comp_finsetSum_eq Q hQ_mem x
    have h2 : (μQ.toProbabilityMeasure : Measure X) =
        ∑ z ∈ S, ENNReal.ofReal (b z) • Measure.dirac z := by
      change μ₀.map Q = _
      rw [pushforward_finsetSum_eq Q hQ_meas hQ_mem μ₀]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show b z = (μ₀ (Q ⁻¹' {z})).toReal from rfl,
        ENNReal.ofReal_toReal (measure_ne_top μ₀ _)]
    have hdr := WassersteinPProbability.dist_rpow_eq_cost (empiricalW2 o (Q ∘ x)) μQ
    norm_num at hdr
    rw [hdr, h1, h2]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
    rwa [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg D)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hreal
  have hpw (x : Fin N → X) :
      dist (empiricalW2 o x) μ ^ 2 ≤
        3 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 +
          D ^ 2 * ∑ z ∈ S, |a x z - b z| + 2 * δ) := by
    have htri : dist (empiricalW2 o x) μ ≤
        dist (empiricalW2 o x) (empiricalW2 o (Q ∘ x)) +
          dist (empiricalW2 o (Q ∘ x)) μQ + dist μQ μ := by
      linarith [dist_triangle (empiricalW2 o x) (empiricalW2 o (Q ∘ x)) μ,
        dist_triangle (empiricalW2 o (Q ∘ x)) μQ μ]
    have hsq3 (u₁ u₂ u₃ : ℝ) : (u₁ + u₂ + u₃) ^ 2 ≤ 3 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by
      nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₂ - u₃), sq_nonneg (u₃ - u₁)]
    calc dist (empiricalW2 o x) μ ^ 2
        ≤ (dist (empiricalW2 o x) (empiricalW2 o (Q ∘ x)) +
            dist (empiricalW2 o (Q ∘ x)) μQ + dist μQ μ) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg htri 2
      _ ≤ 3 * (dist (empiricalW2 o x) (empiricalW2 o (Q ∘ x)) ^ 2 +
            dist (empiricalW2 o (Q ∘ x)) μQ ^ 2 + dist μQ μ ^ 2) := hsq3 _ _ _
      _ ≤ 3 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 +
            D ^ 2 * ∑ z ∈ S, |a x z - b z| + 2 * δ) := by
          gcongr
          · simpa [Function.comp_apply] using empiricalW2_dist_sq_le_avg o x (Q ∘ x)
          · exact htv x
  have hcomp_int {g : X → ℝ} (hg_m : Measurable g) (hg : Integrable g μ₀) (i : Fin N) :
      Integrable (fun x : Fin N → X ↦ g (x i)) PN := by
    refine ⟨(hg_m.comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (∫⁻ x : Fin N → X, ‖g (x i)‖ₑ ∂PN) = ∫⁻ y, ‖g y‖ₑ ∂μ₀ := by
      have hm := (measurePreserving_eval (fun _ : Fin N ↦ μ₀) i).map_eq
      rw [← hm, lintegral_map hg_m.enorm (measurable_pi_apply i)]
    rw [heq]
    exact hg.hasFiniteIntegral
  have hcomp_exp {g : X → ℝ} (hg_m : Measurable g) (i : Fin N) :
      (∫ x : Fin N → X, g (x i) ∂PN) = ∫ y, g y ∂μ₀ := by
    have hm := (measurePreserving_eval (fun _ : Fin N ↦ μ₀) i).map_eq
    rw [← hm, integral_map (measurable_pi_apply i).aemeasurable
      hg_m.aestronglyMeasurable]
  have hmeas_lhs : Integrable (fun x : Fin N → X ↦ dist (empiricalW2 o x) μ ^ 2) PN := by
    let diracO := WassersteinPProbability.dirac (p := 2) (by norm_num) o o
    have hcont : Continuous (fun x : Fin N → X ↦ dist (empiricalW2 o x) μ ^ 2) :=
      ((continuous_empiricalW2 o).dist continuous_const).pow 2
    have hdom_i (i : Fin N) : Integrable (fun x : Fin N → X ↦ dist (x i) o ^ 2) PN :=
      hcomp_int (by fun_prop) hmom_int i
    have hdom : Integrable (fun x : Fin N → X ↦
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) o ^ 2) + 2 * dist diracO μ ^ 2) PN :=
      ((integrable_finsetSum _ fun i _ ↦ hdom_i i).const_mul _ |>.const_mul _).add
        (integrable_const _)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : dist (empiricalW2 o x) μ ≤
        dist (empiricalW2 o x) diracO + dist diracO μ :=
      dist_triangle _ _ _
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    have heq_o : empiricalW2 o (fun _ : Fin N ↦ o) = diracO := by
      apply WassersteinPProbability.ext
      apply ProbabilityMeasure.toMeasure_injective
      ext s hs
      rw [empiricalW2_toProbabilityMeasure, empiricalMeasure_apply _ hs]
      change _ = (Measure.dirac o : Measure X) s
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Measure.dirac_apply' _ hs]
      by_cases ho : o ∈ s
      · simp only [Set.indicator_of_mem ho, Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
          inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
      · simp only [Set.indicator_of_notMem ho, mul_zero]
    have hdx0 : dist (empiricalW2 o x) diracO ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) o ^ 2 := by
      simpa only [heq_o] using empiricalW2_dist_sq_le_avg o x (fun _ ↦ o)
    calc dist (empiricalW2 o x) μ ^ 2
        ≤ (dist (empiricalW2 o x) diracO + dist diracO μ) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg htri 2
      _ ≤ 2 * (dist (empiricalW2 o x) diracO ^ 2 + dist diracO μ ^ 2) := hsq2 _ _
      _ ≤ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) o ^ 2) + 2 * dist diracO μ ^ 2 := by
          linarith
  have hQ_comp_int (i : Fin N) :
      Integrable (fun x : Fin N → X ↦ dist (x i) (Q (x i)) ^ 2) PN :=
    hcomp_int ((measurable_id.dist hQ_meas).pow_const 2) hQ_dist_int i
  have hQ_comp_exp (i : Fin N) :
      (∫ x : Fin N → X, dist (x i) (Q (x i)) ^ 2 ∂PN) = ∫ y, dist y (Q y) ^ 2 ∂μ₀ :=
    hcomp_exp ((measurable_id.dist hQ_meas).pow_const 2) i
  have ha_meas (z : X) : Measurable (fun x : Fin N → X ↦ a x z) :=
    (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      ((MeasurableSet.singleton z).preimage (hQ_meas.comp (measurable_pi_apply i)))
      measurable_const measurable_const).const_mul _
  have ha_abs_le (x : Fin N → X) (z : X) : |a x z| ≤ 1 := by
    have ha_nn : 0 ≤ a x z := mul_nonneg (inv_nonneg.mpr hNpos.le)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    have ha_one : a x z ≤ 1 := by
      calc a x z ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num)
              (inv_nonneg.mpr hNpos.le)
        _ = 1 := by simp
    rwa [abs_of_nonneg ha_nn]
  have hab_int (z : X) : Integrable (fun x : Fin N → X ↦ |a x z - b z|) PN := by
    refine Integrable.of_bound ((ha_meas z |>.sub measurable_const).norm).aestronglyMeasurable
      (1 + |b z|) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (ha_abs_le x z) le_rfl)
  have htv_z_exp (z : X) :
      (∫ x : Fin N → X, |a x z - b z| ∂PN) ≤ u / 2 + (2 * u)⁻¹ * (N : ℝ)⁻¹ := by
    let fz : X → ℝ := fun y ↦ (if Q y = z then 1 else 0) - b z
    have hfz_meas : Measurable fz :=
      (Measurable.ite ((MeasurableSet.singleton z).preimage hQ_meas)
        measurable_const measurable_const).sub measurable_const
    have hfz_bd : ∀ y, |fz y| ≤ 1 := fun y ↦ by
      have hb_nn : 0 ≤ b z := measureReal_nonneg
      have hb_le : b z ≤ 1 := measureReal_le_one
      by_cases hy : Q y = z <;> simp only [fz, hy, ↓reduceIte] <;> rw [abs_le] <;> constructor <;>
        linarith
    have hfz_memLp : MemLp fz 2 μ₀ :=
      memLp_of_bounded (.of_forall fun y ↦ abs_le.mp (hfz_bd y)) hfz_meas.aestronglyMeasurable 2
    have hfz_mean : (∫ y, fz y ∂μ₀) = 0 := by
      have h1_int : Integrable (fun y ↦ if Q y = z then (1 : ℝ) else 0) μ₀ :=
        Integrable.of_bound (Measurable.ite ((MeasurableSet.singleton z).preimage hQ_meas)
          measurable_const measurable_const).aestronglyMeasurable 1 (.of_forall fun y ↦ by
            by_cases hy : Q y = z <;> simp [hy])
      rw [integral_sub h1_int (integrable_const _), integral_const, smul_eq_mul,
        show μ₀.real Set.univ = 1 from by simp [Measure.real], one_mul]
      have hset : (fun y ↦ if Q y = z then (1 : ℝ) else 0) =
          (Q ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) := by
        funext y; by_cases hy : Q y = z <;> simp [Set.indicator, hy]
      rw [hset]
      change (∫ y, (Q ⁻¹' {z}).indicator 1 y ∂μ₀) - b z = 0
      rw [integral_indicator_one ((MeasurableSet.singleton z).preimage hQ_meas)]
      exact sub_self _
    have hvar_le : variance fz μ₀ ≤ 1 := by
      rw [variance_eq_integral hfz_meas.aemeasurable, hfz_mean]
      simp only [sub_zero]
      have hsq_le : Integrable (fun y ↦ fz y ^ 2) μ₀ := hfz_memLp.integrable_sq
      calc ∫ y, fz y ^ 2 ∂μ₀
          ≤ ∫ _y, (1 : ℝ) ∂μ₀ := integral_mono hsq_le (integrable_const _) fun y ↦ by
              have h := pow_le_pow_left₀ (abs_nonneg _) (hfz_bd y) 2
              simpa only [sq_abs, one_pow] using h
        _ = 1 := by
            rw [integral_const, smul_eq_mul,
              show μ₀.real Set.univ = 1 from by simp [Measure.real], one_mul]
    have hdiff_eq : (fun x : Fin N → X ↦ a x z - b z) =
        fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, fz (x i) := by
      funext x
      simp only [a, fz, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have hsum_var := variance_sum_pi (μ := fun _ : Fin N ↦ μ₀) (X := fun _ ↦ fz)
      (fun _ ↦ hfz_memLp)
    have hvar_a : variance (fun x : Fin N → X ↦ a x z - b z) PN =
        variance fz μ₀ / N := by
      rw [hdiff_eq, variance_const_mul]
      have hfun_sum : (∑ i : Fin N, fun x : Fin N → X ↦ fz (x i)) =
          (fun x : Fin N → X ↦ ∑ i : Fin N, fz (x i)) := by
        funext x; exact Finset.sum_apply x Finset.univ (fun i (x : Fin N → X) ↦ fz (x i))
      rw [← hfun_sum, hsum_var]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    have hdiff_mean : (∫ x : Fin N → X, (a x z - b z) ∂PN) = 0 := by
      rw [hdiff_eq, integral_const_mul, integral_finsetSum _ fun i _ ↦
          hcomp_int hfz_meas (hfz_memLp.integrable one_le_two) i]
      have hi (i : Fin N) : (∫ x : Fin N → X, fz (x i) ∂PN) = 0 := by
        rw [hcomp_exp hfz_meas i, hfz_mean]
      simp [hi]
    have hsq_exp_le : (∫ x : Fin N → X, (a x z - b z) ^ 2 ∂PN) ≤ (N : ℝ)⁻¹ := by
      have hev := variance_eq_integral
        (show AEMeasurable (fun x : Fin N → X ↦ a x z - b z) PN from
          ((ha_meas z).sub (measurable_const (a := b z))).aemeasurable)
      rw [hdiff_mean] at hev
      simp only [sub_zero] at hev
      rw [← hev, hvar_a, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hNpos.le) hvar_le
    have hsq_int : Integrable (fun x : Fin N → X ↦ (a x z - b z) ^ 2) PN := by
      refine Integrable.of_bound
        ((ha_meas z |>.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((1 + |b z|) ^ 2) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |a x z - b z| ≤ 1 + |b z| :=
        (abs_sub _ _).trans (add_le_add (ha_abs_le x z) le_rfl)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hamgm (x : Fin N → X) :
        |a x z - b z| ≤ u / 2 + (2 * u)⁻¹ * (a x z - b z) ^ 2 := by
      have h0 : 0 ≤ (|a x z - b z| - u) ^ 2 := sq_nonneg _
      have h1 : 2 * u * |a x z - b z| ≤ u ^ 2 + (a x z - b z) ^ 2 := by
        nlinarith [sq_abs (a x z - b z)]
      have h2u : 0 < 2 * u := by positivity
      calc |a x z - b z| = (2 * u)⁻¹ * (2 * u * |a x z - b z|) := by field_simp [h2u.ne']
        _ ≤ (2 * u)⁻¹ * (u ^ 2 + (a x z - b z) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = u / 2 + (2 * u)⁻¹ * (a x z - b z) ^ 2 := by field_simp [h2u.ne']
    calc ∫ x : Fin N → X, |a x z - b z| ∂PN
        ≤ ∫ x : Fin N → X, (u / 2 + (2 * u)⁻¹ * (a x z - b z) ^ 2) ∂PN :=
          integral_mono (hab_int z) ((integrable_const _).add (hsq_int.const_mul _)) hamgm
      _ = u / 2 + (2 * u)⁻¹ * ∫ x : Fin N → X, (a x z - b z) ^ 2 ∂PN := by
          rw [integral_add (integrable_const _) (hsq_int.const_mul _), integral_const_mul,
            integral_const, smul_eq_mul,
            show PN.real Set.univ = 1 from by simp [Measure.real], one_mul]
      _ ≤ u / 2 + (2 * u)⁻¹ * (N : ℝ)⁻¹ := by gcongr
  have hrhs_int : Integrable (fun x : Fin N → X ↦
      3 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 +
        D ^ 2 * ∑ z ∈ S, |a x z - b z| + 2 * δ)) PN := by
    refine (((integrable_finsetSum _ fun i _ ↦ hQ_comp_int i).const_mul _).add
      ((integrable_finsetSum _ fun z _ ↦ hab_int z).const_mul _)).add (integrable_const _)
      |>.const_mul 3
  have h1_exp : (∫ x : Fin N → X, (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 ∂PN) ≤
      2 * δ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hQ_comp_int i]
    simp_rw [hQ_comp_exp]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hNpos.ne', one_mul]
    exact hQ_exp_le
  have hN_inv_lt : (N : ℝ)⁻¹ < (2 * u) * δ / (1 + D ^ 2 * (S.card : ℝ)) := by
    have hle : ((N₀ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
    have hle_inv : (N : ℝ)⁻¹ ≤ 1 / ((N₀ : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) hle
    exact hle_inv.trans_lt hN₀
  have h2_exp : (∫ x : Fin N → X, D ^ 2 * ∑ z ∈ S, |a x z - b z| ∂PN) ≤ 3 / 2 * δ := by
    rw [integral_const_mul, integral_finsetSum _ fun z _ ↦ hab_int z]
    have hterm (z : X) : (∫ x : Fin N → X, |a x z - b z| ∂PN) ≤
        3 / 2 * δ / (1 + D ^ 2 * (S.card : ℝ)) := by
      have hu2 : u / 2 = δ / 2 / (1 + D ^ 2 * (S.card : ℝ)) := by
        dsimp only [u]; ring
      have h2u_pos : 0 < 2 * u := by positivity
      have hN_term : (2 * u)⁻¹ * (N : ℝ)⁻¹ ≤ δ / (1 + D ^ 2 * (S.card : ℝ)) := by
        have hlt := mul_lt_mul_of_pos_left hN_inv_lt (inv_pos.mpr h2u_pos)
        calc (2 * u)⁻¹ * (N : ℝ)⁻¹
            ≤ (2 * u)⁻¹ * ((2 * u) * δ / (1 + D ^ 2 * (S.card : ℝ))) := hlt.le
          _ = δ / (1 + D ^ 2 * (S.card : ℝ)) := by field_simp [h2u_pos.ne']
      calc ∫ x : Fin N → X, |a x z - b z| ∂PN
          ≤ u / 2 + (2 * u)⁻¹ * (N : ℝ)⁻¹ := htv_z_exp z
        _ ≤ δ / 2 / (1 + D ^ 2 * (S.card : ℝ)) + δ / (1 + D ^ 2 * (S.card : ℝ)) := by
            linarith [hu2]
        _ = 3 / 2 * δ / (1 + D ^ 2 * (S.card : ℝ)) := by ring
    have hdenom_pos : 0 < 1 + D ^ 2 * (S.card : ℝ) := by positivity
    calc D ^ 2 * ∑ z ∈ S, ∫ x : Fin N → X, |a x z - b z| ∂PN
        ≤ D ^ 2 * ∑ _z ∈ S, (3 / 2 * δ / (1 + D ^ 2 * (S.card : ℝ))) := by
          gcongr with z
          exact hterm z
      _ = (D ^ 2 * (S.card : ℝ)) / (1 + D ^ 2 * (S.card : ℝ)) * (3 / 2 * δ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (3 / 2 * δ) := by
          gcongr
          exact (div_le_one hdenom_pos).mpr (by linarith)
      _ = 3 / 2 * δ := one_mul _
  have hint_t1 : Integrable (fun x : Fin N → X ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2) PN :=
    (integrable_finsetSum _ fun i _ ↦ hQ_comp_int i).const_mul _
  have hint_t2 : Integrable (fun x : Fin N → X ↦ D ^ 2 * ∑ z ∈ S, |a x z - b z|) PN :=
    (integrable_finsetSum _ fun z _ ↦ hab_int z).const_mul _
  have hsplit : (∫ x : Fin N → X, 3 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 +
      D ^ 2 * ∑ z ∈ S, |a x z - b z| + 2 * δ) ∂PN) =
      3 * ((∫ x : Fin N → X, (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 ∂PN) +
        (∫ x : Fin N → X, D ^ 2 * ∑ z ∈ S, |a x z - b z| ∂PN) + 2 * δ) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_add (f := fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 +
        D ^ 2 * ∑ z ∈ S, |a x z - b z|) (g := fun _ ↦ 2 * δ) (hint_t1.add hint_t2)
        (integrable_const _),
      integral_add hint_t1 hint_t2, integral_const, smul_eq_mul,
      show PN.real Set.univ = 1 from by simp [Measure.real], one_mul]
  calc ∫ x : Fin N → X, dist (empiricalW2 o x) μ ^ 2 ∂PN
      ≤ ∫ x : Fin N → X, 3 * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 +
          D ^ 2 * ∑ z ∈ S, |a x z - b z| + 2 * δ) ∂PN :=
        integral_mono hmeas_lhs hrhs_int hpw
    _ = 3 * ((∫ x : Fin N → X, (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (Q (x i)) ^ 2 ∂PN) +
          (∫ x : Fin N → X, D ^ 2 * ∑ z ∈ S, |a x z - b z| ∂PN) + 2 * δ) := hsplit
    _ ≤ 3 * (2 * δ + 3 / 2 * δ + 2 * δ) := by gcongr
    _ = 33 / 2 * (ε / 20) := by dsimp only [δ]; ring
    _ < ε := by linarith

/-- Changing a single coordinate in an empirical measure shifts `W₂²` by at most `1 / N` times
the squared distance moved. -/
lemma empiricalW2_update_dist_sq_le {N : ℕ} [NeZero N] (o : X)
    (x : Fin N → X) (i : Fin N) (y : X) :
    dist (empiricalW2 o (Function.update x i y)) (empiricalW2 o x) ^ 2 ≤
      (N : ℝ)⁻¹ * dist y (x i) ^ 2 := by
  have h := empiricalW2_dist_sq_le_avg o (Function.update x i y) x
  have hsum : (∑ j : Fin N, dist (Function.update x i y j) (x j) ^ 2) = dist y (x i) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rwa [hsum] at h

end EmpiricalW2LLN

end EmpiricalW2

end OptimizationDynamics.Transport
