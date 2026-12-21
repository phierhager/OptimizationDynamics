/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.EmpiricalWasserstein
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-!
# Propagation of Chaos for Discrete and Continuous McKean–Vlasov Systems

This module formalizes Sznitman's synchronous-coupling propagation of chaos on arbitrary
separable real Hilbert spaces `H` (`23.21`, `20.04`):

1. **General `L²` / Carathéodory helpers:** elementary `L²` triangle inequality
   `sqrt_integral_add_sq_le` and Carathéodory joint measurability on second-countable Borel
   metric spaces `measurable_of_continuous_of_measurable`.
2. **Discrete-time McKean–Vlasov propagation of chaos:**
   Given `(L_x, L_μ)`-Lipschitz interacting dynamics `F : H → P₂(H) → Ξ → H` with i.i.d.
   idiosyncratic noises `ξ^i_k ~ ν`, we construct the coupled `N`-particle process `X^{i,N}_k`,
   the deterministic McKean–Vlasov flow `μ_k`, and the synchronous i.i.d. limit particles
   `X̄^i_k ~ μ_k` on the canonical nested noise product space `NoiseSpace`, proving:
   - Finite-horizon chaos: `𝔼[‖X^{i,N}_k - X̄^i_k‖²] → 0`, `𝔼[W₂(μ̂^N_k, μ_k)²] → 0`, and
     `W₂(Law(X^{i,N}_k), μ_k) → 0` as `N → ∞` (`discrete_mckeanVlasov_propagation_of_chaos`).
   - Contractive uniform-in-time chaos: when `L_x + L_μ < 1`, there exists a unique invariant
     McKean–Vlasov equilibrium law `μ_*`, and starting at `μ_*` gives uniform-in-`k` chaos
     `sup_k 𝔼[‖X^{i,N}_k - X̄^i_k‖²] → 0` (`discrete_mckeanVlasov_uniform_chaos`) [sznitman1991].
3. **Continuous-time `[0, T]` path-space propagation of chaos:**
   Via pathwise continuous Gronwall estimation (`continuous_gronwall_le_exp`), any coupled
   `N`-particle ODE/SDE system with additive forcing `W^i_t` and `(L_x, L_μ)`-Lipschitz drift
   satisfies `𝔼[sup_{t ∈ [0, T]} (1/N) ∑ᵢ ‖X^{i,N}_t - X̄^i_t‖²] → 0` as `N → ∞`
   (`continuous_mckeanVlasov_pathSpace_chaos`) [sznitman1991].
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Finset
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.Transport

section L2AndCaratheodory

/-- Elementary Cauchy–Schwarz inequality for non-negative `L²` functions on a finite measure:
`∫ f g ∂P ≤ √(∫ f² ∂P) * √(∫ g² ∂P)`. -/
lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) P)
    (hg : Integrable (fun ω ↦ g ω ^ 2) P) (hfg : Integrable (fun ω ↦ f ω * g ω) P)
    (_hf0 : ∀ ω, 0 ≤ f ω) (_hg0 : ∀ ω, 0 ≤ g ω) :
    (∫ ω, f ω * g ω ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂P)
  let B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂P)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hparam : ∀ α β : ℝ, 0 < α → 0 < β →
      2 * (∫ ω, f ω * g ω ∂P) ≤
        (β / α) * (∫ ω, f ω ^ 2 ∂P) + (α / β) * (∫ ω, g ω ^ 2 ∂P) := by
    intro α β hα hβ
    have hpw (ω : Ω) : 2 * (f ω * g ω) ≤ (β / α) * f ω ^ 2 + (α / β) * g ω ^ 2 := by
      have h0 : 0 ≤ (β * f ω - α * g ω) ^ 2 := sq_nonneg _
      have h1 : 2 * (α * β) * (f ω * g ω) ≤ β ^ 2 * f ω ^ 2 + α ^ 2 * g ω ^ 2 := by
        nlinarith
      have hαβ : 0 < α * β := mul_pos hα hβ
      calc 2 * (f ω * g ω) = (α * β)⁻¹ * (2 * (α * β) * (f ω * g ω)) := by
            field_simp [hαβ.ne']
        _ ≤ (α * β)⁻¹ * (β ^ 2 * f ω ^ 2 + α ^ 2 * g ω ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (β / α) * f ω ^ 2 + (α / β) * g ω ^ 2 := by
            field_simp [hα.ne', hβ.ne']
    calc 2 * (∫ ω, f ω * g ω ∂P)
        = ∫ ω, 2 * (f ω * g ω) ∂P := (integral_const_mul 2 _).symm
      _ ≤ ∫ ω, ((β / α) * f ω ^ 2 + (α / β) * g ω ^ 2) ∂P :=
          integral_mono (hfg.const_mul 2) ((hf.const_mul _).add (hg.const_mul _)) hpw
      _ = (β / α) * (∫ ω, f ω ^ 2 ∂P) + (α / β) * (∫ ω, g ω ^ 2 ∂P) := by
          rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul,
            integral_const_mul]
  by_cases hAp : 0 < A
  · by_cases hBp : 0 < B
    · have hp := hparam A B hAp hBp
      rw [← hA_sq, ← hB_sq] at hp
      have hrhs : (B / A) * A ^ 2 + (A / B) * B ^ 2 = 2 * (A * B) := by
        field_simp [hAp.ne', hBp.ne']; ring
      linarith
    · have hB0_eq : B = 0 := le_antisymm (le_of_not_gt hBp) hB0
      have hBint0 : (∫ ω, g ω ^ 2 ∂P) = 0 := by
        rw [← hB_sq, hB0_eq, sq, mul_zero]
      change (∫ ω, f ω * g ω ∂P) ≤ A * B
      rw [hB0_eq, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hα : 0 < A := hAp
      have hp := hparam A (2 * ε * A / (1 + A ^ 2)) hα (by positivity)
      rw [hBint0, mul_zero, add_zero, ← hA_sq] at hp
      have hbound : (2 * ε * A / (1 + A ^ 2)) / A * A ^ 2 ≤ 2 * ε := by
        have hle : A ^ 2 ≤ 1 + A ^ 2 := by linarith
        calc (2 * ε * A / (1 + A ^ 2)) / A * A ^ 2
            = 2 * ε * (A ^ 2 / (1 + A ^ 2)) := by field_simp [hAp.ne']
          _ ≤ 2 * ε * 1 := by
              gcongr
              exact (div_le_one (by positivity)).mpr hle
          _ = 2 * ε := mul_one _
      linarith
  · have hA0_eq : A = 0 := le_antisymm (le_of_not_gt hAp) hA0
    have hAint0 : (∫ ω, f ω ^ 2 ∂P) = 0 := by
      rw [← hA_sq, hA0_eq, sq, mul_zero]
    change (∫ ω, f ω * g ω ∂P) ≤ A * B
    rw [hA0_eq, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hp := hparam ε (1 + B ^ 2) hε (by positivity)
    rw [hAint0, mul_zero, zero_add, ← hB_sq] at hp
    have hbound : ε / (1 + B ^ 2) * B ^ 2 ≤ 2 * ε := by
      have hle : B ^ 2 ≤ 1 + B ^ 2 := by linarith
      calc ε / (1 + B ^ 2) * B ^ 2
          = ε * (B ^ 2 / (1 + B ^ 2)) := by ring
        _ ≤ ε * 1 := by
            gcongr
            exact (div_le_one (by positivity)).mpr hle
        _ ≤ 2 * ε := by linarith
    linarith

/-- `L²` Minkowski triangle inequality `√(∫ (f + g)² ∂P) ≤ √(∫ f² ∂P) + √(∫ g² ∂P)` for
non-negative square-integrable functions. -/
lemma sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) P)
    (hg : Integrable (fun ω ↦ g ω ^ 2) P) (hfg : Integrable (fun ω ↦ f ω * g ω) P)
    (_hf0 : ∀ ω, 0 ≤ f ω) (_hg0 : ∀ ω, 0 ≤ g ω) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) + Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hcs := integral_mul_le_sqrt_mul_sqrt P hf hg hfg _hf0 _hg0
  have hexp : (fun ω ↦ (f ω + g ω) ^ 2) =
      fun ω ↦ f ω ^ 2 + (2 * (f ω * g ω) + g ω ^ 2) := by
    funext ω; ring
  have hint_eq : (∫ ω, (f ω + g ω) ^ 2 ∂P) =
      (∫ ω, f ω ^ 2 ∂P) + 2 * (∫ ω, f ω * g ω ∂P) + (∫ ω, g ω ^ 2 ∂P) := by
    rw [hexp,
      integral_add (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * (f ω * g ω) + g ω ^ 2)
        hf ((hfg.const_mul 2).add hg),
      integral_add (f := fun ω ↦ 2 * (f ω * g ω)) (g := fun ω ↦ g ω ^ 2)
        (hfg.const_mul 2) hg,
      integral_const_mul]
    ring
  have hsq_le : (∫ ω, (f ω + g ω) ^ 2 ∂P) ≤
      (Real.sqrt (∫ ω, f ω ^ 2 ∂P) + Real.sqrt (∫ ω, g ω ^ 2 ∂P)) ^ 2 := by
    rw [hint_eq, add_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f P) (hg_m : AEStronglyMeasurable g P)
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) (hg : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  refine (hf.add hg).mono' (hf_m.mul hg_m) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  change |f ω| * |g ω| ≤ f ω ^ 2 + g ω ^ 2
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

open Classical in
/-- Recursive nearest-to-prefix projection onto a dense sequence `s : ℕ → M`. -/
noncomputable def nearestDense {M : Type*} [MetricSpace M] (m₀ : M) (s : ℕ → M) :
    ℕ → M → M
  | 0, _ => m₀
  | k + 1, m => if dist m (s k) < dist m (nearestDense m₀ s k m) then s k else nearestDense m₀ s k m

open Classical in
lemma measurable_nearestDense {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (m₀ : M) (s : ℕ → M) :
    ∀ K : ℕ, Measurable (nearestDense m₀ s K)
  | 0 => measurable_const
  | k + 1 =>
    Measurable.ite (measurableSet_lt (by fun_prop)
      ((measurable_id.dist (measurable_nearestDense m₀ s k))))
      measurable_const (measurable_nearestDense m₀ s k)

open Classical in
lemma nearestDense_dist_le {M : Type*} [MetricSpace M] (m₀ : M) (s : ℕ → M) (m : M) :
    ∀ K : ℕ, ∀ j < K, dist m (nearestDense m₀ s K m) ≤ dist m (s j)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    by_cases hlt : dist m (s k) < dist m (nearestDense m₀ s k m)
    · simp only [nearestDense, hlt, ↓reduceIte]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · exact hlt.le.trans (nearestDense_dist_le m₀ s m k j hj')
      · subst hj'; exact le_rfl
    · simp only [nearestDense, hlt, ↓reduceIte]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · exact nearestDense_dist_le m₀ s m k j hj'
      · subst hj'; exact le_of_not_gt hlt

lemma tendsto_nearestDense {M : Type*} [MetricSpace M] (m₀ : M) (s : ℕ → M)
    (hs : DenseRange s) (m : M) :
    Tendsto (fun K ↦ nearestDense m₀ s K m) atTop (𝓝 m) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j₀, hj₀⟩ := hs.exists_dist_lt m hε
  refine ⟨j₀ + 1, fun K hK ↦ ?_⟩
  rw [dist_comm]
  exact (nearestDense_dist_le m₀ s m K j₀ (Nat.lt_of_lt_of_le (Nat.lt_succ_self j₀) hK)).trans_lt
    hj₀

open Classical in
lemma measurable_comp_nearestDense {M Ξ H : Type*}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace Ξ] [MeasurableSpace H]
    (m₀ : M) (s : ℕ → M) (g : M → Ξ → H) (hg_m : ∀ m, Measurable (g m)) :
    ∀ K : ℕ, Measurable (fun p : M × Ξ ↦ g (nearestDense m₀ s K p.1) p.2)
  | 0 => (hg_m m₀).comp measurable_snd
  | k + 1 => by
    have hpred : MeasurableSet
        {p : M × Ξ | dist p.1 (s k) < dist p.1 (nearestDense m₀ s k p.1)} :=
      measurableSet_lt (by fun_prop)
        (measurable_fst.dist ((measurable_nearestDense m₀ s k).comp measurable_fst))
    have heq : (fun p : M × Ξ ↦ g (nearestDense m₀ s (k + 1) p.1) p.2) =
        fun p ↦ if dist p.1 (s k) < dist p.1 (nearestDense m₀ s k p.1) then g (s k) p.2
          else g (nearestDense m₀ s k p.1) p.2 := by
      funext p
      by_cases h : dist p.1 (s k) < dist p.1 (nearestDense m₀ s k p.1) <;>
        simp [nearestDense, h]
    rw [heq]
    exact Measurable.ite hpred ((hg_m (s k)).comp measurable_snd)
      (measurable_comp_nearestDense m₀ s g hg_m k)

/-- **Carathéodory joint measurability:** any function `g : M → Ξ → H` on a second-countable
Borel metric space `M` that is continuous in `M` and measurable in `Ξ` is jointly measurable on
`M × Ξ`. -/
lemma measurable_of_continuous_of_measurable {M Ξ H : Type*}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace Ξ] [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
    (g : M → Ξ → H) (hg_c : ∀ ξ, Continuous (fun m ↦ g m ξ)) (hg_m : ∀ m, Measurable (g m)) :
    Measurable (fun p : M × Ξ ↦ g p.1 p.2) := by
  by_cases hne : Nonempty M
  · have : Nonempty M := hne
    let m₀ : M := Classical.arbitrary M
    obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq M
    exact measurable_of_tendsto_metrizable (fun K ↦ measurable_comp_nearestDense m₀ s g hg_m K)
      (tendsto_pi_nhds.mpr fun p ↦ (hg_c p.2).continuousAt.tendsto.comp
        (tendsto_nearestDense m₀ s hs p.1))
  · intro s _
    convert MeasurableSet.empty
    ext p
    exact (hne ⟨p.1⟩).elim

end L2AndCaratheodory

section DiscreteMcKeanVlasov

universe u

variable {H Ξ : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace Ξ] [Fact ((1 : ℝ) ≤ 2)]

/-- Nested product space of initial particle positions and step noises up to horizon `k`. -/
abbrev NoiseSpace (H Ξ : Type u) (N : ℕ) : ℕ → Type u
  | 0 => Fin N → H
  | k + 1 => NoiseSpace H Ξ N k × (Fin N → Ξ)

instance instMeasurableSpaceNoiseSpace (H Ξ : Type u)
    [MeasurableSpace H] [MeasurableSpace Ξ] (N : ℕ) (k : ℕ) :
    MeasurableSpace (NoiseSpace H Ξ N k) :=
  match k with
  | 0 => (MeasurableSpace.pi : MeasurableSpace (Fin N → H))
  | k + 1 => @Prod.instMeasurableSpace _ _
      (instMeasurableSpaceNoiseSpace H Ξ N k) MeasurableSpace.pi

/-- Canonical product probability measure on `NoiseSpace H Ξ N k`. -/
def noiseMeasure {H Ξ : Type u} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [MeasurableSpace Ξ]
    (ν : Measure Ξ) (μ₀ : WassersteinPProbability 2 (0 : H)) (N : ℕ) :
    ∀ k : ℕ, Measure (NoiseSpace H Ξ N k)
  | 0 => Measure.pi fun _ : Fin N ↦ (μ₀.toProbabilityMeasure : Measure H)
  | k + 1 => (noiseMeasure ν μ₀ N k).prod (Measure.pi fun _ : Fin N ↦ ν)

instance instIsProbabilityMeasureNoiseMeasure {H Ξ : Type u} [NormedAddCommGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (μ₀ : WassersteinPProbability 2 (0 : H)) (N : ℕ) :
    ∀ k : ℕ, IsProbabilityMeasure (noiseMeasure ν μ₀ N k)
  | 0 => Measure.pi.instIsProbabilityMeasure _
  | k + 1 => @Measure.prod.instIsProbabilityMeasure _ _
      (instMeasurableSpaceNoiseSpace H Ξ N k) inferInstance
      (noiseMeasure ν μ₀ N k) (Measure.pi fun _ : Fin N ↦ ν)
      (instIsProbabilityMeasureNoiseMeasure ν μ₀ N k) (Measure.pi.instIsProbabilityMeasure _)

/-- Specification of a discrete-time Lipschitz McKean–Vlasov interacting particle system on a
separable Hilbert space `H` driven by i.i.d. noises with law `ν`. -/
structure DiscreteMcKeanVlasov (H Ξ : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace Ξ] [Fact ((1 : ℝ) ≤ 2)] where
  /-- One-step interaction map `F(x, μ, ξ)`. -/
  F : H → WassersteinPProbability 2 (0 : H) → Ξ → H
  /-- Law of each particle's idiosyncratic noise. -/
  ν : Measure Ξ
  /-- `ν` is a probability measure. -/
  [instProb : IsProbabilityMeasure ν]
  /-- State Lipschitz constant. -/
  Lx : ℝ
  /-- Mean-field `W₂` Lipschitz constant. -/
  Lμ : ℝ
  hLx : 0 ≤ Lx
  hLμ : 0 ≤ Lμ
  hLip : ∀ x y μ μ' ξ, ‖F x μ ξ - F y μ' ξ‖ ≤ Lx * ‖x - y‖ + Lμ * dist μ μ'
  hMeas : ∀ x μ, Measurable (F x μ)
  hMom : Integrable (fun ξ ↦ ‖F 0 (WassersteinPProbability.dirac (by norm_num) 0 0) ξ‖ ^ 2) ν

attribute [instance] DiscreteMcKeanVlasov.instProb

namespace DiscreteMcKeanVlasov

variable (sys : DiscreteMcKeanVlasov H Ξ)

lemma continuous_in_x (μ : WassersteinPProbability 2 (0 : H)) (ξ : Ξ) :
    Continuous (fun x : H ↦ sys.F x μ ξ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (sys.Lx + 1), div_pos hε (by linarith [sys.hLx]), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖sys.F y μ ξ - sys.F x μ ξ‖
      ≤ sys.Lx * ‖y - x‖ + sys.Lμ * dist μ μ := sys.hLip y x μ μ ξ
    _ = sys.Lx * ‖y - x‖ := by simp
    _ < (sys.Lx + 1) * (ε / (sys.Lx + 1)) := by
        have h1 : sys.Lx * ‖y - x‖ ≤ (sys.Lx + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
        have h2 : (sys.Lx + 1) * ‖y - x‖ < (sys.Lx + 1) * (ε / (sys.Lx + 1)) :=
          mul_lt_mul_of_pos_left hy (by linarith [sys.hLx])
        linarith
    _ = ε := by field_simp [(by linarith [sys.hLx] : sys.Lx + 1 ≠ 0)]

lemma measurable_step (μ : WassersteinPProbability 2 (0 : H)) :
    Measurable (fun p : H × Ξ ↦ sys.F p.1 μ p.2) :=
  measurable_of_continuous_of_measurable (fun x ξ ↦ sys.F x μ ξ)
    (fun ξ ↦ sys.continuous_in_x μ ξ) (fun x ↦ sys.hMeas x μ)

lemma measurable_interacting {N : ℕ} [NeZero N] :
    Measurable (fun p : (H × (Fin N → H)) × Ξ ↦
      sys.F p.1.1 (empiricalW2 (0 : H) p.1.2) p.2) := by
  refine measurable_of_continuous_of_measurable (M := H × (Fin N → H))
    (fun q ξ ↦ sys.F q.1 (empiricalW2 (0 : H) q.2) ξ) ?_ (fun q ↦ sys.hMeas q.1 _)
  intro ξ
  rw [Metric.continuous_iff]
  intro q ε hε
  let C : ℝ := sys.Lx + sys.Lμ + 1
  have hC : 0 < C := by linarith [sys.hLx, sys.hLμ]
  refine ⟨ε / C, div_pos hε hC, fun q' hq' ↦ ?_⟩
  have h1 : dist q'.1 q.1 < ε / C := lt_of_le_of_lt (le_max_left _ _) hq'
  have h2 : dist q'.2 q.2 < ε / C := lt_of_le_of_lt (le_max_right _ _) hq'
  have hW : dist (empiricalW2 (0 : H) q'.2) (empiricalW2 (0 : H) q.2) ≤ dist q'.2 q.2 := by
    simpa [NNReal.coe_one, one_mul] using
      lipschitzWith_empiricalW2 (0 : H) |>.dist_le_mul q'.2 q.2
  rw [dist_eq_norm] at h1 ⊢
  calc ‖sys.F q'.1 (empiricalW2 (0 : H) q'.2) ξ - sys.F q.1 (empiricalW2 (0 : H) q.2) ξ‖
      ≤ sys.Lx * ‖q'.1 - q.1‖ + sys.Lμ * dist (empiricalW2 (0 : H) q'.2)
          (empiricalW2 (0 : H) q.2) := sys.hLip q'.1 q.1 _ _ ξ
    _ ≤ sys.Lx * ‖q'.1 - q.1‖ + sys.Lμ * dist q'.2 q.2 := by gcongr; exact sys.hLμ
    _ ≤ sys.Lx * (ε / C) + sys.Lμ * (ε / C) :=
        add_le_add (mul_le_mul_of_nonneg_left h1.le sys.hLx)
          (mul_le_mul_of_nonneg_left h2.le sys.hLμ)
    _ = (sys.Lx + sys.Lμ) * (ε / C) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC)
    _ = ε := by field_simp [hC.ne']

lemma integrable_step_norm_sq (μ : WassersteinPProbability 2 (0 : H)) :
    Integrable (fun p : H × Ξ ↦ ‖sys.F p.1 μ p.2‖ ^ 2)
      ((μ.toProbabilityMeasure : Measure H).prod sys.ν) := by
  let δ₀ := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
  let M : ℝ := 3 * (sys.Lμ * dist μ δ₀) ^ 2
  have hmom_x : Integrable (fun x : H ↦ ‖x‖ ^ 2) (μ.toProbabilityMeasure : Measure H) := by
    simpa only [dist_zero_right] using integrable_dist_sq_of_w2 μ
  have hdom : Integrable (fun p : H × Ξ ↦
      3 * sys.Lx ^ 2 * ‖p.1‖ ^ 2 + 3 * ‖sys.F 0 δ₀ p.2‖ ^ 2 + M)
      ((μ.toProbabilityMeasure : Measure H).prod sys.ν) :=
    (((Integrable.comp_fst hmom_x sys.ν).const_mul _).add
      ((Integrable.comp_snd sys.hMom (μ.toProbabilityMeasure : Measure H)).const_mul 3)).add
      (integrable_const _)
  refine hdom.mono' ((sys.measurable_step μ).norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖sys.F p.1 μ p.2‖ ≤
      sys.Lx * ‖p.1‖ + sys.Lμ * dist μ δ₀ + ‖sys.F 0 δ₀ p.2‖ := by
    have h1 := sys.hLip p.1 0 μ δ₀ p.2
    rw [sub_zero] at h1
    calc ‖sys.F p.1 μ p.2‖
        ≤ ‖sys.F p.1 μ p.2 - sys.F 0 δ₀ p.2‖ + ‖sys.F 0 δ₀ p.2‖ := norm_le_norm_sub_add _ _
      _ ≤ sys.Lx * ‖p.1‖ + sys.Lμ * dist μ δ₀ + ‖sys.F 0 δ₀ p.2‖ := by linarith
  have hsq3 (a₁ a₂ a₃ : ℝ) : (a₁ + a₂ + a₃) ^ 2 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
    nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₃), sq_nonneg (a₃ - a₁)]
  calc ‖sys.F p.1 μ p.2‖ ^ 2
      ≤ (sys.Lx * ‖p.1‖ + sys.Lμ * dist μ δ₀ + ‖sys.F 0 δ₀ p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 3 * ((sys.Lx * ‖p.1‖) ^ 2 + (sys.Lμ * dist μ δ₀) ^ 2 + ‖sys.F 0 δ₀ p.2‖ ^ 2) :=
        hsq3 _ _ _
    _ = 3 * sys.Lx ^ 2 * ‖p.1‖ ^ 2 + 3 * ‖sys.F 0 δ₀ p.2‖ ^ 2 + M := by
        dsimp only [M]; ring

/-- One-step deterministic McKean–Vlasov law update `μ ↦ Law(F(X, μ, ξ))` in `P₂(H)`. -/
def mckeanVlasovStep (μ : WassersteinPProbability 2 (0 : H)) :
    WassersteinPProbability 2 (0 : H) :=
  ⟨⟨((μ.toProbabilityMeasure : Measure H).prod sys.ν).map (fun p : H × Ξ ↦ sys.F p.1 μ p.2),
    ⟨by rw [Measure.map_apply (sys.measurable_step μ) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩⟩, by
    change (∫⁻ y, edist y (0 : H) ^ (2 : ℝ)
        ∂(((μ.toProbabilityMeasure : Measure H).prod sys.ν).map
          (fun p : H × Ξ ↦ sys.F p.1 μ p.2))) < ∞
    rw [lintegral_map (by fun_prop) (sys.measurable_step μ)]
    have heq : (fun p : H × Ξ ↦ edist (sys.F p.1 μ p.2) 0 ^ (2 : ℝ)) =
        fun p ↦ ‖‖sys.F p.1 μ p.2‖ ^ 2‖ₑ := by
      funext p
      rw [Real.enorm_of_nonneg (sq_nonneg _), edist_dist, dist_zero_right, ENNReal.rpow_two,
        ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq]
    exact (sys.integrable_step_norm_sq μ).2⟩

/-- Deterministic McKean–Vlasov law trajectory `k ↦ μ_k` starting from `μ₀ ∈ P₂(H)`. -/
def mckeanVlasovLaw (sys : DiscreteMcKeanVlasov H Ξ)
    (μ₀ : WassersteinPProbability 2 (0 : H)) :
    ℕ → WassersteinPProbability 2 (0 : H)
  | 0 => μ₀
  | k + 1 => sys.mckeanVlasovStep (mckeanVlasovLaw sys μ₀ k)

/-- Coupled interacting `N`-particle configuration at step `k` on `NoiseSpace H Ξ N k`. -/
def coupledState (sys : DiscreteMcKeanVlasov H Ξ) {N : ℕ} [NeZero N] :
    ∀ k : ℕ, NoiseSpace H Ξ N k → (Fin N → H)
  | 0, x => x
  | k + 1, p => fun i ↦
      sys.F (coupledState sys k p.1 i) (empiricalW2 (0 : H) (coupledState sys k p.1)) (p.2 i)

/-- Synchronous i.i.d. McKean–Vlasov limit particles at step `k` on `NoiseSpace H Ξ N k`. -/
def limitState (sys : DiscreteMcKeanVlasov H Ξ) {N : ℕ}
    (μ₀ : WassersteinPProbability 2 (0 : H)) :
    ∀ k : ℕ, NoiseSpace H Ξ N k → (Fin N → H)
  | 0, x => x
  | k + 1, p => fun i ↦
      sys.F (limitState sys μ₀ k p.1 i) (sys.mckeanVlasovLaw μ₀ k) (p.2 i)

lemma measurable_coupledState {N : ℕ} [NeZero N] :
    ∀ k : ℕ, Measurable (sys.coupledState (N := N) k)
  | 0 => measurable_id
  | k + 1 => by
    rw [measurable_pi_iff]
    intro i
    have ih := measurable_coupledState (N := N) k
    have hcomp : Measurable (fun p : NoiseSpace H Ξ N k × (Fin N → Ξ) ↦
        ((sys.coupledState k p.1 i, sys.coupledState k p.1), p.2 i)) :=
      ((measurable_pi_apply i |>.comp (ih.comp measurable_fst)).prodMk
        (ih.comp measurable_fst)).prodMk
        (measurable_pi_apply i |>.comp measurable_snd)
    exact sys.measurable_interacting.comp hcomp

lemma measurable_limitState {N : ℕ} (μ₀ : WassersteinPProbability 2 (0 : H)) :
    ∀ k : ℕ, Measurable (sys.limitState (N := N) μ₀ k)
  | 0 => measurable_id
  | k + 1 => by
    rw [measurable_pi_iff]
    intro i
    have ih := measurable_limitState (N := N) μ₀ k
    exact (sys.measurable_step (sys.mckeanVlasovLaw μ₀ k)).comp
      ((measurable_pi_apply i |>.comp (ih.comp measurable_fst)).prodMk
        (measurable_pi_apply i |>.comp measurable_snd))

/-- At every step `k`, the synchronous limit particles `(X̄^0_k, ..., X̄^{N-1}_k)` are
independently and identically distributed according to `μ_k`. -/
lemma limitState_law_eq {N : ℕ} (μ₀ : WassersteinPProbability 2 (0 : H)) :
    ∀ k : ℕ,
      (noiseMeasure sys.ν μ₀ N k).map (sys.limitState (N := N) μ₀ k) =
        Measure.pi fun _ : Fin N ↦ ((sys.mckeanVlasovLaw μ₀ k).toProbabilityMeasure : Measure H)
  | 0 => Measure.map_id
  | k + 1 => by
    have ih := limitState_law_eq (N := N) μ₀ k
    let μk := sys.mckeanVlasovLaw μ₀ k
    let Pμ : Measure (Fin N → H) := Measure.pi fun _ : Fin N ↦ (μk.toProbabilityMeasure : Measure H)
    let Pν : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ sys.ν
    let pairMap : NoiseSpace H Ξ N k × (Fin N → Ξ) → (Fin N → H) × (Fin N → Ξ) :=
      Prod.map (sys.limitState μ₀ k) id
    have hpair_meas : Measurable pairMap := (sys.measurable_limitState μ₀ k).prodMap measurable_id
    have hpair_law : (noiseMeasure sys.ν μ₀ N (k + 1)).map pairMap = Pμ.prod Pν := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hpair_meas (MeasurableSet.prod hs ht)]
      change ((noiseMeasure sys.ν μ₀ N k).prod Pν)
        ((sys.limitState μ₀ k ⁻¹' s) ×ˢ t) = Pμ s * Pν t
      rw [Measure.prod_prod, ← Measure.map_apply (sys.measurable_limitState μ₀ k) hs, ih]
    let stepPi : (Fin N → H) × (Fin N → Ξ) → (Fin N → H) :=
      fun q i ↦ sys.F (q.1 i) μk (q.2 i)
    have hstep_meas : Measurable stepPi := by
      rw [measurable_pi_iff]
      intro i
      exact (sys.measurable_step μk).comp
        (((measurable_pi_apply (X := fun _ : Fin N ↦ H) i).comp measurable_fst).prodMk
          ((measurable_pi_apply (X := fun _ : Fin N ↦ Ξ) i).comp measurable_snd))
    have hcomp : sys.limitState (N := N) μ₀ (k + 1) = stepPi ∘ pairMap := rfl
    rw [hcomp, ← Measure.map_map hstep_meas hpair_meas, hpair_law]
    let e := MeasurableEquiv.arrowProdEquivProdArrow H Ξ (Fin N)
    have he_law : (Measure.pi fun _ : Fin N ↦
        ((μk.toProbabilityMeasure : Measure H).prod sys.ν)).map e = Pμ.prod Pν :=
      (measurePreserving_arrowProdEquivProdArrow H Ξ (Fin N)
        (fun _ ↦ (μk.toProbabilityMeasure : Measure H)) (fun _ ↦ sys.ν)).map_eq
    rw [← he_law, Measure.map_map hstep_meas e.measurable]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    let g : H × Ξ → H := fun p ↦ sys.F p.1 μk p.2
    have hg : Measurable g := sys.measurable_step μk
    have hcomp_g : (stepPi ∘ e) = fun f i ↦ g (f i) := rfl
    have hpre : (fun f : Fin N → H × Ξ ↦ fun i ↦ g (f i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i ↦ g ⁻¹' s i) := rfl
    have hmap_g : Measurable (fun f : Fin N → H × Ξ ↦ fun i ↦ g (f i)) :=
      measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply i)
    rw [hcomp_g, Measure.map_apply hmap_g (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (Measure.map_apply hg (hs i)).symm

lemma integrable_limitState_sq {N : ℕ} (μ₀ : WassersteinPProbability 2 (0 : H))
    (k : ℕ) (i : Fin N) :
    Integrable (fun ω : NoiseSpace H Ξ N k ↦ ‖sys.limitState μ₀ k ω i‖ ^ 2)
      (noiseMeasure sys.ν μ₀ N k) := by
  let μk := sys.mckeanVlasovLaw μ₀ k
  have hmom : Integrable (fun x : H ↦ ‖x‖ ^ 2) (μk.toProbabilityMeasure : Measure H) := by
    simpa only [dist_zero_right] using integrable_dist_sq_of_w2 μk
  have hm_ev : (Measure.pi fun _ : Fin N ↦
      (μk.toProbabilityMeasure : Measure H)).map (Function.eval i) =
      (μk.toProbabilityMeasure : Measure H) :=
    (measurePreserving_eval (fun _ : Fin N ↦ (μk.toProbabilityMeasure : Measure H)) i).map_eq
  have hm_proj : (noiseMeasure sys.ν μ₀ N k).map (fun ω ↦ sys.limitState μ₀ k ω i) =
      (μk.toProbabilityMeasure : Measure H) := by
    have hcomp : (fun ω ↦ sys.limitState μ₀ k ω i) =
        Function.eval i ∘ sys.limitState μ₀ k := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (sys.measurable_limitState μ₀ k),
      sys.limitState_law_eq μ₀ k, hm_ev]
  refine ⟨(((measurable_pi_apply i |>.comp (sys.measurable_limitState μ₀ k)).norm.pow_const
      2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (∫⁻ ω : NoiseSpace H Ξ N k, ‖‖sys.limitState μ₀ k ω i‖ ^ 2‖ₑ
      ∂noiseMeasure sys.ν μ₀ N k) =
      ∫⁻ x : H, ‖‖x‖ ^ 2‖ₑ ∂(μk.toProbabilityMeasure : Measure H) := by
    have hlm := lintegral_map (μ := noiseMeasure sys.ν μ₀ N k)
      (g := fun ω ↦ sys.limitState μ₀ k ω i)
      (by fun_prop : Measurable fun x : H ↦ ‖‖x‖ ^ 2‖ₑ)
      ((measurable_pi_apply i).comp (sys.measurable_limitState μ₀ k))
    rw [hm_proj] at hlm
    exact hlm.symm
  rw [heq]
  exact hmom.hasFiniteIntegral

lemma integrable_coupledState_sq {N : ℕ} [NeZero N] (μ₀ : WassersteinPProbability 2 (0 : H)) :
    ∀ k : ℕ, ∀ i : Fin N,
      Integrable (fun ω : NoiseSpace H Ξ N k ↦ ‖sys.coupledState k ω i‖ ^ 2)
        (noiseMeasure sys.ν μ₀ N k)
  | 0, i => by
      have hmom : Integrable (fun x : H ↦ ‖x‖ ^ 2) (μ₀.toProbabilityMeasure : Measure H) := by
        simpa only [dist_zero_right] using integrable_dist_sq_of_w2 μ₀
      have hm_ev := (measurePreserving_eval
        (fun _ : Fin N ↦ (μ₀.toProbabilityMeasure : Measure H)) i).map_eq
      refine ⟨((measurable_pi_apply i).norm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      change (∫⁻ x : Fin N → H, ‖‖x i‖ ^ 2‖ₑ
          ∂Measure.pi fun _ : Fin N ↦ (μ₀.toProbabilityMeasure : Measure H)) < ∞
      have hlm := lintegral_map
        (μ := Measure.pi fun _ : Fin N ↦ (μ₀.toProbabilityMeasure : Measure H))
        (g := Function.eval i) (by fun_prop : Measurable fun x : H ↦ ‖‖x‖ ^ 2‖ₑ)
        (measurable_pi_apply i)
      rw [hm_ev] at hlm
      rw [← hlm]
      exact hmom.hasFiniteIntegral
  | k + 1, i => by
      let δ₀ := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
      have ih (j : Fin N) :
          Integrable (fun ω : NoiseSpace H Ξ N k ↦ ‖sys.coupledState k ω j‖ ^ 2)
            (noiseMeasure sys.ν μ₀ N k) :=
        integrable_coupledState_sq μ₀ k j
      have hP_fst : (noiseMeasure sys.ν μ₀ N (k + 1)).map Prod.fst = noiseMeasure sys.ν μ₀ N k :=
        Measure.fst_prod
      have ih_lift (j : Fin N) :
          Integrable (fun p : NoiseSpace H Ξ N (k + 1) ↦ ‖sys.coupledState k p.1 j‖ ^ 2)
            (noiseMeasure sys.ν μ₀ N (k + 1)) := by
        refine ⟨(((measurable_pi_apply j |>.comp
            (sys.measurable_coupledState k |>.comp measurable_fst)).norm.pow_const
            2)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm]
        have heq : (∫⁻ p : NoiseSpace H Ξ N (k + 1), ‖‖sys.coupledState k p.1 j‖ ^ 2‖ₑ
            ∂noiseMeasure sys.ν μ₀ N (k + 1)) =
            ∫⁻ ω : NoiseSpace H Ξ N k, ‖‖sys.coupledState k ω j‖ ^ 2‖ₑ
              ∂noiseMeasure sys.ν μ₀ N k := by
          have hlm := lintegral_map (μ := noiseMeasure sys.ν μ₀ N (k + 1)) (g := Prod.fst)
            ((((measurable_pi_apply j).comp (sys.measurable_coupledState k)).norm.pow_const
              2).enorm) measurable_fst
          rw [hP_fst] at hlm
          exact hlm.symm
        rw [heq]
        exact (ih j).hasFiniteIntegral
      have hν_eval : ((Measure.pi fun _ : Fin N ↦ sys.ν).map (Function.eval i)) = sys.ν :=
        (measurePreserving_eval (fun _ : Fin N ↦ sys.ν) i).map_eq
      have hP_snd : (noiseMeasure sys.ν μ₀ N (k + 1)).map (fun p ↦ p.2 i) = sys.ν := by
        change (noiseMeasure sys.ν μ₀ N (k + 1)).map (Function.eval i ∘ Prod.snd) = sys.ν
        have hsnd : (noiseMeasure sys.ν μ₀ N (k + 1)).map Prod.snd =
            Measure.pi fun _ : Fin N ↦ sys.ν := Measure.snd_prod
        rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, hsnd, hν_eval]
      have hmom_lift :
          Integrable (fun p : NoiseSpace H Ξ N (k + 1) ↦ ‖sys.F 0 δ₀ (p.2 i)‖ ^ 2)
            (noiseMeasure sys.ν μ₀ N (k + 1)) := by
        refine ⟨((sys.hMeas 0 δ₀ |>.comp (measurable_pi_apply i |>.comp
            measurable_snd)).norm.pow_const 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm]
        have heq : (∫⁻ p : NoiseSpace H Ξ N (k + 1), ‖‖sys.F 0 δ₀ (p.2 i)‖ ^ 2‖ₑ
            ∂noiseMeasure sys.ν μ₀ N (k + 1)) = ∫⁻ ξ, ‖‖sys.F 0 δ₀ ξ‖ ^ 2‖ₑ ∂sys.ν := by
          rw [← lintegral_map ((sys.hMeas 0 δ₀).norm.pow_const 2).enorm
            (measurable_pi_apply i |>.comp measurable_snd), hP_snd]
        rw [heq]
        exact sys.hMom.hasFiniteIntegral
      have hemp_sq (p : NoiseSpace H Ξ N (k + 1)) :
          dist (empiricalW2 (0 : H) (sys.coupledState k p.1)) δ₀ ^ 2 ≤
            (N : ℝ)⁻¹ * ∑ j : Fin N, ‖sys.coupledState k p.1 j‖ ^ 2 := by
        have hdir : empiricalW2 (0 : H) (fun _ : Fin N ↦ (0 : H)) = δ₀ := by
          apply WassersteinPProbability.ext
          apply ProbabilityMeasure.toMeasure_injective
          ext s hs
          rw [empiricalW2_toProbabilityMeasure, empiricalMeasure_apply _ hs]
          change _ = (Measure.dirac (0 : H) : Measure H) s
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs]
          by_cases h0 : (0 : H) ∈ s
          · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
            rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
              inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
          · simp only [Set.indicator_of_notMem h0, mul_zero]
        rw [← hdir]
        simpa only [dist_zero_right] using
          empiricalW2_dist_sq_le_avg (0 : H) (sys.coupledState k p.1) (fun _ ↦ 0)
      have hdom : Integrable (fun p : NoiseSpace H Ξ N (k + 1) ↦
          3 * sys.Lx ^ 2 * ‖sys.coupledState k p.1 i‖ ^ 2 +
            3 * sys.Lμ ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖sys.coupledState k p.1 j‖ ^ 2) +
            3 * ‖sys.F 0 δ₀ (p.2 i)‖ ^ 2) (noiseMeasure sys.ν μ₀ N (k + 1)) :=
        (((ih_lift i).const_mul _).add (((integrable_finsetSum _ fun j _ ↦ ih_lift j).const_mul
          _).const_mul _)).add (hmom_lift.const_mul _)
      refine hdom.mono' (((measurable_pi_apply i |>.comp
          (sys.measurable_coupledState (k + 1))).norm.pow_const 2)).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖sys.coupledState (k + 1) p i‖ ≤
          sys.Lx * ‖sys.coupledState k p.1 i‖ +
            sys.Lμ * dist (empiricalW2 (0 : H) (sys.coupledState k p.1)) δ₀ +
            ‖sys.F 0 δ₀ (p.2 i)‖ := by
        change ‖sys.F (sys.coupledState k p.1 i)
            (empiricalW2 (0 : H) (sys.coupledState k p.1)) (p.2 i)‖ ≤ _
        have h1 := sys.hLip (sys.coupledState k p.1 i) 0
          (empiricalW2 (0 : H) (sys.coupledState k p.1)) δ₀ (p.2 i)
        rw [sub_zero] at h1
        calc ‖sys.F _ _ (p.2 i)‖
            ≤ ‖sys.F _ _ (p.2 i) - sys.F 0 δ₀ (p.2 i)‖ + ‖sys.F 0 δ₀ (p.2 i)‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ _ := by linarith
      have hsq3 (a₁ a₂ a₃ : ℝ) : (a₁ + a₂ + a₃) ^ 2 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
        nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₃), sq_nonneg (a₃ - a₁)]
      calc ‖sys.coupledState (k + 1) p i‖ ^ 2
          ≤ (sys.Lx * ‖sys.coupledState k p.1 i‖ +
              sys.Lμ * dist (empiricalW2 (0 : H) (sys.coupledState k p.1)) δ₀ +
              ‖sys.F 0 δ₀ (p.2 i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 3 * ((sys.Lx * ‖sys.coupledState k p.1 i‖) ^ 2 +
              (sys.Lμ * dist (empiricalW2 (0 : H) (sys.coupledState k p.1)) δ₀) ^ 2 +
              ‖sys.F 0 δ₀ (p.2 i)‖ ^ 2) := hsq3 _ _ _
        _ ≤ 3 * sys.Lx ^ 2 * ‖sys.coupledState k p.1 i‖ ^ 2 +
              3 * sys.Lμ ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖sys.coupledState k p.1 j‖ ^ 2) +
              3 * ‖sys.F 0 δ₀ (p.2 i)‖ ^ 2 := by
            have hle := hemp_sq p
            have hLμ2 : 0 ≤ 3 * sys.Lμ ^ 2 := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hle hLμ2]

/-- Maximum particle-wise `L²` synchronization error at discrete step `k`. -/
def chaosErrorL2 {N : ℕ} [NeZero N] (μ₀ : WassersteinPProbability 2 (0 : H)) (k : ℕ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
    Real.sqrt (∫ ω : NoiseSpace H Ξ N k, ‖sys.coupledState k ω i - sys.limitState μ₀ k ω i‖ ^ 2
      ∂noiseMeasure sys.ν μ₀ N k)

/-- Expected empirical `W₂` error of the i.i.d. McKean–Vlasov particles at step `k`. -/
def empErrorL2 (N : ℕ) [NeZero N] (μ₀ : WassersteinPProbability 2 (0 : H)) (k : ℕ) : ℝ :=
  Real.sqrt (∫ x : Fin N → H, dist (empiricalW2 (0 : H) x) (sys.mckeanVlasovLaw μ₀ k) ^ 2
    ∂(Measure.pi fun _ : Fin N ↦ ((sys.mckeanVlasovLaw μ₀ k).toProbabilityMeasure : Measure H)))

lemma chaosErrorL2_nonneg {N : ℕ} [NeZero N] (μ₀ : WassersteinPProbability 2 (0 : H)) (k : ℕ) :
    0 ≤ sys.chaosErrorL2 (N := N) μ₀ k :=
  le_trans (Real.sqrt_nonneg _)
    (Finset.le_sup' (fun i : Fin N ↦ Real.sqrt (∫ ω : NoiseSpace H Ξ N k,
      ‖sys.coupledState k ω i - sys.limitState μ₀ k ω i‖ ^ 2 ∂noiseMeasure sys.ν μ₀ N k))
      (Finset.mem_univ ⟨0, NeZero.pos N⟩))

lemma chaosErrorL2_zero {N : ℕ} [NeZero N] (μ₀ : WassersteinPProbability 2 (0 : H)) :
    sys.chaosErrorL2 (N := N) μ₀ 0 = 0 := by
  refine le_antisymm ?_ (sys.chaosErrorL2_nonneg μ₀ 0)
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  simp [coupledState, limitState]

lemma chaosErrorL2_succ_le {N : ℕ} [NeZero N] (μ₀ : WassersteinPProbability 2 (0 : H)) (k : ℕ) :
    sys.chaosErrorL2 (N := N) μ₀ (k + 1) ≤
      (sys.Lx + sys.Lμ) * sys.chaosErrorL2 (N := N) μ₀ k +
        sys.Lμ * sys.empErrorL2 N μ₀ k := by
  let PN := noiseMeasure sys.ν μ₀ N k
  let PN1 := noiseMeasure sys.ν μ₀ N (k + 1)
  have hP_fst : PN1.map Prod.fst = PN := Measure.fst_prod
  have hdiff_int (j : Fin N) :
      Integrable (fun ω : NoiseSpace H Ξ N k ↦
        ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2) PN := by
    have h1 := sys.integrable_coupledState_sq μ₀ k j
    have h2 := sys.integrable_limitState_sq μ₀ k j
    refine (h1.add h2 |>.const_mul 2).mono' (((measurable_pi_apply j |>.comp
        (sys.measurable_coupledState k) |>.sub (measurable_pi_apply j |>.comp
        (sys.measurable_limitState μ₀ k))).norm.pow_const 2)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri := norm_sub_le (sys.coupledState k ω j) (sys.limitState μ₀ k ω j)
    nlinarith [sq_nonneg (‖sys.coupledState k ω j‖ - ‖sys.limitState μ₀ k ω j‖),
      pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hdiff_lift (j : Fin N) :
      Integrable (fun p : NoiseSpace H Ξ N (k + 1) ↦
        ‖sys.coupledState k p.1 j - sys.limitState μ₀ k p.1 j‖ ^ 2) PN1 := by
    refine ⟨(((measurable_pi_apply j |>.comp
        (sys.measurable_coupledState k |>.comp measurable_fst) |>.sub
        (measurable_pi_apply j |>.comp
        (sys.measurable_limitState μ₀ k |>.comp measurable_fst))).norm.pow_const
        2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (∫⁻ p : NoiseSpace H Ξ N (k + 1),
        ‖‖sys.coupledState k p.1 j - sys.limitState μ₀ k p.1 j‖ ^ 2‖ₑ ∂PN1) =
        ∫⁻ ω : NoiseSpace H Ξ N k,
          ‖‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2‖ₑ ∂PN := by
      have hlm := lintegral_map (μ := PN1) (g := Prod.fst)
        ((((measurable_pi_apply j).comp (sys.measurable_coupledState k) |>.sub
          ((measurable_pi_apply j).comp (sys.measurable_limitState μ₀ k))).norm.pow_const
          2).enorm) measurable_fst
      rw [hP_fst] at hlm
      exact hlm.symm
    rw [heq]
    exact (hdiff_int j).hasFiniteIntegral
  have hdiff_exp_lift (j : Fin N) :
      (∫ p : NoiseSpace H Ξ N (k + 1),
        ‖sys.coupledState k p.1 j - sys.limitState μ₀ k p.1 j‖ ^ 2 ∂PN1) =
        ∫ ω : NoiseSpace H Ξ N k,
          ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2 ∂PN := by
    have him := integral_map (μ := PN1) (φ := Prod.fst) measurable_fst.aemeasurable
      ((((measurable_pi_apply j).comp (sys.measurable_coupledState k) |>.sub
        ((measurable_pi_apply j).comp (sys.measurable_limitState μ₀ k))).norm.pow_const
        2)).aestronglyMeasurable
    rw [hP_fst] at him
    exact him.symm
  let R : NoiseSpace H Ξ N (k + 1) → ℝ := fun p ↦
    Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin N,
      ‖sys.coupledState k p.1 j - sys.limitState μ₀ k p.1 j‖ ^ 2)
  have hR_int : Integrable (fun p : NoiseSpace H Ξ N (k + 1) ↦ R p ^ 2) PN1 := by
    have hsq : (fun p : NoiseSpace H Ξ N (k + 1) ↦ R p ^ 2) =
        fun p ↦ (N : ℝ)⁻¹ * ∑ j : Fin N,
          ‖sys.coupledState k p.1 j - sys.limitState μ₀ k p.1 j‖ ^ 2 := by
      funext p
      exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hsq]
    exact (integrable_finsetSum _ fun j _ ↦ hdiff_lift j).const_mul _
  have hR_exp : Real.sqrt (∫ p : NoiseSpace H Ξ N (k + 1), R p ^ 2 ∂PN1) ≤
      sys.chaosErrorL2 (N := N) μ₀ k := by
    have hsq : (fun p : NoiseSpace H Ξ N (k + 1) ↦ R p ^ 2) =
        fun p ↦ (N : ℝ)⁻¹ * ∑ j : Fin N,
          ‖sys.coupledState k p.1 j - sys.limitState μ₀ k p.1 j‖ ^ 2 := by
      funext p
      exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hsq, integral_const_mul, integral_finsetSum _ fun j _ ↦ hdiff_lift j]
    simp_rw [hdiff_exp_lift]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hj_le (j : Fin N) :
        (∫ ω : NoiseSpace H Ξ N k,
          ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2 ∂PN) ≤
          sys.chaosErrorL2 (N := N) μ₀ k ^ 2 := by
      have hs := Finset.le_sup' (fun i : Fin N ↦ Real.sqrt (∫ ω : NoiseSpace H Ξ N k,
        ‖sys.coupledState k ω i - sys.limitState μ₀ k ω i‖ ^ 2 ∂PN)) (Finset.mem_univ j)
      have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq'
    have hbound : (N : ℝ)⁻¹ * ∑ j : Fin N, (∫ ω : NoiseSpace H Ξ N k,
        ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2 ∂PN) ≤
        sys.chaosErrorL2 (N := N) μ₀ k ^ 2 := by
      calc (N : ℝ)⁻¹ * ∑ j : Fin N, _
          ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, sys.chaosErrorL2 (N := N) μ₀ k ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_le j)
              (inv_nonneg.mpr hNpos.le)
        _ = sys.chaosErrorL2 (N := N) μ₀ k ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hNpos.ne', one_mul]
    exact Real.sqrt_le_iff.mpr ⟨sys.chaosErrorL2_nonneg μ₀ k, hbound⟩
  let E : NoiseSpace H Ξ N (k + 1) → ℝ := fun p ↦
    dist (empiricalW2 (0 : H) (sys.limitState μ₀ k p.1)) (sys.mckeanVlasovLaw μ₀ k)
  let μk := sys.mckeanVlasovLaw μ₀ k
  let Pμ : Measure (Fin N → H) := Measure.pi fun _ : Fin N ↦ (μk.toProbabilityMeasure : Measure H)
  have hlaw_lift : PN1.map (fun p : NoiseSpace H Ξ N (k + 1) ↦ sys.limitState μ₀ k p.1) = Pμ := by
    change PN1.map (sys.limitState μ₀ k ∘ Prod.fst) = Pμ
    rw [← Measure.map_map (sys.measurable_limitState μ₀ k) measurable_fst, hP_fst,
      sys.limitState_law_eq μ₀ k]
  have hE_meas : Measurable E :=
    (measurable_empiricalW2_dist (0 : H) μk).comp
      ((sys.measurable_limitState μ₀ k).comp measurable_fst)
  have hE_sq_Pμ : Integrable (fun x : Fin N → H ↦ dist (empiricalW2 (0 : H) x) μk ^ 2) Pμ := by
    let diracO := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
    have hmom_k : Integrable (fun y : H ↦ dist y 0 ^ 2)
        (μk.toProbabilityMeasure : Measure H) := integrable_dist_sq_of_w2 μk
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hdom_j (j : Fin N) : Integrable (fun x : Fin N → H ↦ dist (x j) 0 ^ 2) Pμ := by
      refine ⟨((measurable_pi_apply j).dist measurable_const |>.pow_const
          2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hm := (measurePreserving_eval
        (fun _ : Fin N ↦ (μk.toProbabilityMeasure : Measure H)) j).map_eq
      change (∫⁻ x : Fin N → H, ‖dist (x j) 0 ^ 2‖ₑ ∂Pμ) < ∞
      have hlm := lintegral_map (μ := Pμ) (g := Function.eval j)
        (by fun_prop : Measurable fun y : H ↦ ‖dist y 0 ^ 2‖ₑ) (measurable_pi_apply j)
      rw [hm] at hlm
      rw [← hlm]
      exact hmom_k.hasFiniteIntegral
    have hdom : Integrable (fun x : Fin N → H ↦
        2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, dist (x j) 0 ^ 2) + 2 * dist diracO μk ^ 2) Pμ :=
      ((integrable_finsetSum _ fun j _ ↦ hdom_j j).const_mul _ |>.const_mul _).add
        (integrable_const _)
    refine hdom.mono' (((continuous_empiricalW2 (0 : H)).dist continuous_const).pow
        2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq_o : empiricalW2 (0 : H) (fun _ : Fin N ↦ 0) = diracO := by
      apply WassersteinPProbability.ext; apply ProbabilityMeasure.toMeasure_injective
      ext s hs; rw [empiricalW2_toProbabilityMeasure, empiricalMeasure_apply _ hs]
      change _ = (Measure.dirac (0 : H) : Measure H) s
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : H) ∈ s
      · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
          inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
      · simp only [Set.indicator_of_notMem h0, mul_zero]
    have hdx0 := empiricalW2_dist_sq_le_avg (0 : H) x (fun _ : Fin N ↦ 0)
    rw [heq_o] at hdx0
    have htri := dist_triangle (empiricalW2 (0 : H) x) diracO μk
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    linarith [pow_le_pow_left₀ dist_nonneg htri 2, hsq2 (dist (empiricalW2 (0 : H) x) diracO)
      (dist diracO μk)]
  have hE_int : Integrable (fun p : NoiseSpace H Ξ N (k + 1) ↦ E p ^ 2) PN1 := by
    refine ⟨(hE_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (∫⁻ p : NoiseSpace H Ξ N (k + 1), ‖E p ^ 2‖ₑ ∂PN1) =
        ∫⁻ x : Fin N → H, ‖dist (empiricalW2 (0 : H) x) μk ^ 2‖ₑ ∂Pμ := by
      have hlm := lintegral_map (μ := PN1)
        (g := fun p : NoiseSpace H Ξ N (k + 1) ↦ sys.limitState μ₀ k p.1)
        ((measurable_empiricalW2_dist (0 : H) μk).pow_const 2).enorm
        ((sys.measurable_limitState μ₀ k).comp measurable_fst)
      rw [hlaw_lift] at hlm
      exact hlm.symm
    rw [heq]
    exact hE_sq_Pμ.hasFiniteIntegral
  have hE_exp : Real.sqrt (∫ p : NoiseSpace H Ξ N (k + 1), E p ^ 2 ∂PN1) =
      sys.empErrorL2 N μ₀ k := by
    congr 1
    have him := integral_map (μ := PN1)
      (φ := fun p : NoiseSpace H Ξ N (k + 1) ↦ sys.limitState μ₀ k p.1)
      ((sys.measurable_limitState μ₀ k).comp measurable_fst).aemeasurable
      ((measurable_empiricalW2_dist (0 : H) μk).pow_const 2).aestronglyMeasurable
    rw [hlaw_lift] at him
    exact him.symm
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  let Di : NoiseSpace H Ξ N (k + 1) → ℝ := fun p ↦
    ‖sys.coupledState k p.1 i - sys.limitState μ₀ k p.1 i‖
  have hDi_meas : Measurable Di :=
    (measurable_pi_apply i |>.comp (sys.measurable_coupledState k |>.comp measurable_fst) |>.sub
      (measurable_pi_apply i |>.comp
        (sys.measurable_limitState μ₀ k |>.comp measurable_fst))).norm
  have hR_meas : Measurable R :=
    ((Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j |>.comp (sys.measurable_coupledState k |>.comp
        measurable_fst) |>.sub (measurable_pi_apply j |>.comp
        (sys.measurable_limitState μ₀ k |>.comp measurable_fst))).norm.pow_const
        2)).const_mul _).sqrt
  let Dsucc : NoiseSpace H Ξ N (k + 1) → ℝ := fun p ↦
    ‖sys.coupledState (k + 1) p i - sys.limitState μ₀ (k + 1) p i‖
  have hDsucc_int : Integrable (fun p : NoiseSpace H Ξ N (k + 1) ↦ Dsucc p ^ 2) PN1 := by
    have h1 := sys.integrable_coupledState_sq μ₀ (k + 1) i
    have h2 := sys.integrable_limitState_sq μ₀ (k + 1) i
    refine (h1.add h2 |>.const_mul 2).mono' (((measurable_pi_apply i |>.comp
        (sys.measurable_coupledState (k + 1)) |>.sub (measurable_pi_apply i |>.comp
        (sys.measurable_limitState μ₀ (k + 1)))).norm.pow_const 2)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri := norm_sub_le (sys.coupledState (k + 1) p i) (sys.limitState μ₀ (k + 1) p i)
    nlinarith [sq_nonneg (‖sys.coupledState (k + 1) p i‖ -
      ‖sys.limitState μ₀ (k + 1) p i‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hpw_succ (p : NoiseSpace H Ξ N (k + 1)) :
      Dsucc p ≤ sys.Lx * Di p + sys.Lμ * R p + sys.Lμ * E p := by
    change ‖sys.F (sys.coupledState k p.1 i) (empiricalW2 (0 : H) (sys.coupledState k p.1))
          (p.2 i) - sys.F (sys.limitState μ₀ k p.1 i) μk (p.2 i)‖ ≤ _
    have hlip := sys.hLip (sys.coupledState k p.1 i) (sys.limitState μ₀ k p.1 i)
      (empiricalW2 (0 : H) (sys.coupledState k p.1)) μk (p.2 i)
    have htri := dist_triangle (empiricalW2 (0 : H) (sys.coupledState k p.1))
      (empiricalW2 (0 : H) (sys.limitState μ₀ k p.1)) μk
    have havg : dist (empiricalW2 (0 : H) (sys.coupledState k p.1))
        (empiricalW2 (0 : H) (sys.limitState μ₀ k p.1)) ≤ R p := by
      have h1 := empiricalW2_dist_sq_le_avg (0 : H) (sys.coupledState k p.1)
        (sys.limitState μ₀ k p.1)
      simp_rw [dist_eq_norm] at h1
      exact Real.le_sqrt_of_sq_le h1
    have := mul_le_mul_of_nonneg_left (htri.trans (add_le_add havg le_rfl)) sys.hLμ
    linarith
  let RHS1 : NoiseSpace H Ξ N (k + 1) → ℝ := fun p ↦ sys.Lx * Di p + sys.Lμ * R p
  let RHS2 : NoiseSpace H Ξ N (k + 1) → ℝ := fun p ↦ sys.Lμ * E p
  have hRHS1_sq : Integrable (fun p ↦ RHS1 p ^ 2) PN1 := by
    have h1 : Integrable (fun p ↦ (sys.Lx * Di p) ^ 2) PN1 := by
      simpa only [mul_pow] using (hdiff_lift i).const_mul (sys.Lx ^ 2)
    have h2 : Integrable (fun p ↦ (sys.Lμ * R p) ^ 2) PN1 := by
      simpa only [mul_pow] using hR_int.const_mul (sys.Lμ ^ 2)
    refine (h1.add h2 |>.const_mul 2).mono' (((hDi_meas.const_mul _ |>.add
        (hR_meas.const_mul _)).pow_const 2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (sys.Lx * Di p - sys.Lμ * R p)]
  have hRHS2_sq : Integrable (fun p ↦ RHS2 p ^ 2) PN1 := by
    simpa only [RHS2, mul_pow] using hE_int.const_mul (sys.Lμ ^ 2)
  have hRHS_all_sq : Integrable (fun p ↦ (RHS1 p + RHS2 p) ^ 2) PN1 := by
    refine (hRHS1_sq.add hRHS2_sq |>.const_mul 2).mono' (((hDi_meas.const_mul _ |>.add
        (hR_meas.const_mul _)).add (hE_meas.const_mul _) |>.pow_const
        2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (RHS1 p - RHS2 p)]
  have hsq_mono : (∫ p, Dsucc p ^ 2 ∂PN1) ≤ ∫ p, (RHS1 p + RHS2 p) ^ 2 ∂PN1 :=
    integral_mono hDsucc_int hRHS_all_sq fun p ↦
      pow_le_pow_left₀ (norm_nonneg _) (hpw_succ p) 2
  have hMink1 := sqrt_integral_add_sq_le PN1 hRHS1_sq hRHS2_sq
    (integrable_mul_of_sq PN1
      ((hDi_meas.const_mul _).add (hR_meas.const_mul _)).aestronglyMeasurable
      (hE_meas.const_mul _).aestronglyMeasurable hRHS1_sq hRHS2_sq)
    (fun p ↦ add_nonneg (mul_nonneg sys.hLx (norm_nonneg _))
      (mul_nonneg sys.hLμ (Real.sqrt_nonneg _)))
    (fun p ↦ mul_nonneg sys.hLμ dist_nonneg)
  have hMink2 := sqrt_integral_add_sq_le PN1
    (by simpa only [mul_pow] using (hdiff_lift i).const_mul (sys.Lx ^ 2) :
      Integrable (fun p ↦ (sys.Lx * Di p) ^ 2) PN1)
    (by simpa only [mul_pow] using hR_int.const_mul (sys.Lμ ^ 2) :
      Integrable (fun p ↦ (sys.Lμ * R p) ^ 2) PN1)
    (integrable_mul_of_sq PN1 (hDi_meas.const_mul _).aestronglyMeasurable
      (hR_meas.const_mul _).aestronglyMeasurable
      (by simpa only [mul_pow] using (hdiff_lift i).const_mul (sys.Lx ^ 2))
      (by simpa only [mul_pow] using hR_int.const_mul (sys.Lμ ^ 2)))
    (fun p ↦ mul_nonneg sys.hLx (norm_nonneg _))
    (fun p ↦ mul_nonneg sys.hLμ (Real.sqrt_nonneg _))
  have hDi_sqrt : Real.sqrt (∫ p, (sys.Lx * Di p) ^ 2 ∂PN1) ≤
      sys.Lx * sys.chaosErrorL2 (N := N) μ₀ k := by
    have heq : (∫ p, (sys.Lx * Di p) ^ 2 ∂PN1) = sys.Lx ^ 2 * ∫ p, Di p ^ 2 ∂PN1 := by
      simp_rw [mul_pow, integral_const_mul]
    rw [heq, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq sys.hLx]
    have hi_le := Finset.le_sup' (fun j : Fin N ↦ Real.sqrt (∫ ω : NoiseSpace H Ξ N k,
      ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2 ∂PN)) (Finset.mem_univ i)
    rw [← hdiff_exp_lift i] at hi_le
    exact mul_le_mul_of_nonneg_left hi_le sys.hLx
  have hR_sqrt : Real.sqrt (∫ p, (sys.Lμ * R p) ^ 2 ∂PN1) ≤
      sys.Lμ * sys.chaosErrorL2 (N := N) μ₀ k := by
    have heq : (∫ p, (sys.Lμ * R p) ^ 2 ∂PN1) = sys.Lμ ^ 2 * ∫ p, R p ^ 2 ∂PN1 := by
      simp_rw [mul_pow, integral_const_mul]
    rw [heq, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq sys.hLμ]
    exact mul_le_mul_of_nonneg_left hR_exp sys.hLμ
  have hE_sqrt : Real.sqrt (∫ p, RHS2 p ^ 2 ∂PN1) = sys.Lμ * sys.empErrorL2 N μ₀ k := by
    have heq : (∫ p, RHS2 p ^ 2 ∂PN1) = sys.Lμ ^ 2 * ∫ p, E p ^ 2 ∂PN1 := by
      simp_rw [RHS2, mul_pow, integral_const_mul]
    rw [heq, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq sys.hLμ, hE_exp]
  calc Real.sqrt (∫ p, Dsucc p ^ 2 ∂PN1)
      ≤ Real.sqrt (∫ p, (RHS1 p + RHS2 p) ^ 2 ∂PN1) := Real.sqrt_le_sqrt hsq_mono
    _ ≤ Real.sqrt (∫ p, RHS1 p ^ 2 ∂PN1) + Real.sqrt (∫ p, RHS2 p ^ 2 ∂PN1) := hMink1
    _ ≤ Real.sqrt (∫ p, (sys.Lx * Di p) ^ 2 ∂PN1) +
          Real.sqrt (∫ p, (sys.Lμ * R p) ^ 2 ∂PN1) + sys.Lμ * sys.empErrorL2 N μ₀ k := by
        linarith [hMink2, hE_sqrt]
    _ ≤ sys.Lx * sys.chaosErrorL2 (N := N) μ₀ k + sys.Lμ * sys.chaosErrorL2 (N := N) μ₀ k +
          sys.Lμ * sys.empErrorL2 N μ₀ k := by linarith [hDi_sqrt, hR_sqrt]
    _ = (sys.Lx + sys.Lμ) * sys.chaosErrorL2 (N := N) μ₀ k +
          sys.Lμ * sys.empErrorL2 N μ₀ k := by ring

/-- **Sznitman propagation of chaos in discrete time (`23.21`, `20.04`).** For any fixed horizon
`k : ℕ`, both the worst-particle synchronous `L²` discrepancy
`sup_i 𝔼[‖X^{i,N}_k - X̄^i_k‖²]` and the empirical `W₂²` discrepancy
`𝔼[W₂(μ̂^N_k, μ_k)²]` converge to `0` as `N → ∞` on any separable Hilbert space `H`
[sznitman1991].

Adaptation: differs from [sznitman1991], Chapter I, Theorem 1.4 by formalizing a general
discrete-time `(L_x, L_μ)`-Lipschitz McKean–Vlasov dynamics on arbitrary separable real Hilbert
spaces via the Borel-quantization empirical `W₂` law of large numbers. -/
@[main_result, cite sznitman1991 "Chapter I, Theorem 1.4 (Propagation of chaos)"
  (relation := adapted)]
theorem discrete_mckeanVlasov_propagation_of_chaos
    (μ₀ : WassersteinPProbability 2 (0 : H)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        Finset.sup' Finset.univ ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
          fun i : Fin (n + 1) ↦
            ∫ ω : NoiseSpace H Ξ (n + 1) k,
              ‖sys.coupledState k ω i - sys.limitState μ₀ k ω i‖ ^ 2
                ∂noiseMeasure sys.ν μ₀ (n + 1) k) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        ∫ ω : NoiseSpace H Ξ (n + 1) k,
          dist (empiricalW2 (0 : H) (sys.coupledState k ω)) (sys.mckeanVlasovLaw μ₀ k) ^ 2
            ∂noiseMeasure sys.ν μ₀ (n + 1) k) atTop (𝓝 0) := by
  have hemp (j : ℕ) :
      Tendsto (fun n : ℕ ↦ sys.empErrorL2 (n + 1) μ₀ j) atTop (𝓝 0) := by
    have ht := empirical_wassersteinTwo_sq_convergence (0 : H) (sys.mckeanVlasovLaw μ₀ j)
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp ht)
    simpa only [Function.comp_def, Real.sqrt_zero, empErrorL2] using hsqrt
  have hchaos : ∀ m : ℕ,
      Tendsto (fun n : ℕ ↦ sys.chaosErrorL2 (N := n + 1) μ₀ m) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero =>
        simp_rw [sys.chaosErrorL2_zero]
        exact tendsto_const_nhds
    | succ m ih =>
        have hrhs : Tendsto (fun n : ℕ ↦
            (sys.Lx + sys.Lμ) * sys.chaosErrorL2 (N := n + 1) μ₀ m +
              sys.Lμ * sys.empErrorL2 (n + 1) μ₀ m) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul ih).add (tendsto_const_nhds.mul (hemp m))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
          (fun n ↦ sys.chaosErrorL2_nonneg (N := n + 1) μ₀ (m + 1))
          (fun n ↦ sys.chaosErrorL2_succ_le (N := n + 1) μ₀ m)
  have hsq_tend : Tendsto (fun n : ℕ ↦ sys.chaosErrorL2 (N := n + 1) μ₀ k ^ 2) atTop (𝓝 0) := by
    simpa using (hchaos k).pow 2
  have hpart1 :
      Tendsto (fun n : ℕ ↦
        Finset.sup' Finset.univ ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
          fun i : Fin (n + 1) ↦
            ∫ ω : NoiseSpace H Ξ (n + 1) k,
              ‖sys.coupledState k ω i - sys.limitState μ₀ k ω i‖ ^ 2
                ∂noiseMeasure sys.ν μ₀ (n + 1) k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend ?_ ?_
    · intro n
      exact le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.le_sup' (fun i : Fin (n + 1) ↦
          ∫ ω : NoiseSpace H Ξ (n + 1) k,
            ‖sys.coupledState k ω i - sys.limitState μ₀ k ω i‖ ^ 2
              ∂noiseMeasure sys.ν μ₀ (n + 1) k) (Finset.mem_univ ⟨0, Nat.succ_pos n⟩))
    · intro n
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hs := Finset.le_sup' (fun j : Fin (n + 1) ↦
        Real.sqrt (∫ ω : NoiseSpace H Ξ (n + 1) k,
          ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2
            ∂noiseMeasure sys.ν μ₀ (n + 1) k)) (Finset.mem_univ i)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  refine ⟨hpart1, ?_⟩
  let μk := sys.mckeanVlasovLaw μ₀ k
  have hemp_sq_tend :
      Tendsto (fun n : ℕ ↦ 2 * sys.chaosErrorL2 (N := n + 1) μ₀ k ^ 2 +
        2 * sys.empErrorL2 (n + 1) μ₀ k ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hsq_tend).add
      (tendsto_const_nhds.mul ((hemp k).pow 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hemp_sq_tend
    (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
  let N := n + 1
  let PN := noiseMeasure sys.ν μ₀ N k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  let diracO := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
  have hdiff_int (j : Fin N) :
      Integrable (fun ω : NoiseSpace H Ξ N k ↦
        ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2) PN := by
    refine ((sys.integrable_coupledState_sq μ₀ k j).add
      (sys.integrable_limitState_sq μ₀ k j) |>.const_mul 2).mono'
      (((measurable_pi_apply j |>.comp (sys.measurable_coupledState k) |>.sub
        (measurable_pi_apply j |>.comp (sys.measurable_limitState μ₀ k))).norm.pow_const
        2)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri := norm_sub_le (sys.coupledState k ω j) (sys.limitState μ₀ k ω j)
    nlinarith [sq_nonneg (‖sys.coupledState k ω j‖ - ‖sys.limitState μ₀ k ω j‖),
      pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hlim_law : PN.map (sys.limitState μ₀ k) =
      Measure.pi fun _ : Fin N ↦ (μk.toProbabilityMeasure : Measure H) :=
    sys.limitState_law_eq μ₀ k
  have hlim_emp_int :
      Integrable (fun ω : NoiseSpace H Ξ N k ↦
        dist (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) μk ^ 2) PN := by
    have hdom : Integrable (fun ω : NoiseSpace H Ξ N k ↦
        2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖sys.limitState μ₀ k ω j‖ ^ 2) +
          2 * dist diracO μk ^ 2) PN :=
      ((integrable_finsetSum _ fun j _ ↦ sys.integrable_limitState_sq μ₀ k j).const_mul _
        |>.const_mul _).add (integrable_const _)
    refine hdom.mono' (((measurable_empiricalW2_dist (0 : H) μk).comp
        (sys.measurable_limitState μ₀ k)).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq_o : empiricalW2 (0 : H) (fun _ : Fin N ↦ 0) = diracO := by
      apply WassersteinPProbability.ext; apply ProbabilityMeasure.toMeasure_injective
      ext s hs; rw [empiricalW2_toProbabilityMeasure, empiricalMeasure_apply _ hs]
      change _ = (Measure.dirac (0 : H) : Measure H) s
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : H) ∈ s
      · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
          inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
      · simp only [Set.indicator_of_notMem h0, mul_zero]
    have hdx0 := empiricalW2_dist_sq_le_avg (0 : H) (sys.limitState μ₀ k ω) (fun _ ↦ 0)
    rw [heq_o] at hdx0
    simp_rw [dist_zero_right] at hdx0
    have htri := dist_triangle (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) diracO μk
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    linarith [pow_le_pow_left₀ dist_nonneg htri 2,
      hsq2 (dist (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) diracO) (dist diracO μk)]
  have hcoup_emp_int :
      Integrable (fun ω : NoiseSpace H Ξ N k ↦
        dist (empiricalW2 (0 : H) (sys.coupledState k ω)) μk ^ 2) PN := by
    have hdom : Integrable (fun ω : NoiseSpace H Ξ N k ↦
        2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖sys.coupledState k ω j‖ ^ 2) +
          2 * dist diracO μk ^ 2) PN :=
      ((integrable_finsetSum _ fun j _ ↦ sys.integrable_coupledState_sq μ₀ k j).const_mul _
        |>.const_mul _).add (integrable_const _)
    refine hdom.mono' (((measurable_empiricalW2_dist (0 : H) μk).comp
        (sys.measurable_coupledState k)).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq_o : empiricalW2 (0 : H) (fun _ : Fin N ↦ 0) = diracO := by
      apply WassersteinPProbability.ext; apply ProbabilityMeasure.toMeasure_injective
      ext s hs; rw [empiricalW2_toProbabilityMeasure, empiricalMeasure_apply _ hs]
      change _ = (Measure.dirac (0 : H) : Measure H) s
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : H) ∈ s
      · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
          inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
      · simp only [Set.indicator_of_notMem h0, mul_zero]
    have hdx0 := empiricalW2_dist_sq_le_avg (0 : H) (sys.coupledState k ω) (fun _ ↦ 0)
    rw [heq_o] at hdx0
    simp_rw [dist_zero_right] at hdx0
    have htri := dist_triangle (empiricalW2 (0 : H) (sys.coupledState k ω)) diracO μk
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    linarith [pow_le_pow_left₀ dist_nonneg htri 2,
      hsq2 (dist (empiricalW2 (0 : H) (sys.coupledState k ω)) diracO) (dist diracO μk)]
  have hrhs_int :
      Integrable (fun ω : NoiseSpace H Ξ N k ↦
        2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2) +
          2 * dist (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) μk ^ 2) PN :=
    ((integrable_finsetSum _ fun j _ ↦ hdiff_int j).const_mul _ |>.const_mul _).add
      (hlim_emp_int.const_mul _)
  have hpw (ω : NoiseSpace H Ξ N k) :
      dist (empiricalW2 (0 : H) (sys.coupledState k ω)) μk ^ 2 ≤
        2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2) +
          2 * dist (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) μk ^ 2 := by
    have htri := dist_triangle (empiricalW2 (0 : H) (sys.coupledState k ω))
      (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) μk
    have havg := empiricalW2_dist_sq_le_avg (0 : H) (sys.coupledState k ω) (sys.limitState μ₀ k ω)
    simp_rw [dist_eq_norm] at havg
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    linarith [pow_le_pow_left₀ dist_nonneg htri 2,
      hsq2 (dist (empiricalW2 (0 : H) (sys.coupledState k ω))
        (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)))
        (dist (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) μk)]
  have hlim_emp_eq :
      (∫ ω : NoiseSpace H Ξ N k,
        dist (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) μk ^ 2 ∂PN) =
        sys.empErrorL2 N μ₀ k ^ 2 := by
    rw [empErrorL2, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← hlim_law,
      integral_map (sys.measurable_limitState μ₀ k).aemeasurable
        ((measurable_empiricalW2_dist (0 : H) μk).pow_const 2).aestronglyMeasurable]
  have havg_le :
      (N : ℝ)⁻¹ * ∑ j : Fin N, (∫ ω : NoiseSpace H Ξ N k,
        ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2 ∂PN) ≤
        sys.chaosErrorL2 (N := N) μ₀ k ^ 2 := by
    calc (N : ℝ)⁻¹ * ∑ j : Fin N, _
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, sys.chaosErrorL2 (N := N) μ₀ k ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr hNpos.le)
          have hs := Finset.le_sup' (fun i : Fin N ↦ Real.sqrt (∫ ω : NoiseSpace H Ξ N k,
            ‖sys.coupledState k ω i - sys.limitState μ₀ k ω i‖ ^ 2 ∂PN)) (Finset.mem_univ j)
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
          rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
      _ = sys.chaosErrorL2 (N := N) μ₀ k ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]
  calc ∫ ω : NoiseSpace H Ξ N k,
        dist (empiricalW2 (0 : H) (sys.coupledState k ω)) μk ^ 2 ∂PN
      ≤ ∫ ω : NoiseSpace H Ξ N k,
          (2 * ((N : ℝ)⁻¹ * ∑ j : Fin N,
            ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2) +
            2 * dist (empiricalW2 (0 : H) (sys.limitState μ₀ k ω)) μk ^ 2) ∂PN :=
        integral_mono hcoup_emp_int hrhs_int hpw
    _ = 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∫ ω : NoiseSpace H Ξ N k,
          ‖sys.coupledState k ω j - sys.limitState μ₀ k ω j‖ ^ 2 ∂PN) +
          2 * sys.empErrorL2 N μ₀ k ^ 2 := by
        rw [integral_add ((integrable_finsetSum _ fun j _ ↦ hdiff_int j).const_mul _ |>.const_mul _)
            (hlim_emp_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hdiff_int j, hlim_emp_eq]
    _ ≤ 2 * sys.chaosErrorL2 (N := N) μ₀ k ^ 2 + 2 * sys.empErrorL2 N μ₀ k ^ 2 := by
        gcongr

lemma mckeanVlasovStep_lipschitz (μ μ' : WassersteinPProbability 2 (0 : H)) :
    dist (sys.mckeanVlasovStep μ) (sys.mckeanVlasovStep μ') ≤
      (sys.Lx + sys.Lμ) * dist μ μ' := by
  obtain ⟨π₀, hπ₀, hcost₀⟩ :=
    ProbabilityTheory.WassersteinPProbability.exists_optimal_wassersteinPCoupling 2
      (μ.toProbabilityMeasure : Measure H) (μ'.toProbabilityMeasure : Measure H)
  have hprob_π₀ : IsProbabilityMeasure π₀ :=
    ⟨by
      rw [← Set.preimage_univ (f := Prod.fst),
        ← Measure.map_apply measurable_fst MeasurableSet.univ, hπ₀.1, measure_univ]⟩
  let Γ : Measure ((H × H) × Ξ) := π₀.prod sys.ν
  let mapBoth : (H × H) × Ξ → H × H :=
    fun p ↦ (sys.F p.1.1 μ p.2, sys.F p.1.2 μ' p.2)
  let proj1 : (H × H) × Ξ → H × Ξ := fun p ↦ (p.1.1, p.2)
  let proj2 : (H × H) × Ξ → H × Ξ := fun p ↦ (p.1.2, p.2)
  have hm_proj1 : Measurable proj1 := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hm_proj2 : Measurable proj2 := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hm_both : Measurable mapBoth :=
    ((sys.measurable_step μ).comp hm_proj1).prodMk ((sys.measurable_step μ').comp hm_proj2)
  let π₁ : Measure (H × H) := Γ.map mapBoth
  have hΓ_fst : Γ.map proj1 = (μ.toProbabilityMeasure : Measure H).prod sys.ν := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hm_proj1 (MeasurableSet.prod hs ht)]
    have hpre : proj1 ⁻¹' (s ×ˢ t) = (Prod.fst ⁻¹' s) ×ˢ t := rfl
    rw [hpre, Measure.prod_prod, ← Measure.map_apply measurable_fst hs, hπ₀.1]
  have hΓ_snd : Γ.map proj2 = (μ'.toProbabilityMeasure : Measure H).prod sys.ν := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hm_proj2 (MeasurableSet.prod hs ht)]
    have hpre : proj2 ⁻¹' (s ×ˢ t) = (Prod.snd ⁻¹' s) ×ˢ t := rfl
    rw [hpre, Measure.prod_prod, ← Measure.map_apply measurable_snd hs, hπ₀.2]
  have hcoup : IsCoupling π₁ ((sys.mckeanVlasovStep μ).toProbabilityMeasure : Measure H)
      ((sys.mckeanVlasovStep μ').toProbabilityMeasure : Measure H) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm_both]
      change Γ.map ((fun p : H × Ξ ↦ sys.F p.1 μ p.2) ∘ proj1) =
        ((μ.toProbabilityMeasure : Measure H).prod sys.ν).map (fun p : H × Ξ ↦ sys.F p.1 μ p.2)
      rw [← Measure.map_map (sys.measurable_step μ) hm_proj1, hΓ_fst]
    · rw [Measure.map_map measurable_snd hm_both]
      change Γ.map ((fun p : H × Ξ ↦ sys.F p.1 μ' p.2) ∘ proj2) =
        ((μ'.toProbabilityMeasure : Measure H).prod sys.ν).map
          (fun p : H × Ξ ↦ sys.F p.1 μ' p.2)
      rw [← Measure.map_map (sys.measurable_step μ') hm_proj2, hΓ_snd]
  have hcost := wassersteinPCost_le_lintegral (p := (2 : ℝ)) hcoup
  have hdist₀_sq : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π₀) = ENNReal.ofReal (dist μ μ' ^ 2) := by
    have hdr := WassersteinPProbability.dist_rpow_eq_cost μ μ'
    norm_num at hdr
    have hfin := WassersteinPProbability.wassersteinPCost_lt_top (p := 2) (by norm_num)
      μ.finiteMoment μ'.finiteMoment
    rw [hcost₀, hdr, ENNReal.ofReal_toReal hfin.ne]
  have hπ₀_sq : Integrable (fun z : H × H ↦ dist z.1 z.2 ^ 2) π₀ := by
    refine ⟨(by fun_prop : Measurable (fun z : H × H ↦ dist z.1 z.2 ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun z : H × H ↦ ‖dist z.1 z.2 ^ 2‖ₑ) = fun z ↦ edist z.1 z.2 ^ (2 : ℝ) := by
      funext z; rw [Real.enorm_of_nonneg (sq_nonneg _), edist_dist, ENNReal.rpow_two,
        ENNReal.ofReal_pow dist_nonneg]
    simp_rw [heq, hdist₀_sq]
    exact ENNReal.ofReal_lt_top
  have hm_sq : Measurable (fun z : H × H ↦ dist z.1 z.2 ^ 2) := by fun_prop
  have hfst : Γ.map Prod.fst = π₀ := Measure.fst_prod
  have hΓ_sq : Integrable (fun p : (H × H) × Ξ ↦ dist p.1.1 p.1.2 ^ 2) Γ := by
    refine ⟨(hm_sq.comp measurable_fst).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (∫⁻ p : (H × H) × Ξ, ‖dist p.1.1 p.1.2 ^ 2‖ₑ ∂Γ) =
        ∫⁻ z : H × H, ‖dist z.1 z.2 ^ 2‖ₑ ∂π₀ := by
      rw [← lintegral_map hm_sq.enorm measurable_fst, hfst]
    rw [heq]
    exact hπ₀_sq.hasFiniteIntegral
  have hΓ_exp : (∫ p : (H × H) × Ξ, dist p.1.1 p.1.2 ^ 2 ∂Γ) = dist μ μ' ^ 2 := by
    rw [← integral_map measurable_fst.aemeasurable hm_sq.aestronglyMeasurable, hfst,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hm_sq.aestronglyMeasurable]
    have heq : (fun z : H × H ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) =
        fun z ↦ edist z.1 z.2 ^ (2 : ℝ) := by
      funext z; rw [edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg]
    simp_rw [heq, hdist₀_sq, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hlin_bound : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π₁) =
      ∫⁻ p : (H × H) × Ξ, edist (mapBoth p).1 (mapBoth p).2 ^ (2 : ℝ) ∂Γ :=
    lintegral_map (by fun_prop) hm_both
  have hreal_bound : dist (sys.mckeanVlasovStep μ) (sys.mckeanVlasovStep μ') ^ 2 ≤
      (sys.Lx * dist μ μ' + sys.Lμ * dist μ μ') ^ 2 := by
    let D : (H × H) × Ξ → ℝ := fun p ↦ dist p.1.1 p.1.2
    have hD_int : Integrable (fun p ↦ (sys.Lx * D p) ^ 2) Γ := by
      simpa only [mul_pow] using hΓ_sq.const_mul (sys.Lx ^ 2)
    have hMink := sqrt_integral_add_sq_le Γ hD_int (integrable_const ((sys.Lμ * dist μ μ') ^ 2))
      (integrable_mul_of_sq Γ
        ((by fun_prop : Measurable fun p : (H × H) × Ξ ↦
          D p).const_mul sys.Lx).aestronglyMeasurable
        aestronglyMeasurable_const hD_int (integrable_const ((sys.Lμ * dist μ μ') ^ 2)))
      (fun p ↦ mul_nonneg sys.hLx dist_nonneg) (fun _ ↦ mul_nonneg sys.hLμ dist_nonneg)
    have hD_sqrt : Real.sqrt (∫ p, (sys.Lx * D p) ^ 2 ∂Γ) = sys.Lx * dist μ μ' := by
      have heq : (∫ p, (sys.Lx * D p) ^ 2 ∂Γ) = sys.Lx ^ 2 * ∫ p, dist p.1.1 p.1.2 ^ 2 ∂Γ := by
        simp_rw [D, mul_pow, integral_const_mul]
      rw [heq, hΓ_exp, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq sys.hLx,
        Real.sqrt_sq dist_nonneg]
    have hC_sqrt : Real.sqrt (∫ _p : (H × H) × Ξ, (sys.Lμ * dist μ μ') ^ 2 ∂Γ) =
        sys.Lμ * dist μ μ' := by
      rw [integral_const, smul_eq_mul, show Γ.real Set.univ = 1 from by simp [Measure.real],
        one_mul, Real.sqrt_sq (mul_nonneg sys.hLμ dist_nonneg)]
    have hsq_rhs : (∫ p : (H × H) × Ξ, (sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2 ∂Γ) ≤
        ((sys.Lx + sys.Lμ) * dist μ μ') ^ 2 := by
      have hsr : Real.sqrt (∫ p, (sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2 ∂Γ) ≤
          (sys.Lx + sys.Lμ) * dist μ μ' := by
        calc Real.sqrt _ ≤ _ := hMink
          _ = sys.Lx * dist μ μ' + sys.Lμ * dist μ μ' := by rw [hD_sqrt, hC_sqrt]
          _ = (sys.Lx + sys.Lμ) * dist μ μ' := by ring
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsr 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
    have hfin_int : Integrable (fun p : (H × H) × Ξ ↦
        (sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2) Γ := by
      refine (hD_int.add (integrable_const ((sys.Lμ * dist μ μ') ^ 2)) |>.const_mul 2).mono'
        (((by fun_prop : Measurable fun p ↦ sys.Lx * D p +
          sys.Lμ * dist μ μ').pow_const 2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (sys.Lx * D p - sys.Lμ * dist μ μ')]
    have hedist_le : (∫⁻ p : (H × H) × Ξ, edist (mapBoth p).1 (mapBoth p).2 ^ (2 : ℝ) ∂Γ) ≤
        ENNReal.ofReal (∫ p, (sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2 ∂Γ) := by
      have hp_le (p : (H × H) × Ξ) :
          edist (mapBoth p).1 (mapBoth p).2 ^ (2 : ℝ) ≤
            ENNReal.ofReal ((sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2) := by
        rw [ENNReal.rpow_two, edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg ?_ 2)
        rw [dist_eq_norm]
        simpa only [D, dist_eq_norm] using sys.hLip p.1.1 p.1.2 μ μ' p.2
      calc ∫⁻ p, edist (mapBoth p).1 (mapBoth p).2 ^ (2 : ℝ) ∂Γ
          ≤ ∫⁻ p, ENNReal.ofReal ((sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2) ∂Γ :=
            lintegral_mono hp_le
        _ = ENNReal.ofReal (∫ p, (sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2 ∂Γ) := by
            rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
              hfin_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
            exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mp
              hfin_int.hasFiniteIntegral).ne
    have hcost_real : dist (sys.mckeanVlasovStep μ) (sys.mckeanVlasovStep μ') ^ 2 ≤
        ∫ p, (sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2 ∂Γ := by
      have hdr := WassersteinPProbability.dist_rpow_eq_cost
        (sys.mckeanVlasovStep μ) (sys.mckeanVlasovStep μ')
      norm_num at hdr
      rw [hdr]
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hcost.trans_eq hlin_bound).trans hedist_le)
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal
    calc dist (sys.mckeanVlasovStep μ) (sys.mckeanVlasovStep μ') ^ 2
        ≤ ∫ p, (sys.Lx * D p + sys.Lμ * dist μ μ') ^ 2 ∂Γ := hcost_real
      _ ≤ ((sys.Lx + sys.Lμ) * dist μ μ') ^ 2 := hsq_rhs
      _ = (sys.Lx * dist μ μ' + sys.Lμ * dist μ μ') ^ 2 := by ring
  exact (sq_le_sq₀ dist_nonneg (add_nonneg (mul_nonneg sys.hLx dist_nonneg)
    (mul_nonneg sys.hLμ dist_nonneg))).mp hreal_bound |>.trans_eq (by ring)

/-- **Uniform-in-time contractive McKean–Vlasov propagation of chaos (`23.21`, `20.04`).** When
`L_x + L_μ < 1`, the McKean–Vlasov update admits a unique invariant equilibrium law `μ_* ∈ P₂(H)`
and starting at `μ_*` yields time-uniform synchronous `L²` chaos
`sup_{k : ℕ} sup_i 𝔼[‖X^{i,N}_k - X̄^i_k‖²] → 0` as `N → ∞` [sznitman1991].

Adaptation: differs from [sznitman1991], Chapter I, Theorem 1.4 by combining Banach fixed-point
existence on `WassersteinPProbability 2 0` with discrete synchronous coupling to obtain an
explicit time-uniform `L²` bound `(L_μ / (1 - L_x - L_μ))² 𝔼[W₂(μ̂^N, μ_*)²]`. -/
@[main_result, cite sznitman1991 "Chapter I, Theorem 1.4 (Uniform contractive propagation of chaos)"
  (relation := adapted)]
theorem discrete_mckeanVlasov_uniform_chaos (hcon : sys.Lx + sys.Lμ < 1) :
    ∃ μs : WassersteinPProbability 2 (0 : H),
      sys.mckeanVlasovStep μs = μs ∧
      (∀ (n k : ℕ) (i : Fin (n + 1)),
        ∫ ω : NoiseSpace H Ξ (n + 1) k,
          ‖sys.coupledState k ω i - sys.limitState μs k ω i‖ ^ 2
            ∂noiseMeasure sys.ν μs (n + 1) k ≤
          (sys.Lμ / (1 - (sys.Lx + sys.Lμ))) ^ 2 *
            ∫ x : Fin (n + 1) → H, dist (empiricalW2 (0 : H) x) μs ^ 2
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ (μs.toProbabilityMeasure : Measure H))) ∧
      (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (k : ℕ) (i : Fin (n + 1)),
        ∫ ω : NoiseSpace H Ξ (n + 1) k,
          ‖sys.coupledState k ω i - sys.limitState μs k ω i‖ ^ 2
            ∂noiseMeasure sys.ν μs (n + 1) k < ε) := by
  let q : ℝ≥0 := ⟨sys.Lx + sys.Lμ, add_nonneg sys.hLx sys.hLμ⟩
  have hq : q < 1 := hcon
  have hcw : ContractingWith q sys.mckeanVlasovStep := by
    refine ⟨hq, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro μ μ'
    exact sys.mckeanVlasovStep_lipschitz μ μ'
  let δ₀ := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
  obtain ⟨μs, hfix, _⟩ := hcw.exists_fixedPoint δ₀ (edist_ne_top _ _)
  have hlaw_const : ∀ k : ℕ, sys.mckeanVlasovLaw μs k = μs := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [mckeanVlasovLaw]
        rw [ih, hfix]
  have hemp_const (N : ℕ) [NeZero N] (k : ℕ) :
      sys.empErrorL2 N μs k = sys.empErrorL2 N μs 0 := by
    simp only [empErrorL2, hlaw_const]
  have hdenom : 0 < 1 - (sys.Lx + sys.Lμ) := sub_pos.mpr hcon
  have hstep_uni (N : ℕ) [NeZero N] :
      ∀ k : ℕ, sys.chaosErrorL2 (N := N) μs k ≤
        (sys.Lμ / (1 - (sys.Lx + sys.Lμ))) * sys.empErrorL2 N μs 0 := by
    intro k
    induction k with
    | zero =>
        rw [sys.chaosErrorL2_zero]
        exact mul_nonneg (div_nonneg sys.hLμ hdenom.le) (Real.sqrt_nonneg _)
    | succ k ih =>
        calc sys.chaosErrorL2 (N := N) μs (k + 1)
            ≤ (sys.Lx + sys.Lμ) * sys.chaosErrorL2 (N := N) μs k +
                sys.Lμ * sys.empErrorL2 N μs k := sys.chaosErrorL2_succ_le μs k
          _ ≤ (sys.Lx + sys.Lμ) *
                ((sys.Lμ / (1 - (sys.Lx + sys.Lμ))) * sys.empErrorL2 N μs 0) +
                sys.Lμ * sys.empErrorL2 N μs 0 := by
              rw [hemp_const]
              gcongr
              exact add_nonneg sys.hLx sys.hLμ
          _ = (sys.Lμ / (1 - (sys.Lx + sys.Lμ))) * sys.empErrorL2 N μs 0 := by
              field_simp [hdenom.ne']; ring
  refine ⟨μs, hfix, fun n k i ↦ ?_, fun ε hε ↦ ?_⟩
  · have hi_le := Finset.le_sup' (fun j : Fin (n + 1) ↦
      Real.sqrt (∫ ω : NoiseSpace H Ξ (n + 1) k,
        ‖sys.coupledState k ω j - sys.limitState μs k ω j‖ ^ 2
          ∂noiseMeasure sys.ν μs (n + 1) k)) (Finset.mem_univ i)
    have hbd := hi_le.trans (hstep_uni (n + 1) k)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbd 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at hsq
    simpa only [empErrorL2, mckeanVlasovLaw,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using hsq
  · have ht := empirical_wassersteinTwo_sq_convergence (0 : H) μs
    have hscale : Tendsto (fun n : ℕ ↦
        (sys.Lμ / (1 - (sys.Lx + sys.Lμ))) ^ 2 *
          ∫ x : Fin (n + 1) → H, dist (empiricalW2 (0 : H) x) μs ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ (μs.toProbabilityMeasure : Measure H)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ht
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hscale ε hε
    refine ⟨N₀, fun n hn k i ↦ ?_⟩
    have hle :
        (sys.Lμ / (1 - (sys.Lx + sys.Lμ))) ^ 2 *
          ∫ x : Fin (n + 1) → H, dist (empiricalW2 (0 : H) x) μs ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ (μs.toProbabilityMeasure : Measure H)) < ε := by
      have hd := hN₀ n hn
      have hnn : 0 ≤ (sys.Lμ / (1 - (sys.Lx + sys.Lμ))) ^ 2 *
          ∫ x : Fin (n + 1) → H, dist (empiricalW2 (0 : H) x) μs ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ (μs.toProbabilityMeasure : Measure H)) :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    have hi_le := Finset.le_sup' (fun j : Fin (n + 1) ↦
      Real.sqrt (∫ ω : NoiseSpace H Ξ (n + 1) k,
        ‖sys.coupledState k ω j - sys.limitState μs k ω j‖ ^ 2
          ∂noiseMeasure sys.ν μs (n + 1) k)) (Finset.mem_univ i)
    have hbd := hi_le.trans (hstep_uni (n + 1) k)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbd 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at hsq
    simp only [empErrorL2, mckeanVlasovLaw,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    exact hsq.trans_lt hle

end DiscreteMcKeanVlasov

end DiscreteMcKeanVlasov

end OptimizationDynamics.Transport
