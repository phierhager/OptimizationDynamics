/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.OccupancyFlow
public import OptimizationDynamics.Foundations.Probability.Kernel.WeightedTV
public import OptimizationDynamics.Game.Stochastic.GeneralPoliciesAndCorrelated
import OptimizationDynamics.Meta.Provenance

/-!
# Policy-induced transitions and individual value representations (`17.07`–`17.08`)

Builds directly on `GeneralPoliciesAndCorrelated.lean`,
`OptimizationDynamics.DecisionProcess.General.OccupancyFlow`, and
`OptimizationDynamics.Foundations.Probability.Kernel.WeightedTV` to formalize:

* **`17.07` (Policy-induced state transitions & Chapman–Kolmogorov kernels):**
  * `inducedStepKernel`, `inducedNStepKernel`, `inducedNonstationaryKernel`.
  * `chapman_kolmogorov_stationary`: semigroup identity `P^{m+n} = P^n ∘ₖ P^m`, pointwise
    Chapman–Kolmogorov integral law, and exact trajectory state-marginal propagation.
  * `chapman_kolmogorov_nonstationary`: inhomogeneous Chapman–Kolmogorov law for arbitrary
    sequences of correlated Markov policies.
  * `induced_transition_tv_nonexpansive`: total-variation nonexpansiveness of `n`-step induced
    transition kernels and linear `n * ε` multi-step policy-perturbation TV bound.
* **`17.08` (Individual full-history value functions & discounted occupation representation):**
  * `player_return_occupation_integral`: exact unnormalized and normalized discounted
    occupation-measure integral representation of `correlatedPlayerReturn` (reusing
    `GeneralMDP.unnormalizedOccupationMeasure` and
    `GeneralMDP.discountedReturn_eq_integral_unnormalizedOccupationMeasure`), plus stationary
    disintegration.
  * `player_return_horizon_unfolding`: exact finite-horizon truncation tail bound and one-step
    Bellman unfolding for stationary correlated policies.
  * `player_return_initial_law_decomposition`: uniform boundedness, initial-law TV Lipschitz
    continuity, and convex linearity in `μ₀`.
  * `stationary_value_lipschitz_in_policy_tv`: exact uniform sup-norm policy-perturbation bound
    `‖v₁ - v₂‖ ≤ (C_i / (1 - γ_i)²) * ε` under uniform kernel TV distance `≤ ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

namespace GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]

variable (G : GeneralMarkovGame ι S A)

/-! ### Part 1: Policy-induced state transitions & Chapman–Kolmogorov kernels (`17.07`) -/

section InducedTransitions

/-- One-step state-transition Markov kernel induced by a correlated stationary joint policy `γ`
(`17.07`). -/
noncomputable def inducedStepKernel (γ : CorrelatedStationaryPolicy ι S A) : Kernel S S :=
  G.transition.comp ((Kernel.id : Kernel S S).prod γ.kernel)

instance isMarkovKernel_inducedStepKernel (γ : CorrelatedStationaryPolicy ι S A) :
    IsMarkovKernel (G.inducedStepKernel γ) := by
  unfold inducedStepKernel; infer_instance

lemma inducedStepKernel_apply (γ : CorrelatedStationaryPolicy ι S A) (s : S)
    {E : Set S} (hE : MeasurableSet E) :
    G.inducedStepKernel γ s E = ∫⁻ a, G.transition (s, a) E ∂γ.kernel s := by
  dsimp only [inducedStepKernel]
  rw [Kernel.comp_apply, Measure.bind_apply hE G.transition.aemeasurable,
    Kernel.prod_apply, Kernel.id_apply,
    lintegral_prod _ (G.transition.measurable_coe hE).aemeasurable]
  exact lintegral_dirac' s (Measurable.lintegral_prod_right' (G.transition.measurable_coe hE))

/-- Exact agreement between `G.inducedStepKernel γ` and `(G.playerMDP i).policyTransition`. -/
lemma inducedStepKernel_eq_policyTransition (γ : CorrelatedStationaryPolicy ι S A) (i : ι) :
    G.inducedStepKernel γ = (G.playerMDP i).policyTransition γ.kernel := by
  ext s E hE
  rw [G.inducedStepKernel_apply γ s hE, (G.playerMDP i).policyTransition_apply γ.kernel s hE]
  rfl

/-- `n`-step homogeneous transition kernel `P_γ^n` induced by a correlated stationary policy `γ`. -/
noncomputable def inducedNStepKernel (γ : CorrelatedStationaryPolicy ι S A) : ℕ → Kernel S S
  | 0 => Kernel.id
  | n + 1 => (G.inducedStepKernel γ).comp (inducedNStepKernel γ n)

instance isMarkovKernel_inducedNStepKernel (γ : CorrelatedStationaryPolicy ι S A) :
    ∀ n : ℕ, IsMarkovKernel (G.inducedNStepKernel γ n)
  | 0 => by dsimp only [inducedNStepKernel]; infer_instance
  | n + 1 => by
    have := isMarkovKernel_inducedNStepKernel γ n
    dsimp only [inducedNStepKernel]; infer_instance

/-- Inhomogeneous transition kernel `P_{t, t+n}` induced by a sequence of correlated Markov
policies `seq : ℕ → CorrelatedStationaryPolicy ι S A`. -/
noncomputable def inducedNonstationaryKernel
    (seq : ℕ → CorrelatedStationaryPolicy ι S A) (t : ℕ) : ℕ → Kernel S S
  | 0 => Kernel.id
  | n + 1 => (G.inducedStepKernel (seq (t + n))).comp (inducedNonstationaryKernel seq t n)

instance isMarkovKernel_inducedNonstationaryKernel
    (seq : ℕ → CorrelatedStationaryPolicy ι S A) (t : ℕ) :
    ∀ n : ℕ, IsMarkovKernel (G.inducedNonstationaryKernel seq t n)
  | 0 => by dsimp only [inducedNonstationaryKernel]; infer_instance
  | n + 1 => by
    have := isMarkovKernel_inducedNonstationaryKernel seq t n
    dsimp only [inducedNonstationaryKernel]; infer_instance

/-- **Chapman–Kolmogorov semigroup law and marginal propagation for stationary correlated policies
(`17.07`, [puterman1994]).** For every correlated stationary policy `γ`, all `m n : ℕ`, state `s`,
measurable set `E`, and initial probability measure `μ₀`:
1. `P_γ^{m+n} = P_γ^n ∘ₖ P_γ^m`.
2. `P_γ^{m+n}(s, E) = ∫⁻ s', P_γ^n(s', E) ∂P_γ^m(s, ·)`.
3. `(G.playerMDP i).stateMarginal (stationaryPolicy γ.kernel) μ₀ n = P_γ^n ∘ₘ μ₀`.
This differs from [puterman1994] by establishing the kernel semigroup on arbitrary measurable
state spaces and compact metric Borel action spaces for multi-player correlated strategies. -/
@[main_result, cite puterman1994 "Section 2.1.6, Chapman-Kolmogorov transition semigroup"
  (relation := adapted)]
theorem chapman_kolmogorov_stationary
    (γ : CorrelatedStationaryPolicy ι S A) (m n : ℕ) :
    G.inducedNStepKernel γ (m + n) =
      (G.inducedNStepKernel γ n).comp (G.inducedNStepKernel γ m) ∧
    (∀ (s : S) {E : Set S}, MeasurableSet E →
      G.inducedNStepKernel γ (m + n) s E =
        ∫⁻ s', G.inducedNStepKernel γ n s' E ∂G.inducedNStepKernel γ m s) ∧
    (∀ (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      (G.playerMDP i).stateMarginal (GeneralMDP.stationaryPolicy γ.kernel) μ₀ n =
        G.inducedNStepKernel γ n ∘ₘ μ₀) := by
  have hck : ∀ k l : ℕ,
      G.inducedNStepKernel γ (k + l) =
        (G.inducedNStepKernel γ l).comp (G.inducedNStepKernel γ k) := by
    intro k l
    induction l with
    | zero =>
      simp only [add_zero, inducedNStepKernel, Kernel.id_comp]
    | succ l ih =>
      rw [← add_assoc, inducedNStepKernel, ih, inducedNStepKernel, Kernel.comp_assoc]
  have hpt : ∀ (s : S) {E : Set S}, MeasurableSet E →
      G.inducedNStepKernel γ (m + n) s E =
        ∫⁻ s', G.inducedNStepKernel γ n s' E ∂G.inducedNStepKernel γ m s := by
    intro s E hE
    rw [hck m n, Kernel.comp_apply,
      Measure.bind_apply hE (G.inducedNStepKernel γ n).aemeasurable]
  refine ⟨hck m n, hpt, fun i μ₀ _ ↦ ?_⟩
  clear hpt
  let M := G.playerMDP i
  induction n with
  | zero =>
    rw [M.stateMarginal_zero, inducedNStepKernel, Measure.id_comp]
  | succ n ih =>
    rw [M.stateMarginal_succ, M.jointMarginal_stationary_eq_compProd (μ := μ₀) γ.kernel n, ih,
      inducedNStepKernel, ← Measure.comp_assoc]
    ext E hE
    rw [Measure.bind_apply hE M.transition.aemeasurable,
      Measure.bind_apply hE (G.inducedStepKernel γ).aemeasurable,
      Measure.lintegral_compProd (M.transition.measurable_coe hE)]
    refine lintegral_congr fun s ↦ ?_
    exact (G.inducedStepKernel_apply γ s hE).symm

/-- **Inhomogeneous Chapman–Kolmogorov equation for nonstationary correlated policy sequences
(`17.07`, [puterman1994]).** For any sequence `seq : ℕ → CorrelatedStationaryPolicy ι S A` and all
`t m n : ℕ`, `P_{t, t+m+n} = P_{t+m, t+m+n} ∘ₖ P_{t, t+m}`. This differs from [puterman1994] by
working on arbitrary measurable state spaces and compact metric Borel multi-player action spaces.
-/
@[main_result, cite puterman1994 "Section 2.1.6, inhomogeneous Chapman-Kolmogorov equations"
  (relation := adapted)]
theorem chapman_kolmogorov_nonstationary
    (seq : ℕ → CorrelatedStationaryPolicy ι S A) (t m n : ℕ) :
    G.inducedNonstationaryKernel seq t (m + n) =
      (G.inducedNonstationaryKernel seq (t + m) n).comp
        (G.inducedNonstationaryKernel seq t m) := by
  induction n with
  | zero =>
    simp only [add_zero, inducedNonstationaryKernel, Kernel.id_comp]
  | succ n ih =>
    rw [← add_assoc, inducedNonstationaryKernel, ih, inducedNonstationaryKernel,
      Kernel.comp_assoc, add_assoc]

/-- Helper: TV distance between two Markov kernel pushforwards of the same finite measure `ν` is
bounded by the uniform pointwise kernel TV distance times `ν Set.univ`. -/
private lemma tvDist_bind_bind_le (K₁ K₂ : Kernel S S) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (ν : Measure S) [IsFiniteMeasure ν] {ε : ℝ≥0∞}
    (hε : ∀ s, tvDist (K₁ s) (K₂ s) ≤ ε) :
    tvDist (K₁ ∘ₘ ν) (K₂ ∘ₘ ν) ≤ ε * ν Set.univ := by
  by_cases hν0 : ν Set.univ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp hν0
    have hz1 : K₁ ∘ₘ (0 : Measure S) = 0 := by ext E hE; simp
    have hz2 : K₂ ∘ₘ (0 : Measure S) = 0 := by ext E hE; simp
    rw [hν, hz1, hz2, tvDist_self]; exact zero_le
  by_cases htop : ε = ∞
  · rw [htop, ENNReal.top_mul hν0]; exact le_top
  obtain ⟨f, hf, hfb, hach⟩ := exists_weightedTV_achieving (W := fun _ ↦ 1) measurable_const
    (μ := K₁ ∘ₘ ν) (ν := K₂ ∘ₘ ν) (by simp) (by simp)
  have hfi1 : Integrable f (K₁ ∘ₘ ν) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, NNReal.coe_one] using hfb x)
  have hfi2 : Integrable f (K₂ ∘ₘ ν) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, NNReal.coe_one] using hfb x)
  have hb1 := GeneralMDP.integral_bind_kernel K₁ ν hfi1
  have hb2 := GeneralMDP.integral_bind_kernel K₂ ν hfi2
  have hi1 : Integrable (fun s ↦ ∫ x, f x ∂K₁ s) ν :=
    Integrable.of_bound
      ((StronglyMeasurable.integral_kernel_prod_right' (κ := K₁)
        (f := fun p : S × S ↦ f p.2)
        (hf.stronglyMeasurable.comp_measurable measurable_snd)).measurable.aestronglyMeasurable) 1
      (Eventually.of_forall fun s ↦ by
        have hfs : Integrable f (K₁ s) := Integrable.of_bound hf.aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            simpa only [Real.norm_eq_abs, NNReal.coe_one] using hfb x)
        calc ‖∫ x, f x ∂K₁ s‖ ≤ ∫ x, ‖f x‖ ∂K₁ s := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (1 : ℝ) ∂K₁ s := integral_mono hfs.norm (integrable_const _) fun x ↦ by
              simpa only [Real.norm_eq_abs, NNReal.coe_one] using hfb x
          _ = 1 := by simp)
  have hi2 : Integrable (fun s ↦ ∫ x, f x ∂K₂ s) ν :=
    Integrable.of_bound
      ((StronglyMeasurable.integral_kernel_prod_right' (κ := K₂)
        (f := fun p : S × S ↦ f p.2)
        (hf.stronglyMeasurable.comp_measurable measurable_snd)).measurable.aestronglyMeasurable) 1
      (Eventually.of_forall fun s ↦ by
        have hfs : Integrable f (K₂ s) := Integrable.of_bound hf.aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            simpa only [Real.norm_eq_abs, NNReal.coe_one] using hfb x)
        calc ‖∫ x, f x ∂K₂ s‖ ≤ ∫ x, ‖f x‖ ∂K₂ s := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (1 : ℝ) ∂K₂ s := integral_mono hfs.norm (integrable_const _) fun x ↦ by
              simpa only [Real.norm_eq_abs, NNReal.coe_one] using hfb x
          _ = 1 := by simp)
  have hreal : (tvDist (K₁ ∘ₘ ν) (K₂ ∘ₘ ν)).toReal ≤ (ε * ν Set.univ).toReal := by
    rw [show tvDist (K₁ ∘ₘ ν) (K₂ ∘ₘ ν) = weightedTV (fun _ ↦ 1) (K₁ ∘ₘ ν) (K₂ ∘ₘ ν) from rfl,
      ← hach, hb1, hb2, ← integral_sub hi1 hi2]
    calc ∫ s, ((∫ x, f x ∂K₁ s) - (∫ x, f x ∂K₂ s)) ∂ν
        ≤ ∫ _, ε.toReal ∂ν := integral_mono (hi1.sub hi2) (integrable_const _) fun s ↦ by
          have hd := abs_integral_sub_le_weightedTV (W := fun _ ↦ 1) measurable_const hf hfb
            (μ := K₁ s) (ν := K₂ s) (by simp) (by simp)
          calc (∫ x, f x ∂K₁ s) - (∫ x, f x ∂K₂ s)
              ≤ |(∫ x, f x ∂K₁ s) - (∫ x, f x ∂K₂ s)| := le_abs_self _
            _ ≤ (tvDist (K₁ s) (K₂ s)).toReal := hd
            _ ≤ ε.toReal := ENNReal.toReal_mono htop (hε s)
      _ = ε.toReal * (ν Set.univ).toReal := by simp [Measure.real, mul_comm]
      _ = (ε * ν Set.univ).toReal := (ENNReal.toReal_mul).symm
  have hfin1 : tvDist (K₁ ∘ₘ ν) (K₂ ∘ₘ ν) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (tvDist_le_add_univ _ _)
  have hfin2 : ε * ν Set.univ ≠ ∞ := ENNReal.mul_ne_top htop (measure_ne_top ν Set.univ)
  exact (ENNReal.toReal_le_toReal hfin1 hfin2).mp hreal

/-- **Total-variation nonexpansiveness and multi-step policy-perturbation stability (`17.07`,
[hernandezlerma1996]).** Using `WeightedTV.tvDist_comp_le`:
1. Every `n`-step homogeneous transition kernel `P_γ^n` is nonexpansive in `tvDist`.
2. Every inhomogeneous transition kernel `P_{t, t+n}` is nonexpansive in `tvDist`.
3. If two correlated stationary policies satisfy `tvDist (P_{γ₁} s) (P_{γ₂} s) ≤ ε` uniformly in
   `s`, then `tvDist (P_{γ₁}^n ∘ₘ μ₀) (P_{γ₂}^n ∘ₘ μ₀) ≤ n * ε` for every probability measure `μ₀`.
This differs from [hernandezlerma1996] by proving the nonexpansiveness and perturbation bounds
directly for correlated multi-player stochastic game kernels on arbitrary measurable state spaces.
-/
@[main_result, cite hernandezlerma1996 "Chapter 2, total-variation Markov kernel stability"
  (relation := adapted)]
theorem induced_transition_tv_nonexpansive
    (γ₁ γ₂ : CorrelatedStationaryPolicy ι S A)
    (seq : ℕ → CorrelatedStationaryPolicy ι S A) (t n : ℕ)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (G.inducedNStepKernel γ₁ n ∘ₘ μ) (G.inducedNStepKernel γ₁ n ∘ₘ ν) ≤ tvDist μ ν ∧
    tvDist (G.inducedNonstationaryKernel seq t n ∘ₘ μ)
      (G.inducedNonstationaryKernel seq t n ∘ₘ ν) ≤ tvDist μ ν ∧
    (∀ {ε : ℝ≥0∞}, (∀ s, tvDist (G.inducedStepKernel γ₁ s) (G.inducedStepKernel γ₂ s) ≤ ε) →
      ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
        tvDist (G.inducedNStepKernel γ₁ n ∘ₘ μ₀) (G.inducedNStepKernel γ₂ n ∘ₘ μ₀) ≤ n * ε) := by
  refine ⟨tvDist_comp_le (G.inducedNStepKernel γ₁ n) μ ν,
    tvDist_comp_le (G.inducedNonstationaryKernel seq t n) μ ν, ?_⟩
  intro ε hε μ₀ _
  induction n with
  | zero =>
    simp only [inducedNStepKernel, Measure.id_comp, tvDist_self, Nat.cast_zero, zero_mul, le_rfl]
  | succ n ih =>
    rw [inducedNStepKernel, inducedNStepKernel, ← Measure.comp_assoc, ← Measure.comp_assoc]
    have htri := tvDist_triangle
      (G.inducedStepKernel γ₁ ∘ₘ (G.inducedNStepKernel γ₁ n ∘ₘ μ₀))
      (G.inducedStepKernel γ₁ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀))
      (G.inducedStepKernel γ₂ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀))
    have h1 := tvDist_comp_le (G.inducedStepKernel γ₁)
      (G.inducedNStepKernel γ₁ n ∘ₘ μ₀) (G.inducedNStepKernel γ₂ n ∘ₘ μ₀)
    have h2 : tvDist (G.inducedStepKernel γ₁ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀))
        (G.inducedStepKernel γ₂ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀)) ≤ ε := by
      have := tvDist_bind_bind_le (G.inducedStepKernel γ₁) (G.inducedStepKernel γ₂)
        (G.inducedNStepKernel γ₂ n ∘ₘ μ₀) hε
      simpa only [measure_univ, mul_one] using this
    calc tvDist (G.inducedStepKernel γ₁ ∘ₘ (G.inducedNStepKernel γ₁ n ∘ₘ μ₀))
          (G.inducedStepKernel γ₂ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀))
        ≤ tvDist (G.inducedStepKernel γ₁ ∘ₘ (G.inducedNStepKernel γ₁ n ∘ₘ μ₀))
            (G.inducedStepKernel γ₁ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀)) +
          tvDist (G.inducedStepKernel γ₁ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀))
            (G.inducedStepKernel γ₂ ∘ₘ (G.inducedNStepKernel γ₂ n ∘ₘ μ₀)) := htri
      _ ≤ n * ε + ε := add_le_add (h1.trans ih) h2
      _ = (n + 1 : ℕ) * ε := by push_cast; rw [add_mul, one_mul]

end InducedTransitions

/-! ### Part 2: Individual full-history values & discounted occupation measures (`17.08`) -/

section ValuesAndOccupation

/-- **Discounted occupation-measure integral representation of player returns (`17.08`,
[hernandezlerma1996], [puterman1994]).** Directly reusing
`GeneralMDP.unnormalizedOccupationMeasure` and `GeneralMDP.occupationMeasure`, for every correlated
full-history policy `π`, player `i`, and initial probability measure `μ₀`:
1. `G.correlatedPlayerReturn π i μ₀ = ∫ p, G.cost i p.1 p.2 ∂η_i`.
2. `G.correlatedPlayerReturn π i μ₀ = (1 - γ_i)⁻¹ * ∫ p, G.cost i p.1 p.2 ∂ν_i`.
3. For stationary correlated `γ`, the normalized occupation measure disintegrates as `ν_S ⊗ₘ γ`.
This differs from [hernandezlerma1996] by specializing the general occupation-flow theorem directly
to player-specific discounted multi-player stochastic game returns. -/
@[main_result, cite hernandezlerma1996 "Chapter 6, discounted occupation measure representation"
  (relation := adapted)]
theorem player_return_occupation_integral
    (π : CorrelatedHistoryPolicy ι S A) (γ : CorrelatedStationaryPolicy ι S A)
    (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let M := G.playerMDP i
    (G.correlatedPlayerReturn π i μ₀ =
      ∫ p, G.cost i p.1 p.2 ∂M.unnormalizedOccupationMeasure π.toPolicy μ₀) ∧
    (G.correlatedPlayerReturn π i μ₀ =
      (1 - (G.discount i : ℝ))⁻¹ *
        ∫ p, G.cost i p.1 p.2 ∂M.occupationMeasure π.toPolicy μ₀) ∧
    (M.occupationMeasure (GeneralMDP.stationaryPolicy γ.kernel) μ₀ =
      M.stateOccupationMeasure (GeneralMDP.stationaryPolicy γ.kernel) μ₀ ⊗ₘ γ.kernel) := by
  intro M
  exact ⟨M.discountedReturn_eq_integral_unnormalizedOccupationMeasure π.toPolicy μ₀,
    M.discountedReturn_eq_integral_occupationMeasure π.toPolicy μ₀,
    M.occupationMeasure_stationary_disintegrate γ.kernel μ₀⟩

/-- **Finite-horizon truncation bound and one-step Bellman unfolding (`17.08`, [puterman1994]).**
1. For every correlated full-history policy `π`, player `i`, initial probability measure `μ₀`, and
   horizon `T : ℕ`, truncating `G.correlatedPlayerReturn π i μ₀` to `T` stages incurs error at most
   `γ_i^T * C_i / (1 - γ_i)`.
2. For every correlated stationary policy `γ`, player `i`, and initial probability measure `μ₀`:
   `V_i(γ, μ₀) = ∫ s, (∫ a, G.cost i s a ∂γ s) ∂μ₀ + γ_i * V_i(γ, P_γ ∘ₘ μ₀)`.
This differs from [puterman1994] by proving the exact unfolding and truncation bounds for
multi-player correlated stochastic game policies on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Section 6.1, horizon truncation and Bellman unfolding"
  (relation := adapted)]
theorem player_return_horizon_unfolding
    (π : CorrelatedHistoryPolicy ι S A) (γ : CorrelatedStationaryPolicy ι S A)
    (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (T : ℕ) :
    let M := G.playerMDP i
    |G.correlatedPlayerReturn π i μ₀ -
        ∑ n ∈ Finset.range T, (G.discount i : ℝ) ^ n * M.stageCost π.toPolicy μ₀ n| ≤
      (G.discount i : ℝ) ^ T * M.costBound / (1 - (G.discount i : ℝ)) ∧
    (G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i μ₀ =
      (∫ s, (∫ a, G.cost i s a ∂γ.kernel s) ∂μ₀) +
        (G.discount i : ℝ) *
          G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i
            (G.inducedStepKernel γ ∘ₘ μ₀)) := by
  intro M
  constructor
  · have hsum : Summable (fun n : ℕ ↦ (M.discount : ℝ) ^ n * M.stageCost π.toPolicy μ₀ n) :=
      M.summable_discounted_stageCost π.toPolicy μ₀
    have hsplit : ∑' n : ℕ, (M.discount : ℝ) ^ n * M.stageCost π.toPolicy μ₀ n =
        (∑ n ∈ Finset.range T, (M.discount : ℝ) ^ n * M.stageCost π.toPolicy μ₀ n) +
          ∑' k : ℕ, (M.discount : ℝ) ^ (k + T) * M.stageCost π.toPolicy μ₀ (k + T) := by
      rw [← hsum.sum_add_tsum_nat_add T]
    have hdiff : G.correlatedPlayerReturn π i μ₀ -
        ∑ n ∈ Finset.range T, (M.discount : ℝ) ^ n * M.stageCost π.toPolicy μ₀ n =
        ∑' k : ℕ, (M.discount : ℝ) ^ (k + T) * M.stageCost π.toPolicy μ₀ (k + T) := by
      change (∑' n : ℕ, (M.discount : ℝ) ^ n * M.stageCost π.toPolicy μ₀ n) - _ = _
      linarith
    change |G.correlatedPlayerReturn π i μ₀ -
        ∑ n ∈ Finset.range T, (M.discount : ℝ) ^ n * M.stageCost π.toPolicy μ₀ n| ≤
      (M.discount : ℝ) ^ T * M.costBound / (1 - (M.discount : ℝ))
    rw [hdiff]
    have htail_sum : Summable (fun k : ℕ ↦
        (M.discount : ℝ) ^ (k + T) * M.costBound) := by
      have : (fun k : ℕ ↦ (M.discount : ℝ) ^ (k + T) * M.costBound) =
          fun k ↦ ((M.discount : ℝ) ^ T * M.costBound) * (M.discount : ℝ) ^ k := by
        funext k; rw [pow_add]; ring
      rw [this]
      exact (summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_left _
    have hnorm_le : ∀ k : ℕ,
        ‖(M.discount : ℝ) ^ (k + T) * M.stageCost π.toPolicy μ₀ (k + T)‖ ≤
          (M.discount : ℝ) ^ (k + T) * M.costBound := fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg _)]
      exact mul_le_mul_of_nonneg_left (M.abs_stageCost_le π.toPolicy μ₀ (k + T))
        (pow_nonneg M.discount_nonneg _)
    calc |∑' k : ℕ, (M.discount : ℝ) ^ (k + T) * M.stageCost π.toPolicy μ₀ (k + T)|
        = ‖∑' k : ℕ, (M.discount : ℝ) ^ (k + T) * M.stageCost π.toPolicy μ₀ (k + T)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(M.discount : ℝ) ^ (k + T) * M.stageCost π.toPolicy μ₀ (k + T)‖ :=
          norm_tsum_le_tsum_norm (htail_sum.of_norm_bounded hnorm_le).norm
      _ ≤ ∑' k : ℕ, (M.discount : ℝ) ^ (k + T) * M.costBound :=
          (htail_sum.of_norm_bounded hnorm_le).norm.tsum_le_tsum hnorm_le htail_sum
      _ = ((M.discount : ℝ) ^ T * M.costBound) * ∑' k : ℕ, (M.discount : ℝ) ^ k := by
          have : (fun k : ℕ ↦ (M.discount : ℝ) ^ (k + T) * M.costBound) =
              fun k ↦ ((M.discount : ℝ) ^ T * M.costBound) * (M.discount : ℝ) ^ k := by
            funext k; rw [pow_add]; ring
          rw [this, tsum_mul_left]
      _ = (M.discount : ℝ) ^ T * M.costBound / (1 - (M.discount : ℝ)) := by
          rw [tsum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real, div_eq_mul_inv]
  · let v := G.correlatedStationaryValue γ i
    rw [G.correlated_stationary_eval_eq_return γ i μ₀,
      G.correlated_stationary_eval_eq_return γ i (G.inducedStepKernel γ ∘ₘ μ₀)]
    have hfix : ∀ s, v s = ∫ a, M.actionValue v s a ∂γ.kernel s := fun s ↦
      (congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ i)) s).symm
    have hstep_int : Integrable (fun s ↦ ∫ a, G.cost i s a ∂γ.kernel s) μ₀ :=
      Integrable.of_bound
        ((G.measurable_cost i).stronglyMeasurable.integral_kernel_prod_right'
          (κ := γ.kernel)).aestronglyMeasurable M.costBound
        (Eventually.of_forall fun s ↦ by
          have hc : Integrable (G.cost i s) (γ.kernel s) :=
            (G.continuous_cost_right i s).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          calc ‖∫ a, G.cost i s a ∂γ.kernel s‖
              ≤ ∫ a, ‖G.cost i s a‖ ∂γ.kernel s := norm_integral_le_integral_norm _
            _ ≤ ∫ _, M.costBound ∂γ.kernel s := integral_mono hc.norm (integrable_const _)
                fun a ↦ Real.norm_eq_abs _ ▸ M.abs_cost_le_costBound s a
            _ = M.costBound := by simp)
    have htr_int : Integrable (fun s ↦ ∫ s', v s' ∂G.inducedStepKernel γ s) μ₀ :=
      Integrable.of_bound
        ((StronglyMeasurable.integral_kernel_prod_right' (κ := G.inducedStepKernel γ)
          (f := fun p : S × S ↦ v p.2)
          (v.stronglyMeasurable.comp_measurable measurable_snd)).measurable.aestronglyMeasurable)
        ‖v‖
        (Eventually.of_forall fun s ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (G.inducedStepKernel γ s))
    have hbind := GeneralMDP.integral_bind_kernel (G.inducedStepKernel γ) μ₀
      (v.integrable (G.inducedStepKernel γ ∘ₘ μ₀))
    rw [hbind, ← integral_const_mul, ← integral_add hstep_int (htr_int.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    rw [hfix s]
    have hc : Integrable (G.cost i s) (γ.kernel s) :=
      (G.continuous_cost_right i s).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have ht : Integrable (fun a ↦ ∫ s', v s' ∂G.transition (s, a)) (γ.kernel s) :=
      (G.setwiseContinuous_transition v s).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ a, (G.cost i s a + (G.discount i : ℝ) * ∫ s', v s' ∂G.transition (s, a))
        ∂γ.kernel s = _
    rw [integral_add hc (ht.const_mul _), integral_const_mul]
    congr 2
    let Ks : Kernel (∀ j, A j) S := G.transition.comap (Prod.mk s) measurable_prodMk_left
    have hKs : G.inducedStepKernel γ s = Ks ∘ₘ γ.kernel s := by
      ext E hE
      rw [G.inducedStepKernel_apply γ s hE, Measure.bind_apply hE Ks.aemeasurable]
      rfl
    have hbi := GeneralMDP.integral_bind_kernel Ks (γ.kernel s)
      (by rw [← hKs]; exact v.integrable (G.inducedStepKernel γ s))
    rw [hKs, hbi]; rfl

/-- Helper: uniform norm bound `‖G.correlatedStationaryValue γ i‖ ≤ C_i / (1 - γ_i)`. -/
lemma norm_correlatedStationaryValue_le (γ : CorrelatedStationaryPolicy ι S A) (i : ι) :
    ‖G.correlatedStationaryValue γ i‖ ≤
      (G.playerMDP i).costBound / (1 - (G.discount i : ℝ)) := by
  let M := G.playerMDP i
  let v := G.correlatedStationaryValue γ i
  have hle_pt : ∀ s, |v s| ≤ M.costBound + (G.discount i : ℝ) * ‖v‖ := fun s ↦ by
    have hfix : v s = ∫ a, M.actionValue v s a ∂γ.kernel s :=
      (congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ i)) s).symm
    have hq_int : Integrable (fun a ↦ M.actionValue v s a) (γ.kernel s) :=
      (G.stagePayoffCont i v s).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |v s| = ‖∫ a, M.actionValue v s a ∂γ.kernel s‖ := by rw [hfix, Real.norm_eq_abs]
      _ ≤ ∫ a, ‖M.actionValue v s a‖ ∂γ.kernel s := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (M.costBound + (G.discount i : ℝ) * ‖v‖) ∂γ.kernel s :=
          integral_mono hq_int.norm (integrable_const _) fun a ↦
            Real.norm_eq_abs _ ▸ M.abs_actionValue_le v s a
      _ = M.costBound + (G.discount i : ℝ) * ‖v‖ := by simp
  have hnorm : ‖v‖ ≤ M.costBound + (G.discount i : ℝ) * ‖v‖ :=
    BoundedMeasurable.norm_le_iff
      (add_nonneg M.costBound_nonneg (mul_nonneg M.discount_nonneg (norm_nonneg v))) |>.mpr hle_pt
  have hpos : 0 < 1 - (G.discount i : ℝ) := M.one_sub_discount_pos
  exact (le_div_iff₀ hpos).mpr (by linarith)

/-- **Uniform bounds, initial-law TV Lipschitz regularity, and convex linearity of player returns
(`17.08`, [hernandezlerma1996]).** For every correlated full-history policy `π`, correlated
stationary policy `γ`, player `i`, and initial probability measures `μ₀ μ₁`:
1. `|G.correlatedPlayerReturn π i μ₀| ≤ C_i / (1 - γ_i)`.
2. `|V_i(γ, μ₀) - V_i(γ, μ₁)| ≤ (C_i / (1 - γ_i)) * (tvDist μ₀ μ₁).toReal`.
3. `V_i(γ, t μ₀ + (1 - t) μ₁) = t * V_i(γ, μ₀) + (1 - t) * V_i(γ, μ₁)` for `t ∈ [0, 1]`.
This differs from [hernandezlerma1996] by proving total-variation initial-law stability directly
via `WeightedTV.abs_integral_sub_le_weightedTV` on arbitrary measurable state spaces. -/
@[main_result, cite hernandezlerma1996 "Chapter 6, value function regularity and initial laws"
  (relation := adapted)]
theorem player_return_initial_law_decomposition
    (π : CorrelatedHistoryPolicy ι S A) (γ : CorrelatedStationaryPolicy ι S A)
    (i : ι) (μ₀ μ₁ : Measure S) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    let M := G.playerMDP i
    |G.correlatedPlayerReturn π i μ₀| ≤ M.costBound / (1 - (G.discount i : ℝ)) ∧
    |G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i μ₀ -
        G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i μ₁| ≤
      (M.costBound / (1 - (G.discount i : ℝ))) * (tvDist μ₀ μ₁).toReal ∧
    (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      let μt := probMix t ht0 ht1 ⟨μ₀, inferInstance⟩ ⟨μ₁, inferInstance⟩
      G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i
          (μt : Measure S) =
        t * G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i μ₀ +
        (1 - t) *
          G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i μ₁) := by
  intro M
  refine ⟨M.abs_discountedReturn_le π.toPolicy μ₀, ?_, ?_⟩
  · rw [G.correlated_stationary_eval_eq_return γ i μ₀,
      G.correlated_stationary_eval_eq_return γ i μ₁]
    let v := G.correlatedStationaryValue γ i
    let B : ℝ := M.costBound / (1 - (G.discount i : ℝ))
    have hB0 : 0 ≤ B := div_nonneg M.costBound_nonneg M.one_sub_discount_pos.le
    let cB : ℝ≥0 := ⟨B, hB0⟩
    let W : S → ℝ≥0 := fun _ ↦ cB
    have hb := abs_integral_sub_le_weightedTV (W := W) measurable_const v.measurable
      (fun s ↦ (v.abs_apply_le_norm s).trans (G.norm_correlatedStationaryValue_le γ i))
      (μ := μ₀) (ν := μ₁) (by simp [W]) (by simp [W])
    have hw_eq : weightedTV W μ₀ μ₁ = (cB : ℝ≥0∞) * tvDist μ₀ μ₁ := by
      have h := weightedTV_const_mul (W := fun _ ↦ 1) measurable_const cB μ₀ μ₁
      simpa [W, tvDist] using h
    rw [hw_eq, ENNReal.toReal_mul, ENNReal.coe_toReal] at hb
    exact hb
  · intro t ht0 ht1 μt
    rw [G.correlated_stationary_eval_eq_return γ i (μt : Measure S),
      G.correlated_stationary_eval_eq_return γ i μ₀,
      G.correlated_stationary_eval_eq_return γ i μ₁]
    exact integral_probMix t ht0 ht1 ⟨μ₀, inferInstance⟩ ⟨μ₁, inferInstance⟩
      ((G.correlatedStationaryValue γ i).integrable μ₀)
      ((G.correlatedStationaryValue γ i).integrable μ₁)

/-- **Uniform sup-norm policy-perturbation Lipschitz bound (`17.08`, [hernandezlerma1996]).** If
two correlated stationary policies `γ₁, γ₂` satisfy `tvDist (γ₁.kernel s) (γ₂.kernel s) ≤ ε`
uniformly in `s : S`, then player `i`'s stationary value functions satisfy
`‖v₁ - v₂‖ ≤ (C_i / (1 - γ_i)²) * ε`. This differs from [hernandezlerma1996] by establishing the
perturbation bound directly on arbitrary measurable state spaces and compact metric Borel action
spaces via `WeightedTV.abs_integral_sub_le_weightedTV`. -/
@[main_result, cite hernandezlerma1996 "Chapter 6, value sensitivity to policy perturbations"
  (relation := adapted)]
theorem stationary_value_lipschitz_in_policy_tv
    (γ₁ γ₂ : CorrelatedStationaryPolicy ι S A) (i : ι) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ s, tvDist (γ₁.kernel s) (γ₂.kernel s) ≤ ENNReal.ofReal ε) :
    ‖G.correlatedStationaryValue γ₁ i - G.correlatedStationaryValue γ₂ i‖ ≤
      ((G.playerMDP i).costBound / (1 - (G.discount i : ℝ)) ^ 2) * ε := by
  let M := G.playerMDP i
  let v₁ := G.correlatedStationaryValue γ₁ i
  let v₂ := G.correlatedStationaryValue γ₂ i
  let Bq : ℝ := M.costBound / (1 - (G.discount i : ℝ))
  have hBq0 : 0 ≤ Bq := div_nonneg M.costBound_nonneg M.one_sub_discount_pos.le
  have hq_bd : ∀ s a, |M.actionValue v₁ s a| ≤ Bq := fun s a ↦ by
    calc |M.actionValue v₁ s a| ≤ M.costBound + (G.discount i : ℝ) * ‖v₁‖ :=
          M.abs_actionValue_le v₁ s a
      _ ≤ M.costBound + (G.discount i : ℝ) * Bq := by
          gcongr
          exact G.norm_correlatedStationaryValue_le γ₁ i
      _ = Bq := by
          dsimp only [Bq]
          have hne : 1 - (G.discount i : ℝ) ≠ 0 := M.one_sub_discount_pos.ne'
          field_simp; ring
  have hpt : ∀ s, |v₁ s - v₂ s| ≤ Bq * ε + (G.discount i : ℝ) * ‖v₁ - v₂‖ := fun s ↦ by
    have hf1 : v₁ s = ∫ a, M.actionValue v₁ s a ∂γ₁.kernel s :=
      (congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ₁ i)) s).symm
    have hf2 : v₂ s = ∫ a, M.actionValue v₂ s a ∂γ₂.kernel s :=
      (congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ₂ i)) s).symm
    have hq1_2 : Integrable (fun a ↦ M.actionValue v₁ s a) (γ₂.kernel s) :=
      (G.stagePayoffCont i v₁ s).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hq2_2 : Integrable (fun a ↦ M.actionValue v₂ s a) (γ₂.kernel s) :=
      (G.stagePayoffCont i v₂ s).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have htv_part : |∫ a, M.actionValue v₁ s a ∂γ₁.kernel s -
        ∫ a, M.actionValue v₁ s a ∂γ₂.kernel s| ≤ Bq * ε := by
      let cBq : ℝ≥0 := ⟨Bq, hBq0⟩
      let W : (∀ j, A j) → ℝ≥0 := fun _ ↦ cBq
      have hb := abs_integral_sub_le_weightedTV (W := W) measurable_const
        (G.stagePayoffCont i v₁ s).continuous.measurable
        (fun a ↦ hq_bd s a) (μ := γ₁.kernel s) (ν := γ₂.kernel s) (by simp [W]) (by simp [W])
      have hw_eq : weightedTV W (γ₁.kernel s) (γ₂.kernel s) =
          (cBq : ℝ≥0∞) * tvDist (γ₁.kernel s) (γ₂.kernel s) := by
        simpa [W, tvDist] using
          weightedTV_const_mul (W := fun _ ↦ 1) measurable_const cBq
            (γ₁.kernel s) (γ₂.kernel s)
      rw [hw_eq, ENNReal.toReal_mul, ENNReal.coe_toReal] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ hBq0)
      calc (tvDist (γ₁.kernel s) (γ₂.kernel s)).toReal
          ≤ (ENNReal.ofReal ε).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hε s)
        _ = ε := ENNReal.toReal_ofReal hε0
    have hval_part : |∫ a, M.actionValue v₁ s a ∂γ₂.kernel s -
        ∫ a, M.actionValue v₂ s a ∂γ₂.kernel s| ≤ (G.discount i : ℝ) * ‖v₁ - v₂‖ := by
      rw [← integral_sub hq1_2 hq2_2]
      calc |∫ a, (M.actionValue v₁ s a - M.actionValue v₂ s a) ∂γ₂.kernel s|
          = ‖∫ a, (M.actionValue v₁ s a - M.actionValue v₂ s a) ∂γ₂.kernel s‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖M.actionValue v₁ s a - M.actionValue v₂ s a‖ ∂γ₂.kernel s :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((G.discount i : ℝ) * ‖v₁ - v₂‖) ∂γ₂.kernel s :=
            integral_mono (hq1_2.sub hq2_2).norm (integrable_const _) fun a ↦
              Real.norm_eq_abs _ ▸ M.abs_actionValue_sub_le v₁ v₂ s a
        _ = (G.discount i : ℝ) * ‖v₁ - v₂‖ := by simp
    rw [hf1, hf2]
    have hsplit : (∫ a, M.actionValue v₁ s a ∂γ₁.kernel s) -
        (∫ a, M.actionValue v₂ s a ∂γ₂.kernel s) =
        ((∫ a, M.actionValue v₁ s a ∂γ₁.kernel s) - (∫ a, M.actionValue v₁ s a ∂γ₂.kernel s)) +
        ((∫ a, M.actionValue v₁ s a ∂γ₂.kernel s) - (∫ a, M.actionValue v₂ s a ∂γ₂.kernel s)) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add htv_part hval_part)
  have hnorm : ‖v₁ - v₂‖ ≤ Bq * ε + (G.discount i : ℝ) * ‖v₁ - v₂‖ :=
    BoundedMeasurable.norm_le_iff
      (add_nonneg (mul_nonneg hBq0 hε0) (mul_nonneg M.discount_nonneg (norm_nonneg _))) |>.mpr hpt
  have hpos : 0 < 1 - (G.discount i : ℝ) := M.one_sub_discount_pos
  have hdiv : ‖v₁ - v₂‖ ≤ Bq * ε / (1 - (G.discount i : ℝ)) :=
    (le_div_iff₀ hpos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  dsimp only [Bq]
  have hne : 1 - (G.discount i : ℝ) ≠ 0 := hpos.ne'
  field_simp; ring

end ValuesAndOccupation

end GeneralMarkovGame

end OptimizationDynamics
