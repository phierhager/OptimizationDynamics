/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.HilbertLions
public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Global
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Peano
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoComplete
public import OptimizationDynamics.Probability.BrownianMotion -- shake: keep

/-!
# Continuous-time McKean–Vlasov dynamics on separable Banach spaces (`20.01`–`20.02`)

Constructs global continuous-time McKean–Vlasov evolutions on arbitrary separable real Banach
spaces `E` (including arbitrary separable real Hilbert spaces `H`) with `W₂`-law-dependent
Lipschitz drifts `b(t, x, μ)`:

- **Global well-posedness (`mckeanVlasov_existsUnique`)**: unique continuous `L²(P; E)` solution of
  `X_t = ξ + ∫₀ᵗ b(s, X_s, law X_s) ds + N_t` for any continuous `L²` forcing path `N`.
- **Brownian McKean–Vlasov SDE (`brownian_mckeanVlasov_existsUnique`)**: explicit construction on
  `E × C(ℝ≥0, ℝ)` under `μ₀ ⊗ wienerMeasure` for additive Brownian forcing `W_{t₊} • σ`.
- **Volterra–Picard contraction (`picard_volterra_existsUnique`,
  `mckeanVlasov_picard_contraction`)**: uniform convergence of Picard iterates on the complete
  curve space `C([0, T], P₂(E))`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open ProbabilityTheory OptimizationDynamics.HilbertLions

namespace OptimizationDynamics.McKeanVlasovFlow

section L2Bounds

variable {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
  {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- An affine almost-sure domination by an `L²` variable gives square integrability. -/
theorem memLp_of_ae_le {f : Ω → F} (hf : AEStronglyMeasurable f (P : Measure Ω))
    (g : Lp G 2 (P : Measure Ω)) {a c : ℝ}
    (h : ∀ᵐ ω ∂(P : Measure Ω), ‖f ω‖ ≤ a * ‖g ω‖ + c) : MemLp f 2 (P : Measure Ω) :=
  (((Lp.memLp g).norm.const_mul a).add (memLp_const c)).of_le hf
    (h.mono fun _ hω ↦ hω.trans (Real.le_norm_self _))

/-- The `L²` norm of an affinely dominated variable is bounded by the affine bound. -/
theorem norm_toLp_le_of_ae_le {f : Ω → F} (hf : AEStronglyMeasurable f (P : Measure Ω))
    (g : Lp G 2 (P : Measure Ω)) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂(P : Measure Ω), ‖f ω‖ ≤ a * ‖g ω‖ + c) :
    ‖(memLp_of_ae_le P hf g h).toLp f‖ ≤ a * ‖g‖ + c := by
  rw [Lp.norm_toLp]
  have h1 : eLpNorm f 2 (P : Measure Ω) ≤
      eLpNorm (fun ω ↦ a * ‖g ω‖ + c) 2 (P : Measure Ω) :=
    eLpNorm_mono_ae_real hf h
  have h2 : eLpNorm (fun ω ↦ a * ‖g ω‖ + c) 2 (P : Measure Ω) ≤
      eLpNorm (fun ω ↦ a * ‖g ω‖) 2 (P : Measure Ω) +
        eLpNorm (fun _ : Ω ↦ c) 2 (P : Measure Ω) :=
    eLpNorm_add_le (f := fun ω ↦ a * ‖g ω‖) (g := fun _ ↦ c) (by norm_num)
  have h3 : eLpNorm (fun ω ↦ a * ‖g ω‖) 2 (P : Measure Ω) =
      ENNReal.ofReal a * eLpNorm g 2 (P : Measure Ω) := by
    have := eLpNorm_const_smul a (fun ω ↦ ‖g ω‖) 2 (P : Measure Ω)
    rw [show (fun ω ↦ a * ‖g ω‖) = a • fun ω ↦ ‖g ω‖ from rfl, this,
      eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g), Real.enorm_eq_ofReal ha]
  have h4 : eLpNorm (fun _ : Ω ↦ c) 2 (P : Measure Ω) = ENNReal.ofReal c := by
    rw [eLpNorm_const c (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal hc]
  have hfin : ENNReal.ofReal a * eLpNorm g 2 (P : Measure Ω) + ENNReal.ofReal c ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g),
      ENNReal.ofReal_ne_top⟩
  calc (eLpNorm f 2 (P : Measure Ω)).toReal
      ≤ (ENNReal.ofReal a * eLpNorm g 2 (P : Measure Ω) + ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono hfin (h1.trans (h2.trans_eq (by rw [h3, h4])))
    _ = a * ‖g‖ + c := by
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g))
          ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
          ENNReal.toReal_ofReal hc, Lp.norm_def]

/-- Dominated convergence in `L²`: pointwise convergence with a fixed square-integrable
domination of the differences gives convergence of the `L²` seminorm of the differences. -/
theorem tendsto_eLpNorm_sub_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → Ω → F} {g₀ : Ω → F} {bound : Ω → ℝ}
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (g i) (P : Measure Ω))
    (hg₀ : AEStronglyMeasurable g₀ (P : Measure Ω))
    (hbound : ∀ᶠ i in l, ∀ᵐ ω ∂(P : Measure Ω), ‖g i ω - g₀ ω‖ ≤ bound ω)
    (hb : MemLp bound 2 (P : Measure Ω))
    (hlim : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun i ↦ g i ω) l (𝓝 (g₀ ω))) :
    Tendsto (fun i ↦ eLpNorm (g i - g₀) 2 (P : Measure Ω)) l (𝓝 0) := by
  have hrw : ∀ᶠ i in l, eLpNorm (g i - g₀) 2 (P : Measure Ω) =
      (∫⁻ ω, ‖g i ω - g₀ ω‖ₑ ^ (2 : ℝ) ∂(P : Measure Ω)) ^ (1 / (2 : ℝ)) := by
    filter_upwards [hmeas] with i hi
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hi.sub hg₀)]
    simp
  have hint : Tendsto (fun i ↦ ∫⁻ ω, ‖g i ω - g₀ ω‖ₑ ^ (2 : ℝ) ∂(P : Measure Ω)) l
      (𝓝 (∫⁻ _ : Ω, 0 ∂(P : Measure Ω))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun ω ↦ ‖bound ω‖ₑ ^ (2 : ℝ))
      ?_ ?_ ?_ ?_
    · filter_upwards [hmeas] with i hi
      exact ((hi.sub hg₀).enorm.pow_const _)
    · filter_upwards [hbound] with i hi
      filter_upwards [hi] with ω hω
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hω.trans (Real.le_norm_self _))
    · have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
        ENNReal.ofNat_ne_top hb.eLpNorm_lt_top
      simpa using this.ne
    · filter_upwards [hlim] with ω hω
      have h0 : Tendsto (fun i ↦ ‖g i ω - g₀ ω‖ₑ) l (𝓝 0) := by
        have := (continuous_enorm.tendsto (0 : F)).comp (tendsto_sub_nhds_zero_iff.2 hω)
        simpa [Function.comp_def] using this
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h0
  rw [lintegral_zero] at hint
  have hpow := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hint
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hpow
  exact hpow.congr' (hrw.mono fun i hi ↦ hi.symm)

end L2Bounds

section Drift

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [StandardBorelSpace E]

/-- A **Lipschitz McKean–Vlasov drift** `b(t, x, μ)` on a normed space `E`: jointly Lipschitz in
the state `x` and in the law `μ ∈ P₂(E)` for the quadratic Wasserstein metric, uniformly in time,
and continuous in time. No boundedness, smoothness, linearity or additivity in `μ` is assumed. -/
structure LipschitzDrift (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] where
  /-- The drift `b(t, x, μ)`. -/
  toFun : ℝ → E → WassersteinTwoProbability (0 : E) → E
  /-- The uniform Lipschitz constant. -/
  lip : ℝ≥0
  /-- Joint Lipschitz bound in the state and the `W₂` law. -/
  norm_sub_le : ∀ (t : ℝ) (x y : E) (μ ν : WassersteinTwoProbability (0 : E)),
    ‖toFun t x μ - toFun t y ν‖ ≤ lip * (‖x - y‖ + dist μ ν)
  /-- Continuity in time at every fixed state and law. -/
  continuous_time : ∀ (x : E) (μ : WassersteinTwoProbability (0 : E)),
    Continuous fun t ↦ toFun t x μ

namespace LipschitzDrift

variable (b : LipschitzDrift E)

theorem lipschitzWith_state (t : ℝ) (μ : WassersteinTwoProbability (0 : E)) :
    LipschitzWith b.lip fun x ↦ b.toFun t x μ :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using b.norm_sub_le t x y μ μ

theorem norm_le (t : ℝ) (x : E) (μ : WassersteinTwoProbability (0 : E)) :
    ‖b.toFun t x μ‖ ≤ b.lip * ‖x‖ + ‖b.toFun t 0 μ‖ := by
  have h := b.norm_sub_le t x 0 μ μ
  rw [sub_zero, dist_self, add_zero] at h
  have h2 := norm_sub_norm_le (b.toFun t x μ) (b.toFun t 0 μ)
  linarith

theorem continuous_uncurry :
    Continuous fun p : ℝ × E × WassersteinTwoProbability (0 : E) ↦ b.toFun p.1 p.2.1 p.2.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x, μ⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ q : ℝ × E × WassersteinTwoProbability (0 : E),
      ‖b.toFun q.1 q.2.1 q.2.2 - b.toFun t x μ‖ ≤
        b.lip * (‖q.2.1 - x‖ + dist q.2.2 μ) + ‖b.toFun q.1 x μ - b.toFun t x μ‖ := fun q ↦
    (norm_sub_le_norm_sub_add_norm_sub _ (b.toFun q.1 x μ) _).trans
      (add_le_add_left (b.norm_sub_le q.1 q.2.1 x q.2.2 μ) _)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hb ?_
  have h1 : Tendsto (fun q : ℝ × E × WassersteinTwoProbability (0 : E) ↦
      b.lip * (‖q.2.1 - x‖ + dist q.2.2 μ)) (𝓝 (t, x, μ)) (𝓝 0) := by
    have hc : Continuous fun q : ℝ × E × WassersteinTwoProbability (0 : E) ↦
        (b.lip : ℝ) * (‖q.2.1 - x‖ + dist q.2.2 μ) := by fun_prop
    simpa using hc.tendsto (t, x, μ)
  have h2 : Tendsto (fun q : ℝ × E × WassersteinTwoProbability (0 : E) ↦
      ‖b.toFun q.1 x μ - b.toFun t x μ‖) (𝓝 (t, x, μ)) (𝓝 0) := by
    have hc : Continuous fun q : ℝ × E × WassersteinTwoProbability (0 : E) ↦
        ‖b.toFun q.1 x μ - b.toFun t x μ‖ :=
      ((b.continuous_time x μ).comp continuous_fst).sub continuous_const |>.norm
    simpa using hc.tendsto (t, x, μ)
  simpa using h1.add h2

variable {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)

theorem aestronglyMeasurable_comp (t : ℝ) (Y : L2Variable Ω P E)
    (μ : WassersteinTwoProbability (0 : E)) :
    AEStronglyMeasurable (fun ω ↦ b.toFun t (Y ω) μ) (P : Measure Ω) :=
  (b.lipschitzWith_state t μ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)

theorem memLp_comp (t : ℝ) (Y : L2Variable Ω P E) (μ : WassersteinTwoProbability (0 : E)) :
    MemLp (fun ω ↦ b.toFun t (Y ω) μ) 2 (P : Measure Ω) :=
  memLp_of_ae_le P (b.aestronglyMeasurable_comp P t Y μ) Y
    (ae_of_all _ fun ω ↦ b.norm_le t (Y ω) μ)

/-- The **lifted drift** on `L²(P; E)`: `Y ↦ b(t, Y, law Y)`, the nonlinear (law-dependent)
Nemytskii operator of the McKean–Vlasov dynamics. -/
def lift (t : ℝ) (Y : L2Variable Ω P E) : L2Variable Ω P E :=
  (b.memLp_comp P t Y (law P Y)).toLp _

theorem lift_ae (t : ℝ) (Y : L2Variable Ω P E) :
    b.lift P t Y =ᵐ[(P : Measure Ω)] fun ω ↦ b.toFun t (Y ω) (law P Y) :=
  MemLp.coeFn_toLp _

/-- The lifted drift is `2 L`-Lipschitz on `L²(P; E)`, using `W₂(law Y, law Y') ≤ ‖Y - Y'‖`. -/
theorem norm_lift_sub_le (t : ℝ)
    (Y Y' : L2Variable Ω P E) :
    ‖b.lift P t Y - b.lift P t Y'‖ ≤ 2 * b.lip * ‖Y - Y'‖ := by
  set d := dist (law P Y) (law P Y')
  have hd : d ≤ ‖Y - Y'‖ := by
    simpa [dist_eq_norm] using (lipschitz_law P (H := E)).dist_le_mul Y Y'
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ b.toFun t (Y ω) (law P Y) - b.toFun t (Y' ω) (law P Y')) (P : Measure Ω) :=
    (b.aestronglyMeasurable_comp P t Y _).sub (b.aestronglyMeasurable_comp P t Y' _)
  have hbound : ∀ᵐ ω ∂(P : Measure Ω),
      ‖b.toFun t (Y ω) (law P Y) - b.toFun t (Y' ω) (law P Y')‖ ≤
        b.lip * ‖(Y - Y') ω‖ + b.lip * d := by
    filter_upwards [Lp.coeFn_sub Y Y'] with ω hω
    rw [hω, Pi.sub_apply]
    have := b.norm_sub_le t (Y ω) (Y' ω) (law P Y) (law P Y')
    linarith
  have heq : b.lift P t Y - b.lift P t Y' = (memLp_of_ae_le P hmeas _ hbound).toLp _ := by
    ext1
    filter_upwards [Lp.coeFn_sub (b.lift P t Y) (b.lift P t Y'), b.lift_ae P t Y,
      b.lift_ae P t Y', MemLp.coeFn_toLp (memLp_of_ae_le P hmeas _ hbound)] with ω h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h2, h3]
  rw [heq]
  refine (norm_toLp_le_of_ae_le P hmeas _ b.lip.2 (by positivity) hbound).trans ?_
  calc (b.lip : ℝ) * ‖Y - Y'‖ + b.lip * d ≤ b.lip * ‖Y - Y'‖ + b.lip * ‖Y - Y'‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hd b.lip.2) _
    _ = 2 * b.lip * ‖Y - Y'‖ := by ring

/-- For a fixed `L²` input, the lifted drift is continuous in time (by dominated convergence). -/
theorem continuous_lift_time (Y : L2Variable Ω P E) : Continuous fun t ↦ b.lift P t Y := by
  rw [continuous_iff_continuousAt]
  intro s
  set μ := law P Y
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s - 1) (b := s + 1)).exists_bound_of_continuousOn
    ((b.continuous_time 0 μ).continuousOn)
  have hnear : ∀ᶠ t in 𝓝 s, t ∈ Icc (s - 1) (s + 1) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hconv := tendsto_eLpNorm_sub_of_dominated P (l := 𝓝 s)
    (g := fun t ω ↦ b.toFun t (Y ω) μ) (g₀ := fun ω ↦ b.toFun s (Y ω) μ)
    (bound := fun ω ↦ 2 * b.lip * ‖Y ω‖ + 2 * C)
    (Eventually.of_forall fun t ↦ b.aestronglyMeasurable_comp P t Y μ)
    (b.aestronglyMeasurable_comp P s Y μ) ?_ ?_ ?_
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ t, ‖b.lift P t Y - b.lift P s Y‖ =
        (eLpNorm ((fun ω ↦ b.toFun t (Y ω) μ) - fun ω ↦ b.toFun s (Y ω) μ) 2
          (P : Measure Ω)).toReal := by
      intro t
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (b.lift P t Y) (b.lift P s Y), b.lift_ae P t Y,
        b.lift_ae P s Y] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      rfl
    simp_rw [hnorm]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    rw [ENNReal.toReal_zero] at this
    exact this
  · filter_upwards [hnear] with t ht
    refine ae_of_all _ fun ω ↦ ?_
    have h1 := b.norm_sub_le t (Y ω) 0 μ μ
    have h2 := b.norm_sub_le s 0 (Y ω) μ μ
    have h3 := hC t ht
    have h4 := hC s ⟨by linarith, by linarith⟩
    simp only [sub_zero, zero_sub, norm_neg, dist_self, add_zero] at h1 h2
    have h7 := norm_sub_le_norm_sub_add_norm_sub (b.toFun t (Y ω) μ) (b.toFun t 0 μ)
      (b.toFun s (Y ω) μ)
    have h8 := norm_sub_le_norm_sub_add_norm_sub (b.toFun t 0 μ) (b.toFun s 0 μ)
      (b.toFun s (Y ω) μ)
    have h9 := _root_.norm_sub_le (b.toFun t 0 μ) (b.toFun s 0 μ)
    linarith
  · exact ((Lp.memLp Y).norm.const_mul _).add (memLp_const _)
  · exact ae_of_all _ fun ω ↦ (b.continuous_time (Y ω) μ).tendsto s

end LipschitzDrift

end Drift

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
  (b : LipschitzDrift E) (N : ℝ → L2Variable Ω P E)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Along a continuous `L²` curve, the lifted drift is continuous in time. -/
theorem LipschitzDrift.continuous_lift_comp {Y : ℝ → L2Variable Ω P E} (hY : Continuous Y) :
    Continuous fun t ↦ b.lift P t (Y t) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ t, ‖b.lift P t (Y t) - b.lift P s (Y s)‖ ≤
      2 * b.lip * ‖Y t - Y s‖ + ‖b.lift P t (Y s) - b.lift P s (Y s)‖ := fun t ↦
    (norm_sub_le_norm_sub_add_norm_sub _ (b.lift P t (Y s)) _).trans
      (add_le_add_left (b.norm_lift_sub_le P t (Y t) (Y s)) _)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hb ?_
  have h1 : Tendsto (fun t ↦ 2 * (b.lip : ℝ) * ‖Y t - Y s‖) (𝓝 s) (𝓝 0) := by
    have := ((hY.sub (continuous_const (y := Y s))).norm.const_mul (2 * (b.lip : ℝ))).tendsto s
    simpa using this
  have h2 : Tendsto (fun t ↦ ‖b.lift P t (Y s) - b.lift P s (Y s)‖) (𝓝 s) (𝓝 0) := by
    have := (((b.continuous_lift_time P (Y s)).sub
      (continuous_const (y := b.lift P s (Y s)))).norm).tendsto s
    simpa using this
  simpa using h1.add h2

/-- The vector field of the noise-shifted process `Z = X - N`: `z ↦ b(t, z + N t, law (z + N t))`
lifted to `L²(P; E)`. -/
def shiftedField (t : ℝ) (z : L2Variable Ω P E) : L2Variable Ω P E := b.lift P t (z + N t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The noise-shifted McKean–Vlasov field satisfies the global Carathéodory–Lipschitz
hypotheses on the Banach space `L²(P; E)` with constant `2 L`. -/
theorem isLocallyCaratheodoryLipschitz_shiftedField (hN : Continuous N) :
    ODE.IsLocallyCaratheodoryLipschitz (shiftedField P b N) (fun _ ↦ 2 * (b.lip : ℝ)) := by
  have hc : ∀ z, Continuous fun t ↦ shiftedField P b N t z := fun z ↦
    b.continuous_lift_comp P (continuous_const.add hN)
  refine ⟨locallyIntegrable_const _, ae_of_all _ fun _ ↦ by positivity,
    fun z ↦ (hc z).aestronglyMeasurable, (hc 0).locallyIntegrable,
    ae_of_all _ fun t z z' ↦ ?_⟩
  have := b.norm_lift_sub_le P t (z + N t) (z' + N t)
  rwa [add_sub_add_right_eq_sub] at this

/-- The constructed **McKean–Vlasov solution** `X_t = Z_t + N_t`, where `Z` is the global
Carathéodory evolution of the noise-shifted field started at `ξ` at time `0`. -/
def solution (hN : Continuous N) (ξ : L2Variable Ω P E) (t : ℝ) : L2Variable Ω P E :=
  (isLocallyCaratheodoryLipschitz_shiftedField P b N hN).evolution 0 ξ t + N t

theorem continuous_solution (hN : Continuous N) (ξ : L2Variable Ω P E) :
    Continuous (solution P b N hN ξ) :=
  ((isLocallyCaratheodoryLipschitz_shiftedField P b N hN).continuous_evolution 0 ξ).add hN

theorem solution_eq (hN : Continuous N) (ξ : L2Variable Ω P E) (t : ℝ) :
    solution P b N hN ξ t =
      ξ + (∫ s in (0 : ℝ)..t, b.lift P s (solution P b N hN ξ s)) + N t := by
  have h := (isLocallyCaratheodoryLipschitz_shiftedField P b N hN).evolution_eq_add_intervalIntegral
    0 t ξ
  simp only [solution]
  rw [h]
  rfl

/-- **Global well-posedness of McKean–Vlasov dynamics (`20.02`, `[sznitman1991]`).**
On any separable real Banach space `E` and probability space `(Ω, P)`, for every Lipschitz
McKean–Vlasov drift `b(t, x, μ)` (state and `W₂`-law Lipschitz, continuous in time), every
continuous `L²` forcing path `N` (for instance additive Brownian noise `σ W_t`) and every
square-integrable initial condition `ξ`, there is exactly one continuous curve
`X : ℝ → L²(P; E)` with
`X_t = ξ + ∫₀ᵗ b(s, X_s, law X_s) ds + N_t` for all times `t`.
This differs from `[sznitman1991]` by working in the native Banach space `L²(P; E)` with the
nonlinear law-lift operator and global Carathéodory theory, for additive forcing paths. -/
@[main_result, cite sznitman1991 "Theorem 1.1 (McKean–Vlasov existence and uniqueness)"
    (relation := adapted)]
theorem mckeanVlasov_existsUnique (hN : Continuous N) (ξ : L2Variable Ω P E) :
    ∃! X : ℝ → L2Variable Ω P E, Continuous X ∧
      ∀ t, X t = ξ + (∫ s in (0 : ℝ)..t, b.lift P s (X s)) + N t := by
  refine ⟨solution P b N hN ξ, ⟨continuous_solution P b N hN ξ, solution_eq P b N hN ξ⟩, ?_⟩
  rintro X ⟨hXc, hX⟩
  set hf := isLocallyCaratheodoryLipschitz_shiftedField P b N hN
  let Z : ℝ → L2Variable Ω P E := fun t ↦ X t - N t
  have hZX : ∀ t, Z t + N t = X t := fun t ↦ sub_add_cancel _ _
  have hg : Continuous fun r ↦ shiftedField P b N r (Z r) := by
    simp only [shiftedField, hZX]
    exact b.continuous_lift_comp P hXc
  have hZeq : ∀ t, Z t = ξ + ∫ r in (0 : ℝ)..t, shiftedField P b N r (Z r) := by
    intro t
    simp only [shiftedField, hZX, Z]
    rw [hX t]
    abel
  have hZ0 : Z 0 = ξ := by simpa using hZeq 0
  have hint : ∀ a t, Z t = Z a + ∫ r in a..t, shiftedField P b N r (Z r) := by
    intro a t
    rw [hZeq t, hZeq a, add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a t)]
  have hac : ∀ u v, u ≤ v → AbsolutelyContinuousOnInterval Z u v ∧
      ∀ᵐ t ∂volume.restrict (Icc u v), HasDerivAt Z (shiftedField P b N t (Z t)) t := by
    intro u v huv
    exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral huv
      (hg.integrableOn_Icc)).2 fun t _ ↦ hint u t
  have hZ : Z = hf.evolution 0 ξ := by
    refine hf.eq_evolution hZ0 (fun u v ↦ ?_) (fun u v ↦ ?_)
    · rcases le_total u v with huv | hvu
      · exact (hac u v huv).1
      · exact (hac v u hvu).1.symm
    · rcases le_or_gt u v with huv | hvu
      · exact (hac u v huv).2
      · rw [Icc_eq_empty (not_le.2 hvu), Measure.restrict_empty]
        simp
  funext t
  rw [← hZX t, hZ]
  rfl


theorem solution_congr {N₁ N₂ : ℝ → L2Variable Ω P E} (hN₁ : Continuous N₁)
    (hN₂ : Continuous N₂) (hN : N₁ = N₂) {ξ₁ ξ₂ : L2Variable Ω P E} (hξ : ξ₁ = ξ₂) :
    solution P b N₁ hN₁ ξ₁ = solution P b N₂ hN₂ ξ₂ := by
  subst hN hξ
  rfl

end Flow

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)

/-- **Continuous dependence on initial data (`L²` and `W₂` Grönwall stability).**
Two solutions of the same McKean–Vlasov equation with the same continuous forcing `N` diverge
at most exponentially with rate `2 L`: `‖X_t - Y_t‖_{L²} ≤ ‖ξ - η‖_{L²} exp(2 L |t|)` and
`W₂(law X_t, law Y_t) ≤ ‖ξ - η‖_{L²} exp(2 L |t|)`. -/
theorem solution_norm_sub_le (b : LipschitzDrift E) (N : ℝ → L2Variable Ω P E)
    (hN : Continuous N) (ξ η : L2Variable Ω P E) (t : ℝ) :
    ‖solution P b N hN ξ t - solution P b N hN η t‖ ≤
      ‖ξ - η‖ * Real.exp (2 * b.lip * |t|) := by
  have heq : solution P b N hN ξ t - solution P b N hN η t =
      (isLocallyCaratheodoryLipschitz_shiftedField P b N hN).evolution 0 ξ t -
        (isLocallyCaratheodoryLipschitz_shiftedField P b N hN).evolution 0 η t := by
    simp only [solution]
    abel
  rw [heq]
  have hgr := (isLocallyCaratheodoryLipschitz_shiftedField P b N hN).evolution_norm_sub_le 0 t ξ η
  have hint : ∫ _ in min 0 t..max 0 t, (2 * (b.lip : ℝ)) = 2 * (b.lip : ℝ) * |t| := by
    rw [intervalIntegral.integral_const, smul_eq_mul, max_sub_min_eq_abs, sub_zero]
    ring
  rwa [hint] at hgr

/-- **Two-sided `W₂` law stability for `L²` McKean–Vlasov trajectories.** -/
theorem solution_law_dist_le (b : LipschitzDrift E) (N : ℝ → L2Variable Ω P E)
    (hN : Continuous N) (ξ η : L2Variable Ω P E) (t : ℝ) :
    dist (law P (solution P b N hN ξ t)) (law P (solution P b N hN η t)) ≤
      ‖ξ - η‖ * Real.exp (2 * b.lip * |t|) :=
  ((lipschitz_law P (H := E)).dist_le_mul _ _).trans (by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      solution_norm_sub_le P b N hN ξ η t)

/-- **Drift-perturbation Grönwall stability on `[0, T]`.**
Comparing two McKean–Vlasov solutions `(X, Y)` with drifts `b, b'`, same forcing `N`, and
initial states `ξ, η`, if `‖b.lift P s (Y s) - b'.lift P s (Y s)‖ ≤ δ` for `s ∈ [0, T]`, then
`‖X_t - Y_t‖ ≤ (‖ξ - η‖ + δ t) * exp(2 L t)` for all `t ∈ [0, T]`. -/
theorem solution_drift_perturb_norm_sub_le (b b' : LipschitzDrift E) (N : ℝ → L2Variable Ω P E)
    (hN : Continuous N) (ξ η : L2Variable Ω P E) {T δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ s ∈ Icc 0 T, ‖b.lift P s (solution P b' N hN η s) -
      b'.lift P s (solution P b' N hN η s)‖ ≤ δ) :
    ∀ t ∈ Icc 0 T, ‖solution P b N hN ξ t - solution P b' N hN η t‖ ≤
      (‖ξ - η‖ + δ * t) * Real.exp (2 * b.lip * t) := by
  let X := solution P b N hN ξ
  let Y := solution P b' N hN η
  have hXc : Continuous X := continuous_solution P b N hN ξ
  have hYc : Continuous Y := continuous_solution P b' N hN η
  have hcont : ContinuousOn (fun t ↦ ‖X t - Y t‖) (Icc 0 T) :=
    (hXc.sub hYc).norm.continuousOn
  have hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖X t - Y t‖ - ‖X s - Y s‖ ≤ ∫ τ in s..t, (2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + δ) := by
    intro s hs t ht hst
    have hdiff_eq : X t - Y t - (X s - Y s) =
        ∫ τ in s..t, (b.lift P τ (X τ) - b'.lift P τ (Y τ)) := by
      have hXt := solution_eq P b N hN ξ t
      have hXs := solution_eq P b N hN ξ s
      have hYt := solution_eq P b' N hN η t
      have hYs := solution_eq P b' N hN η s
      have hc1 : Continuous fun τ ↦ b.lift P τ (X τ) := b.continuous_lift_comp P hXc
      have hc2 : Continuous fun τ ↦ b'.lift P τ (Y τ) := b'.continuous_lift_comp P hYc
      have hXst : X t - N t - (X s - N s) = ∫ τ in s..t, b.lift P τ (X τ) := by
        dsimp only [X]
        rw [hXt, hXs]
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hc1.intervalIntegrable (μ := volume) 0 s) (hc1.intervalIntegrable (μ := volume) s t)
        have h' : (ξ + ∫ r in (0 : ℝ)..t, b.lift P r (X r)) -
            (ξ + ∫ r in (0 : ℝ)..s, b.lift P r (X r)) =
            ∫ r in s..t, b.lift P r (X r) := by
          rw [← h]; abel
        simpa [add_sub_cancel_right] using h'
      have hYst : Y t - N t - (Y s - N s) = ∫ τ in s..t, b'.lift P τ (Y τ) := by
        dsimp only [Y]
        rw [hYt, hYs]
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hc2.intervalIntegrable (μ := volume) 0 s) (hc2.intervalIntegrable (μ := volume) s t)
        have h' : (η + ∫ r in (0 : ℝ)..t, b'.lift P r (Y r)) -
            (η + ∫ r in (0 : ℝ)..s, b'.lift P r (Y r)) =
            ∫ r in s..t, b'.lift P r (Y r) := by
          rw [← h]; abel
        simpa [add_sub_cancel_right] using h'
      calc X t - Y t - (X s - Y s)
          = (X t - N t - (X s - N s)) - (Y t - N t - (Y s - N s)) := by abel
        _ = (∫ τ in s..t, b.lift P τ (X τ)) - ∫ τ in s..t, b'.lift P τ (Y τ) := by
            rw [hXst, hYst]
        _ = ∫ τ in s..t, (b.lift P τ (X τ) - b'.lift P τ (Y τ)) :=
            (intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) s t)
              (hc2.intervalIntegrable (μ := volume) s t)).symm
    have hnorm : ‖X t - Y t‖ - ‖X s - Y s‖ ≤ ‖(X t - Y t) - (X s - Y s)‖ :=
      norm_sub_norm_le _ _
    have hcint : Continuous fun τ ↦ b.lift P τ (X τ) - b'.lift P τ (Y τ) :=
      (b.continuous_lift_comp P hXc).sub (b'.continuous_lift_comp P hYc)
    have hint_le : ‖∫ τ in s..t, (b.lift P τ (X τ) - b'.lift P τ (Y τ))‖ ≤
        ∫ τ in s..t, ‖b.lift P τ (X τ) - b'.lift P τ (Y τ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hst
    have hpw : ∀ τ ∈ Icc s t,
        ‖b.lift P τ (X τ) - b'.lift P τ (Y τ)‖ ≤ 2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + δ := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
      calc ‖b.lift P τ (X τ) - b'.lift P τ (Y τ)‖
          ≤ ‖b.lift P τ (X τ) - b.lift P τ (Y τ)‖ +
              ‖b.lift P τ (Y τ) - b'.lift P τ (Y τ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + δ :=
            add_le_add (b.norm_lift_sub_le P τ (X τ) (Y τ)) (hdiff τ hτT)
    have hint2 : ∫ τ in s..t, ‖b.lift P τ (X τ) - b'.lift P τ (Y τ)‖ ≤
        ∫ τ in s..t, (2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + δ) :=
      intervalIntegral.integral_mono_on hst (hcint.norm.intervalIntegrable (μ := volume) s t)
        (((hXc.sub hYc).norm.const_mul _ |>.add continuous_const).intervalIntegrable
          (μ := volume) s t) hpw
    exact hnorm.trans (by rw [hdiff_eq]; exact hint_le.trans hint2)
  have hgr := ODE.le_add_integral_exp_of_sub_le_integral_l1 hcont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hinc
  intro t ht
  have ht' := hgr t ht
  have h0 : X 0 - Y 0 = ξ - η := by
    have h1 := solution_eq P b N hN ξ 0
    have h2 := solution_eq P b' N hN η 0
    simp only [intervalIntegral.integral_same, add_zero] at h1 h2
    dsimp only [X, Y]
    rw [h1, h2]
    abel
  have hint1 : ∫ _ in (0 : ℝ)..t, (2 * (b.lip : ℝ)) = 2 * (b.lip : ℝ) * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hint2 : ∫ s in (0 : ℝ)..t, δ * Real.exp (∫ _ in s..t, (2 * (b.lip : ℝ))) ≤
      (δ * t) * Real.exp (2 * b.lip * t) := by
    have hmono : ∀ s ∈ Icc 0 t,
        δ * Real.exp (∫ _ in s..t, (2 * (b.lip : ℝ))) ≤ δ * Real.exp (2 * b.lip * t) := by
      intro s hs'
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hδ
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : (t - s) * (2 * (b.lip : ℝ)) ≤ 2 * (b.lip : ℝ) * t := by
        have hb0 : (0 : ℝ) ≤ b.lip := b.lip.2
        nlinarith [hs'.1, hb0]
      exact this
    have hc : Continuous fun s ↦ δ * Real.exp (∫ _ in s..t, (2 * (b.lip : ℝ))) := by
      refine continuous_const.mul (Real.continuous_exp.comp ?_)
      simp_rw [intervalIntegral.integral_const, smul_eq_mul]
      fun_prop
    calc ∫ s in (0 : ℝ)..t, δ * Real.exp (∫ _ in s..t, (2 * (b.lip : ℝ)))
        ≤ ∫ _ in (0 : ℝ)..t, δ * Real.exp (2 * b.lip * t) :=
          intervalIntegral.integral_mono_on ht.1 (hc.intervalIntegrable (μ := volume) 0 t)
            (continuous_const.intervalIntegrable (μ := volume) 0 t) hmono
      _ = (δ * t) * Real.exp (2 * b.lip * t) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          ring
  rw [h0, hint1] at ht'
  rw [add_mul]
  exact ht'.trans (add_le_add_right hint2 _)

end Stability

section BrownianForcing

/-- Any real random variable with centered Gaussian law `N(0, v)` is square-integrable with
squared `L²` norm equal to `v`. -/
theorem hasLaw_gaussianReal_memLp_two {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) (P : Measure Ω)) :
    MemLp Z 2 (P : Measure Ω) ∧
      ‖(hZ.memLp (memLp_id_gaussianReal (2 : ℝ≥0))).toLp Z‖ ^ 2 = (v : ℝ) := by
  have hm : MemLp Z 2 (P : Measure Ω) := hZ.memLp (memLp_id_gaussianReal (2 : ℝ≥0))
  refine ⟨hm, ?_⟩
  have hnorm : (eLpNorm Z 2 (P : Measure Ω)).toReal =
      (∫ ω, ‖Z ω‖ ^ 2 ∂(P : Measure Ω)) ^ (1 / 2 : ℝ) := by
    have he := hm.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at he
    rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)]
    simp [one_div]
  have hsq : ‖hm.toLp Z‖ ^ 2 = ∫ ω, ‖Z ω‖ ^ 2 ∂(P : Measure Ω) := by
    rw [Lp.norm_toLp, hnorm, ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have hmean : (P : Measure Ω)[Z] = 0 := by
    rw [hZ.integral_eq, integral_id_gaussianReal]
  have hvar : ∫ ω, ‖Z ω‖ ^ 2 ∂(P : Measure Ω) = (v : ℝ) := by
    have hv := hZ.variance_eq
    rw [variance_eq_integral hZ.aemeasurable, hmean, variance_id_gaussianReal] at hv
    simpa [Real.norm_eq_abs, sq_abs] using hv
  exact hsq.trans hvar

/-- On any probability space carrying a real Brownian motion `W`, each coordinate `W t` lies in
`L²(P; ℝ)`. -/
theorem brownian_memLp_two {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W (P : Measure Ω)) (t : ℝ≥0) :
    MemLp (W t) 2 (P : Measure Ω) :=
  (hW.hasLaw_eval t).memLp (memLp_id_gaussianReal (2 : ℝ≥0))

/-- Continuous-time `L²` increment formula for Brownian motion: `‖W t - W s‖_{L²}² = |t - s|`. -/
theorem brownian_l2_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W (P : Measure Ω)) (t s : ℝ≥0) :
    ‖(brownian_memLp_two P hW t).toLp (W t) -
      (brownian_memLp_two P hW s).toLp (W s)‖ ^ 2 = (nndist t s : ℝ) := by
  have hsub := hasLaw_gaussianReal_memLp_two P (hW.hasLaw_sub t s)
  have heq : (brownian_memLp_two P hW t).toLp (W t) -
      (brownian_memLp_two P hW s).toLp (W s) = hsub.1.toLp (W t - W s) := by
    ext1
    filter_upwards [Lp.coeFn_sub ((brownian_memLp_two P hW t).toLp (W t))
        ((brownian_memLp_two P hW s).toLp (W s)),
      MemLp.coeFn_toLp (brownian_memLp_two P hW t),
      MemLp.coeFn_toLp (brownian_memLp_two P hW s),
      MemLp.coeFn_toLp hsub.1] with ω h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  rw [heq]
  exact hsub.2

theorem memLp_smul_const_brownian {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W (P : Measure Ω)) (σ : E) (t : ℝ≥0) :
    MemLp (fun ω ↦ W t ω • σ) 2 (P : Measure Ω) :=
  memLp_of_ae_le P ((continuous_id.smul continuous_const).comp_aestronglyMeasurable
      (brownian_memLp_two P hW t).aestronglyMeasurable)
    ((brownian_memLp_two P hW t).toLp (W t)) (by
      filter_upwards [MemLp.coeFn_toLp (brownian_memLp_two P hW t)] with ω hω
      rw [norm_smul, Real.norm_eq_abs, hω, Real.norm_eq_abs, mul_comm, add_zero])

/-- Constant-direction Brownian forcing `t ↦ W_{t₊} • σ` in `L²(P; E)`. -/
def brownianForcing {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W (P : Measure Ω)) (σ : E) (t : ℝ) : L2Variable Ω P E :=
  (memLp_smul_const_brownian P hW σ t.toNNReal).toLp (fun ω ↦ W t.toNNReal ω • σ)

/-- The Brownian forcing path `t ↦ W_{t₊} • σ` is continuous in `L²(P; E)` (with `1/2`-Hölder
displacement bound `‖N_t - N_s‖ ≤ √|t - s| ‖σ‖`). -/
theorem continuous_brownianForcing {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W (P : Measure Ω)) (σ : E) :
    Continuous (brownianForcing P hW σ) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ t : ℝ,
      ‖brownianForcing P hW σ t - brownianForcing P hW σ s‖ ≤
        Real.sqrt (nndist t.toNNReal s.toNNReal : ℝ) * ‖σ‖ := by
    intro t
    obtain ⟨hm, hsq⟩ := hasLaw_gaussianReal_memLp_two P (hW.hasLaw_sub t.toNNReal s.toNNReal)
    have hmeas : AEStronglyMeasurable (fun ω ↦ W t.toNNReal ω • σ - W s.toNNReal ω • σ)
        (P : Measure Ω) :=
      (memLp_smul_const_brownian P hW σ t.toNNReal).aestronglyMeasurable.sub
        (memLp_smul_const_brownian P hW σ s.toNNReal).aestronglyMeasurable
    have hle : ∀ᵐ ω ∂(P : Measure Ω),
        ‖W t.toNNReal ω • σ - W s.toNNReal ω • σ‖ ≤
          ‖σ‖ * ‖(hm.toLp (W t.toNNReal - W s.toNNReal)) ω‖ + 0 := by
      filter_upwards [MemLp.coeFn_toLp hm] with ω hω
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, hω, Pi.sub_apply, Real.norm_eq_abs,
        add_zero, mul_comm]
    have heq : brownianForcing P hW σ t - brownianForcing P hW σ s =
        (memLp_of_ae_le P hmeas _ hle).toLp _ := by
      ext1
      filter_upwards [Lp.coeFn_sub (brownianForcing P hW σ t) (brownianForcing P hW σ s),
        MemLp.coeFn_toLp (memLp_smul_const_brownian P hW σ t.toNNReal),
        MemLp.coeFn_toLp (memLp_smul_const_brownian P hW σ s.toNNReal),
        MemLp.coeFn_toLp (memLp_of_ae_le P hmeas _ hle)] with ω h1 h2 h3 h4
      dsimp only [brownianForcing] at h1 ⊢
      rw [h1, h4, Pi.sub_apply, h2, h3]
    rw [heq]
    refine (norm_toLp_le_of_ae_le P hmeas _ (norm_nonneg σ) le_rfl hle).trans_eq ?_
    rw [add_zero, mul_comm, ← Real.sqrt_sq (norm_nonneg _)]
    congr 2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hc : Continuous fun t : ℝ ↦ Real.sqrt (nndist t.toNNReal s.toNNReal : ℝ) * ‖σ‖ := by
    refine (Real.continuous_sqrt.comp ?_).mul continuous_const
    exact NNReal.continuous_coe.comp (continuous_nndist.comp (continuous_real_toNNReal.prodMk
      continuous_const))
  simpa using hc.tendsto s

/-- Canonical constructed product space carrying an arbitrary initial law `μ₀` and an independent
continuous-path Wiener Brownian motion. -/
def prodWienerProb {E : Type*} [MeasurableSpace E] (μ₀ : ProbabilityMeasure E) :
    ProbabilityMeasure (E × C(ℝ≥0, ℝ)) :=
  ⟨(μ₀ : Measure E).prod wienerMeasure, inferInstance⟩

/-- Coordinate Brownian motion on `E × C(ℝ≥0, ℝ)` under `prodWienerProb μ₀`. -/
theorem isBrownianReal_prodWiener {E : Type*} [MeasurableSpace E] (μ₀ : ProbabilityMeasure E) :
    IsBrownianReal (fun t (p : E × C(ℝ≥0, ℝ)) ↦ p.2 t)
      (prodWienerProb μ₀ : Measure (E × C(ℝ≥0, ℝ))) := by
  have hlaw : HasLaw (fun p : E × C(ℝ≥0, ℝ) ↦ (fun t ↦ p.2 t)) gaussianLimit
      (prodWienerProb μ₀ : Measure (E × C(ℝ≥0, ℝ))) := by
    refine ⟨(Measurable.of_eval fun t ↦
        (ContinuousMap.measurable_eval t).comp measurable_snd).aemeasurable,
      ?_⟩
    change ((μ₀ : Measure E).prod wienerMeasure).map (fun p : E × C(ℝ≥0, ℝ) ↦ (fun t ↦ p.2 t)) = _
    rw [← Function.comp_def (fun (ω : C(ℝ≥0, ℝ)) t ↦ ω t) Prod.snd,
      ← Measure.map_map (Measurable.of_eval ContinuousMap.measurable_eval) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact hasLaw_wiener_coordinates.map_eq
  exact ⟨hlaw.IsPreBrownianReal, .of_forall fun p ↦ p.2.continuous⟩

/-- Square-integrability of the initial coordinate `Prod.fst` on `μ₀ ⊗ wienerMeasure`. -/
theorem memLp_prodWiener_fst {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ₀ : WassersteinTwoProbability (0 : E)) :
    MemLp (fun p : E × C(ℝ≥0, ℝ) ↦ p.1) 2
      (prodWienerProb μ₀.toProbabilityMeasure : Measure (E × C(ℝ≥0, ℝ))) := by
  have hm : MemLp (id : E → E) 2
      ((prodWienerProb μ₀.toProbabilityMeasure : Measure (E × C(ℝ≥0, ℝ))).map Prod.fst) := by
    change MemLp id 2 (((μ₀.toProbabilityMeasure : Measure E).prod wienerMeasure).map Prod.fst)
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact memLp_id μ₀
  exact hm.comp_of_map measurable_fst.aemeasurable

/-- Initial state `ξ₀(x, ω) = x` on `μ₀ ⊗ wienerMeasure` with law `μ₀`. -/
def prodWienerInit {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ₀ : WassersteinTwoProbability (0 : E)) :
    L2Variable (E × C(ℝ≥0, ℝ)) (prodWienerProb μ₀.toProbabilityMeasure) E :=
  (memLp_prodWiener_fst μ₀).toLp _

theorem law_prodWienerInit {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ₀ : WassersteinTwoProbability (0 : E)) :
    law (prodWienerProb μ₀.toProbabilityMeasure) (prodWienerInit μ₀) = μ₀ := by
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [law_toMeasure]
  have h1 : (prodWienerInit μ₀ : E × C(ℝ≥0, ℝ) → E) =ᵐ[
      (prodWienerProb μ₀.toProbabilityMeasure : Measure (E × C(ℝ≥0, ℝ)))] Prod.fst :=
    MemLp.coeFn_toLp _
  rw [Measure.map_congr h1]
  change ((μ₀.toProbabilityMeasure : Measure E).prod wienerMeasure).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- **Constructed Brownian McKean–Vlasov SDE (`20.02`, `[sznitman1991]`).**
Given an arbitrary initial `P₂(E)` law `μ₀`, a Lipschitz McKean–Vlasov drift `b`, and a diffusion
vector `σ : E` on any separable real Banach space `E`, there exists a unique continuous `L²`
solution `X_t = ξ₀ + ∫₀ᵗ b(s, X_s, law X_s) ds + W_{t₊} • σ` on the constructed product Wiener
space `E × C(ℝ≥0, ℝ)`, with `law ξ₀ = μ₀` and continuous `P₂(E)` law trajectory `t ↦ law (X_t)`.
This differs from `[sznitman1991]` by constructing additive Brownian SDE solutions directly on the
product Wiener space over arbitrary separable Banach spaces. -/
@[main_result, cite sznitman1991 "Section I.1 (Brownian McKean–Vlasov SDE)"
    (relation := adapted)]
theorem brownian_mckeanVlasov_existsUnique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] (μ₀ : WassersteinTwoProbability (0 : E)) (b : LipschitzDrift E)
    (σ : E) :
    ∃! X : ℝ → L2Variable (E × C(ℝ≥0, ℝ)) (prodWienerProb μ₀.toProbabilityMeasure) E,
      Continuous X ∧
        ∀ t, X t = prodWienerInit μ₀ +
          (∫ s in (0 : ℝ)..t, b.lift (prodWienerProb μ₀.toProbabilityMeasure) s (X s)) +
          brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
            (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ t :=
  mckeanVlasov_existsUnique (prodWienerProb μ₀.toProbabilityMeasure) b
    (brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ)
    (continuous_brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ)
    (prodWienerInit μ₀)

end BrownianForcing

section PicardContraction

/-- Clamping `ℝ → Icc 0 T` for extending continuous finite-horizon curves to all times. -/
def clampT {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem continuous_clampT {T : ℝ} (hT : 0 ≤ T) : Continuous (clampT hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

@[simp]
theorem clampT_of_mem {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (clampT hT t : ℝ) = t := by
  change max 0 (min t T) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- Integral Cauchy–Schwarz inequality `(∫_0^t f)^2 ≤ t * ∫_0^t f^2` for continuous functions. -/
theorem sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  set I : ℝ := ∫ s in (0 : ℝ)..t, f s
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (t * f s - I) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hexp : (fun s ↦ (t * f s - I) ^ 2) =
      fun s ↦ t ^ 2 * f s ^ 2 + (-2 * t * I * f s + I ^ 2) := by
    funext s; ring
  have h1 : Continuous fun s ↦ t ^ 2 * f s ^ 2 := by fun_prop
  have h2 : Continuous fun s ↦ -2 * t * I * f s := by fun_prop
  have h3 : Continuous fun s ↦ -2 * t * I * f s + I ^ 2 := by fun_prop
  rw [hexp, intervalIntegral.integral_add (h1.intervalIntegrable (μ := volume) 0 t)
      (h3.intervalIntegrable (μ := volume) 0 t),
    intervalIntegral.integral_add (h2.intervalIntegrable (μ := volume) 0 t)
      (continuous_const.intervalIntegrable (μ := volume) 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnonneg
  have hsimp : t ^ 2 * (∫ s in (0 : ℝ)..t, f s ^ 2) + (-2 * t * I * I + t * I ^ 2) =
      t * (t * (∫ s in (0 : ℝ)..t, f s ^ 2) - I ^ 2) := by ring
  change 0 ≤ t ^ 2 * (∫ s in (0 : ℝ)..t, f s ^ 2) + (-2 * t * I * I + t * I ^ 2) at hnonneg
  rw [hsimp] at hnonneg
  have hpos := nonneg_of_mul_nonneg_right hnonneg ht_pos
  linarith

/-- **Volterra–Picard contraction on `C([0, T], M)` (`20.01`, `20.02`, `[sznitman1991]`).**
Let `M` be any nonempty complete metric space (in particular `WassersteinTwoProbability (0 : E)`)
and `Φ : C([0, T], M) → C([0, T], M)` satisfy the squared Volterra stability estimate
`dist (Φ μ t) (Φ ν t)² ≤ C * ∫₀ᵗ dist (μ s) (ν s)² ds`. Then some iterate `Φ^[n]` is a
strict contraction on `C([0, T], M)`, `Φ` admits a unique fixed point `μ*`, and the Picard
iterates `Φ^[k] μ` converge uniformly to `μ*`.
This differs from `[sznitman1991]` by abstracting the Volterra `L²` contraction over arbitrary
complete metric spaces `M` and applying Mathlib's `ContractingWith.isFixedPt_fixedPoint_iterate`. -/
@[main_result, cite sznitman1991 "Theorem 1.1 (Picard contraction on path/measure curves)"
    (relation := adapted)]
theorem picard_volterra_existsUnique {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (Φ : C(Icc (0 : ℝ) T, M) → C(Icc (0 : ℝ) T, M))
    (hvol : ∀ μ ν (t : Icc (0 : ℝ) T),
      dist (Φ μ t) (Φ ν t) ^ 2 ≤
        C * ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2) :
    (∃! μ : C(Icc (0 : ℝ) T, M), Φ μ = μ) ∧
      ∀ μ₀ μ : C(Icc (0 : ℝ) T, M), Φ μ = μ →
        Tendsto (fun n ↦ Φ^[n] μ₀) atTop (𝓝 μ) := by
  have hiter : ∀ (n : ℕ) (μ ν : C(Icc (0 : ℝ) T, M)) (t : Icc (0 : ℝ) T),
      dist ((Φ^[n] μ) t) ((Φ^[n] ν) t) ^ 2 ≤
        (C * (t : ℝ)) ^ n / (Nat.factorial n : ℝ) * dist μ ν ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro μ ν t
      simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul]
      exact pow_le_pow_left₀ dist_nonneg ((ContinuousMap.dist_le dist_nonneg).1 le_rfl t) 2
    | succ n ih =>
      intro μ ν t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (hvol (Φ^[n] μ) (Φ^[n] ν) t).trans ?_
      have hcL : Continuous fun s : ℝ ↦
          dist ((Φ^[n] μ) (clampT hT s)) ((Φ^[n] ν) (clampT hT s)) ^ 2 := by
        have := continuous_clampT hT
        fun_prop
      have hcR : Continuous fun s : ℝ ↦
          (C * s) ^ n / (Nat.factorial n : ℝ) * dist μ ν ^ 2 := by fun_prop
      have hmono : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
          dist ((Φ^[n] μ) (clampT hT s)) ((Φ^[n] ν) (clampT hT s)) ^ 2 ≤
            (C * s) ^ n / (Nat.factorial n : ℝ) * dist μ ν ^ 2 := by
        intro s hs
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
        have := ih μ ν (clampT hT s)
        simpa [clampT_of_mem hT hsT] using this
      have hint1 : ∫ s in (0 : ℝ)..(t : ℝ),
          dist ((Φ^[n] μ) (clampT hT s)) ((Φ^[n] ν) (clampT hT s)) ^ 2 ≤
          ∫ s in (0 : ℝ)..(t : ℝ), (C * s) ^ n / (Nat.factorial n : ℝ) * dist μ ν ^ 2 :=
        intervalIntegral.integral_mono_on t.2.1 (hcL.intervalIntegrable (μ := volume) 0 t)
          (hcR.intervalIntegrable (μ := volume) 0 t) hmono
      have hint2 : C * ∫ s in (0 : ℝ)..(t : ℝ), (C * s) ^ n / (Nat.factorial n : ℝ) * dist μ ν ^ 2 =
          (C * (t : ℝ)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) * dist μ ν ^ 2 := by
        have hrew : (fun s ↦ (C * s) ^ n / (Nat.factorial n : ℝ) * dist μ ν ^ 2) =
            fun s ↦ (C ^ n / (Nat.factorial n : ℝ) * dist μ ν ^ 2) * s ^ n := by
          funext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ]
        push_cast
        rw [pow_succ, pow_succ]
        field_simp
        ring
      exact (mul_le_mul_of_nonneg_left hint1 hC).trans_eq hint2
  have hlim : Tendsto (fun n : ℕ ↦ (C * T) ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (C * T)).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (Φ^[N]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have h1 := hiter N μ ν t
    have h2 : (C * (t : ℝ)) ^ N / (Nat.factorial N : ℝ) ≤ (C * T) ^ N / (Nat.factorial N : ℝ) := by
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC t.2.1)
        (mul_le_mul_of_nonneg_left t.2.2 hC) N) (by positivity)
    have h3 : dist ((Φ^[N] μ) t) ((Φ^[N] ν) t) ^ 2 ≤ (1 / 2 * dist μ ν) ^ 2 := by
      calc dist ((Φ^[N] μ) t) ((Φ^[N] ν) t) ^ 2
          ≤ (C * (t : ℝ)) ^ N / (Nat.factorial N : ℝ) * dist μ ν ^ 2 := h1
        _ ≤ 1 / 4 * dist μ ν ^ 2 :=
            mul_le_mul_of_nonneg_right (h2.trans hN.le) (sq_nonneg _)
        _ = (1 / 2 * dist μ ν) ^ 2 := by ring
    exact (sq_le_sq₀ dist_nonneg (by positivity)).1 h3
  let : Nonempty C(Icc (0 : ℝ) T, M) := ⟨ContinuousMap.const _ (Classical.arbitrary M)⟩
  let μstar := hcon.fixedPoint (Φ^[N])
  have hfix : Φ μstar = μstar := hcon.isFixedPt_fixedPoint_iterate
  have huniq : ∀ μ, Φ μ = μ → μ = μstar := by
    intro μ hμ
    have hNfix : Φ^[N] μ = μ := Function.IsFixedPt.iterate hμ N
    exact hcon.fixedPoint_unique hNfix
  refine ⟨⟨μstar, hfix, huniq⟩, fun μ₀ μ hμ ↦ ?_⟩
  rw [huniq μ hμ]
  by_cases hN0 : N = 0
  · subst hN0
    have hle : ∀ μ ν : C(Icc (0 : ℝ) T, M), dist μ ν ≤ (1 / 2 : ℝ) * dist μ ν :=
      fun a b ↦ by simpa using hcon.dist_le_mul a b
    have hsub : Subsingleton (C(Icc (0 : ℝ) T, M)) :=
      ⟨fun a b ↦ dist_le_zero.1 (by linarith [hle a b])⟩
    have heq : (fun n ↦ Φ^[n] μ₀) = fun _ ↦ μstar := funext fun n ↦ Subsingleton.elim _ _
    rw [heq]
    exact tendsto_const_nhds
  · have hstep : ∀ k : ℕ, dist (Φ^[k] μ₀) μstar ≤
        (1 / 2 : ℝ) ^ (k / N) * (Finset.range N).sup'
          ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero hN0)⟩
          fun r ↦ dist (Φ^[r] μ₀) μstar := by
      intro k
      set B := (Finset.range N).sup' ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero hN0)⟩
        fun r ↦ dist (Φ^[r] μ₀) μstar
      have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
      nth_rw 1 [hdiv]
      rw [Function.iterate_add_apply]
      have hrem : k % N ∈ Finset.range N :=
        Finset.mem_range.2 (Nat.mod_lt k (Nat.pos_of_ne_zero hN0))
      have hB : dist (Φ^[k % N] μ₀) μstar ≤ B :=
        Finset.le_sup' (fun r ↦ dist (Φ^[r] μ₀) μstar) hrem
      have hit : ∀ q (x : C(Icc (0 : ℝ) T, M)),
          dist ((Φ^[N])^[q] x) μstar ≤ (1 / 2 : ℝ) ^ q * dist x μstar := by
        intro q
        induction q with
        | zero => intro x; simp
        | succ q ihq =>
          intro x
          rw [Function.iterate_succ_apply', pow_succ']
          have h1 := hcon.dist_le_mul ((Φ^[N])^[q] x) μstar
          rw [Function.IsFixedPt.iterate hfix N] at h1
          exact h1.trans (by
            simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, mul_assoc] using
              mul_le_mul_of_nonneg_left (ihq x) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have hmul : Φ^[N * (k / N)] (Φ^[k % N] μ₀) = (Φ^[N])^[k / N] (Φ^[k % N] μ₀) := by
        rw [← Function.iterate_mul, Nat.mul_comm]
      rw [hmul]
      exact (hit (k / N) (Φ^[k % N] μ₀)).trans
        (mul_le_mul_of_nonneg_left hB (by positivity))
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) hstep ?_
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k / N)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_atTop.2 fun q ↦ ⟨N * q, fun k hk ↦
          (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hN0)).2 (by rwa [Nat.mul_comm])⟩)
    simpa using hpow.mul_const _

end PicardContraction

section FrozenPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)

/-- Freezing the population curve `μ` in `b(t, x, μ(t))` yields a Lipschitz drift independent
of the evaluation measure argument. -/
def LipschitzDrift.freeze (b : LipschitzDrift E) (μ : ℝ → WassersteinTwoProbability (0 : E))
    (hμ : Continuous μ) : LipschitzDrift E where
  toFun t x _ := b.toFun t x (μ t)
  lip := b.lip
  norm_sub_le t x y _ _ := by
    have h := b.norm_sub_le t x y (μ t) (μ t)
    rw [dist_self, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) b.lip.2)
  continuous_time x _ :=
    b.continuous_uncurry.comp (continuous_id.prodMk (continuous_const.prodMk hμ))

/-- The **Picard frozen-law operator** on `C([0, T], P₂(E))`: given a candidate measure flow `μ`,
solve the frozen-law `L²` equation `X^μ_t = ξ + ∫₀ᵗ b(s, X^μ_s, μ_s) ds + N_t` and return
`t ↦ law P (X^μ_t)`. -/
def frozenLawMap (b : LipschitzDrift E) (N : ℝ → L2Variable Ω P E) (hN : Continuous N)
    (ξ : L2Variable Ω P E) {T : ℝ} (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, WassersteinTwoProbability (0 : E)) →
      C(Icc (0 : ℝ) T, WassersteinTwoProbability (0 : E)) := fun μ ↦
  let μ' : ℝ → WassersteinTwoProbability (0 : E) := fun t ↦ μ (clampT hT t)
  let hμ' : Continuous μ' := μ.continuous.comp (continuous_clampT hT)
  let X := solution P (b.freeze μ' hμ') N hN ξ
  ⟨fun t ↦ law P (X t.1),
    ((lipschitz_law P (H := E)).continuous.comp
      ((continuous_solution P (b.freeze μ' hμ') N hN ξ).comp continuous_subtype_val))⟩

/-- **Concrete Volterra contraction of `frozenLawMap` on `C([0, T], P₂(E))` (`20.02`,
`[sznitman1991]`).** The Picard map `μ ↦ law (X^μ)` satisfies the Volterra `L²` bound on
`C([0, T], P₂(E))`, so its iterates converge uniformly to the law curve `t ↦ law (X_t)` of the
constructed McKean–Vlasov solution `X`.
This differs from `[sznitman1991]` by obtaining Picard convergence for additive forcing on
arbitrary separable Banach spaces directly from `picard_volterra_existsUnique` and Grönwall. -/
@[main_result, cite sznitman1991 "Theorem 1.1 (Picard iteration in P₂(E))" (relation := adapted)]
theorem mckeanVlasov_picard_contraction (b : LipschitzDrift E) (N : ℝ → L2Variable Ω P E)
    (hN : Continuous N) (ξ : L2Variable Ω P E) {T : ℝ} (hT : 0 ≤ T) :
    let Φ := frozenLawMap P b N hN ξ hT
    let μstar : C(Icc (0 : ℝ) T, WassersteinTwoProbability (0 : E)) :=
      ⟨fun t ↦ law P (solution P b N hN ξ t.1),
        ((lipschitz_law P (H := E)).continuous.comp
          ((continuous_solution P b N hN ξ).comp continuous_subtype_val))⟩
    Φ μstar = μstar ∧ (∀ μ, Φ μ = μ → μ = μstar) ∧
      ∀ μ₀ : C(Icc (0 : ℝ) T, WassersteinTwoProbability (0 : E)),
        Tendsto (fun n ↦ Φ^[n] μ₀) atTop (𝓝 μstar) := by
  intro Φ μstar
  let μ_ext : C(Icc (0 : ℝ) T, WassersteinTwoProbability (0 : E)) →
      ℝ → WassersteinTwoProbability (0 : E) := fun μ t ↦ μ (clampT hT t)
  have hμ_ext : ∀ μ, Continuous (μ_ext μ) := fun μ ↦ μ.continuous.comp (continuous_clampT hT)
  have hvol : ∀ μ ν (t : Icc (0 : ℝ) T),
      dist (Φ μ t) (Φ ν t) ^ 2 ≤
        ((b.lip : ℝ) ^ 2 * T * Real.exp (4 * b.lip * T)) *
          ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2 := by
    intro μ ν t
    let X := solution P (b.freeze (μ_ext μ) (hμ_ext μ)) N hN ξ
    let Y := solution P (b.freeze (μ_ext ν) (hμ_ext ν)) N hN ξ
    have hXc : Continuous X := continuous_solution P (b.freeze (μ_ext μ) (hμ_ext μ)) N hN ξ
    have hYc : Continuous Y := continuous_solution P (b.freeze (μ_ext ν) (hμ_ext ν)) N hN ξ
    have hd : dist (Φ μ t) (Φ ν t) ≤ ‖X t.1 - Y t.1‖ := by
      simpa [Φ, frozenLawMap, dist_eq_norm] using
        (lipschitz_law P (H := E)).dist_le_mul (X t.1) (Y t.1)
    have hcont : ContinuousOn (fun s ↦ ‖X s - Y s‖) (Icc 0 (t : ℝ)) :=
      (hXc.sub hYc).norm.continuousOn
    let α : ℝ → ℝ := fun s ↦ b.lip * dist (μ (clampT hT s)) (ν (clampT hT s))
    have hα_c : Continuous α :=
      continuous_const.mul ((μ.continuous.comp (continuous_clampT hT)).dist
        (ν.continuous.comp (continuous_clampT hT)))
    have hinc : ∀ a ∈ Icc (0 : ℝ) (t : ℝ), ∀ c ∈ Icc (0 : ℝ) (t : ℝ), a ≤ c →
        ‖X c - Y c‖ - ‖X a - Y a‖ ≤
          ∫ τ in a..c, (2 * ((b.freeze (μ_ext μ) (hμ_ext μ)).lip : ℝ) * ‖X τ - Y τ‖ + α τ) := by
      intro a ha c hc hac
      have hdiff_eq : X c - Y c - (X a - Y a) =
          ∫ τ in a..c, ((b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (X τ) -
            (b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ)) := by
        have hc1 := (b.freeze (μ_ext μ) (hμ_ext μ)).continuous_lift_comp P hXc
        have hc2 := (b.freeze (μ_ext ν) (hμ_ext ν)).continuous_lift_comp P hYc
        have hXac : X c - N c - (X a - N a) =
            ∫ τ in a..c, (b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (X τ) := by
          dsimp only [X]
          rw [solution_eq P (b.freeze (μ_ext μ) (hμ_ext μ)) N hN ξ c,
            solution_eq P (b.freeze (μ_ext μ) (hμ_ext μ)) N hN ξ a]
          have h := intervalIntegral.integral_add_adjacent_intervals
            (hc1.intervalIntegrable (μ := volume) 0 a)
            (hc1.intervalIntegrable (μ := volume) a c)
          have h' : (ξ + ∫ r in (0 : ℝ)..c, (b.freeze (μ_ext μ) (hμ_ext μ)).lift P r (X r)) -
              (ξ + ∫ r in (0 : ℝ)..a, (b.freeze (μ_ext μ) (hμ_ext μ)).lift P r (X r)) =
              ∫ r in a..c, (b.freeze (μ_ext μ) (hμ_ext μ)).lift P r (X r) := by
            rw [← h]; abel
          simpa [add_sub_cancel_right] using h'
        have hYac : Y c - N c - (Y a - N a) =
            ∫ τ in a..c, (b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ) := by
          dsimp only [Y]
          rw [solution_eq P (b.freeze (μ_ext ν) (hμ_ext ν)) N hN ξ c,
            solution_eq P (b.freeze (μ_ext ν) (hμ_ext ν)) N hN ξ a]
          have h := intervalIntegral.integral_add_adjacent_intervals
            (hc2.intervalIntegrable (μ := volume) 0 a)
            (hc2.intervalIntegrable (μ := volume) a c)
          have h' : (ξ + ∫ r in (0 : ℝ)..c, (b.freeze (μ_ext ν) (hμ_ext ν)).lift P r (Y r)) -
              (ξ + ∫ r in (0 : ℝ)..a, (b.freeze (μ_ext ν) (hμ_ext ν)).lift P r (Y r)) =
              ∫ r in a..c, (b.freeze (μ_ext ν) (hμ_ext ν)).lift P r (Y r) := by
            rw [← h]; abel
          simpa [add_sub_cancel_right] using h'
        calc X c - Y c - (X a - Y a)
            = (X c - N c - (X a - N a)) - (Y c - N c - (Y a - N a)) := by abel
          _ = _ := by rw [hXac, hYac, ← intervalIntegral.integral_sub
              (hc1.intervalIntegrable (μ := volume) a c)
              (hc2.intervalIntegrable (μ := volume) a c)]
      have hpw : ∀ τ ∈ Icc a c,
          ‖(b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (X τ) -
            (b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ)‖ ≤
            2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + α τ := by
        intro τ _
        have h1 : ‖(b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (X τ) -
            (b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (Y τ)‖ ≤ 2 * b.lip * ‖X τ - Y τ‖ :=
          (b.freeze (μ_ext μ) (hμ_ext μ)).norm_lift_sub_le P τ (X τ) (Y τ)
        have hmeas : AEStronglyMeasurable
            (fun ω ↦ b.toFun τ (Y τ ω) (μ_ext μ τ) - b.toFun τ (Y τ ω) (μ_ext ν τ))
            (P : Measure Ω) :=
          (b.aestronglyMeasurable_comp P τ (Y τ) _).sub
            (b.aestronglyMeasurable_comp P τ (Y τ) _)
        have hbound : ∀ᵐ ω ∂(P : Measure Ω),
            ‖b.toFun τ (Y τ ω) (μ_ext μ τ) - b.toFun τ (Y τ ω) (μ_ext ν τ)‖ ≤
              0 * ‖(Y τ) ω‖ + α τ := by
          refine ae_of_all _ fun ω ↦ ?_
          have hb := b.norm_sub_le τ (Y τ ω) (Y τ ω) (μ_ext μ τ) (μ_ext ν τ)
          simpa [α, μ_ext, sub_self, norm_zero, zero_add] using hb
        have heq2 : (b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (Y τ) -
            (b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ) =
            (memLp_of_ae_le P hmeas _ hbound).toLp _ := by
          ext1
          filter_upwards [Lp.coeFn_sub ((b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (Y τ))
              ((b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ)),
            (b.freeze (μ_ext μ) (hμ_ext μ)).lift_ae P τ (Y τ),
            (b.freeze (μ_ext ν) (hμ_ext ν)).lift_ae P τ (Y τ),
            MemLp.coeFn_toLp (memLp_of_ae_le P hmeas _ hbound)] with ω w1 w2 w3 w4
          rw [w1, w4, Pi.sub_apply, w2, w3]
          rfl
        have h2 : ‖(b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (Y τ) -
            (b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ)‖ ≤ α τ := by
          rw [heq2]
          have hnn : 0 ≤ α τ := mul_nonneg b.lip.2 dist_nonneg
          simpa using norm_toLp_le_of_ae_le P hmeas (Y τ) le_rfl hnn hbound
        exact (norm_sub_le_norm_sub_add_norm_sub _ ((b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (Y τ))
          _).trans (add_le_add h1 h2)
      have hcint : Continuous fun τ ↦
          (b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (X τ) -
            (b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ) :=
        ((b.freeze (μ_ext μ) (hμ_ext μ)).continuous_lift_comp P hXc).sub
          ((b.freeze (μ_ext ν) (hμ_ext ν)).continuous_lift_comp P hYc)
      have hint2 : ∫ τ in a..c, ‖(b.freeze (μ_ext μ) (hμ_ext μ)).lift P τ (X τ) -
            (b.freeze (μ_ext ν) (hμ_ext ν)).lift P τ (Y τ)‖ ≤
          ∫ τ in a..c, (2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + α τ) :=
        intervalIntegral.integral_mono_on hac (hcint.norm.intervalIntegrable (μ := volume) a c)
          (((hXc.sub hYc).norm.const_mul _ |>.add hα_c).intervalIntegrable
            (μ := volume) a c) hpw
      exact (norm_sub_norm_le _ _).trans (by
        rw [hdiff_eq]
        exact (intervalIntegral.norm_integral_le_integral_norm hac).trans hint2)
    have hgr := ODE.le_add_integral_exp_of_sub_le_integral_l1 hcont (hα_c.integrableOn_Icc)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hinc t.1 (right_mem_Icc.mpr t.2.1)
    have h0 : X 0 - Y 0 = 0 := by
      dsimp only [X, Y]
      rw [solution_eq P (b.freeze (μ_ext μ) (hμ_ext μ)) N hN ξ 0,
        solution_eq P (b.freeze (μ_ext ν) (hμ_ext ν)) N hN ξ 0]
      simp
    rw [h0, norm_zero, zero_mul, zero_add] at hgr
    have hmono : ∀ s ∈ Icc 0 (t : ℝ),
        α s * Real.exp (∫ _ in s..(t : ℝ), (2 * ((b.freeze (μ_ext μ) (hμ_ext μ)).lip : ℝ))) ≤
          Real.exp (2 * b.lip * T) * α s := by
      intro s hs
      have hexp : ∫ _ in s..(t : ℝ), (2 * ((b.freeze (μ_ext μ) (hμ_ext μ)).lip : ℝ)) ≤
          2 * b.lip * T := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        change ((t : ℝ) - s) * (2 * (b.lip : ℝ)) ≤ 2 * (b.lip : ℝ) * T
        have hb0 : (0 : ℝ) ≤ b.lip := b.lip.2
        have htT : (t : ℝ) ≤ T := t.2.2
        nlinarith [hs.1]
      rw [mul_comm (Real.exp (2 * (b.lip : ℝ) * T)) (α s)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (mul_nonneg b.lip.2 dist_nonneg)
    have hcexp : Continuous fun s ↦
        α s * Real.exp (∫ _ in s..(t : ℝ), (2 * ((b.freeze (μ_ext μ) (hμ_ext μ)).lip : ℝ))) := by
      refine hα_c.mul (Real.continuous_exp.comp ?_)
      simp_rw [intervalIntegral.integral_const, smul_eq_mul]
      fun_prop
    have hle1 : ‖X t.1 - Y t.1‖ ≤ Real.exp (2 * b.lip * T) * ∫ s in (0 : ℝ)..(t : ℝ), α s := by
      refine hgr.trans ?_
      calc ∫ s in (0 : ℝ)..(t : ℝ),
            α s * Real.exp (∫ _ in s..(t : ℝ), (2 * ((b.freeze (μ_ext μ) (hμ_ext μ)).lip : ℝ)))
          ≤ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * b.lip * T) * α s :=
            intervalIntegral.integral_mono_on t.2.1 (hcexp.intervalIntegrable (μ := volume) 0 t)
              ((hα_c.const_mul _).intervalIntegrable (μ := volume) 0 t) hmono
        _ = Real.exp (2 * b.lip * T) * ∫ s in (0 : ℝ)..(t : ℝ), α s :=
            intervalIntegral.integral_const_mul _ _
    have hcs := sq_intervalIntegral_le (f := fun s ↦ dist (μ (clampT hT s)) (ν (clampT hT s)))
      ((μ.continuous.comp (continuous_clampT hT)).dist
        (ν.continuous.comp (continuous_clampT hT))) t.2.1
    have hle2 : dist (Φ μ t) (Φ ν t) ≤
        (b.lip : ℝ) * Real.exp (2 * b.lip * T) *
          ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) := by
      refine hd.trans (hle1.trans_eq ?_)
      simp only [α, intervalIntegral.integral_const_mul]
      ring
    have hsq : dist (Φ μ t) (Φ ν t) ^ 2 ≤
        ((b.lip : ℝ) * Real.exp (2 * b.lip * T) *
          ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s))) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle2 2
    refine hsq.trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have hexp_eq : (2 : ℕ) * (2 * (b.lip : ℝ) * T) = 4 * b.lip * T := by ring
    rw [hexp_eq]
    have hmul1 : (b.lip : ℝ) ^ 2 * Real.exp (4 * b.lip * T) *
        (∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s))) ^ 2 ≤
        (b.lip : ℝ) ^ 2 * Real.exp (4 * b.lip * T) *
          (t.1 * ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hmul2 : (b.lip : ℝ) ^ 2 * Real.exp (4 * b.lip * T) *
        (t.1 * ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2) ≤
        ((b.lip : ℝ) ^ 2 * T * Real.exp (4 * b.lip * T)) *
          ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2 := by
      have hi_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2 :=
        intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ sq_nonneg _
      have htT : (t : ℝ) ≤ T := t.2.2
      calc (b.lip : ℝ) ^ 2 * Real.exp (4 * b.lip * T) *
            (t.1 * ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2)
          = (b.lip : ℝ) ^ 2 * t.1 * Real.exp (4 * b.lip * T) *
              ∫ s in (0 : ℝ)..(t : ℝ), dist (μ (clampT hT s)) (ν (clampT hT s)) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT (sq_nonneg _))
              (Real.exp_nonneg _)) hi_nn
    exact hmul1.trans hmul2
  let : Nonempty (WassersteinTwoProbability (0 : E)) := ⟨WassersteinTwoProbability.dirac 0 0⟩
  obtain ⟨⟨μ0, hfix0, huniq0⟩, hconv0⟩ :=
    picard_volterra_existsUnique hT (by positivity) Φ hvol
  have hfixed_star : Φ μstar = μstar := by
    ext1 t
    dsimp only [Φ, frozenLawMap, μstar]
    have hdiff0 : ∀ s ∈ Icc (0 : ℝ) T,
        ‖(b.freeze (μ_ext μstar) (hμ_ext μstar)).lift P s (solution P b N hN ξ s) -
          b.lift P s (solution P b N hN ξ s)‖ ≤ 0 := by
      intro s hs
      have hmeq : μ_ext μstar s = law P (solution P b N hN ξ s) := by
        simp [μ_ext, μstar, clampT_of_mem hT hs]
      have hlift : (b.freeze (μ_ext μstar) (hμ_ext μstar)).lift P s (solution P b N hN ξ s) =
          b.lift P s (solution P b N hN ξ s) := by
        ext1
        filter_upwards [(b.freeze (μ_ext μstar) (hμ_ext μstar)).lift_ae P s _,
          b.lift_ae P s _] with ω w1 w2
        rw [w1, w2]
        simp only [LipschitzDrift.freeze, hmeq]
      rw [hlift, sub_self, norm_zero]
    have hzero := solution_drift_perturb_norm_sub_le P (b.freeze (μ_ext μstar) (hμ_ext μstar))
      b N hN ξ ξ le_rfl hdiff0 t.1 t.2
    simp only [sub_self, norm_zero, zero_mul, add_zero] at hzero
    have heq : solution P (b.freeze (μ_ext μstar) (hμ_ext μstar)) N hN ξ t.1 =
        solution P b N hN ξ t.1 := sub_eq_zero.1 (norm_le_zero_iff.1 hzero)
    exact congrArg (law P) heq
  exact ⟨hfixed_star, fun μ hμ ↦ (huniq0 μ hμ).trans (huniq0 μstar hfixed_star).symm,
    fun μ₀ ↦ hconv0 μ₀ μstar hfixed_star⟩

end FrozenPicard


end OptimizationDynamics.McKeanVlasovFlow
