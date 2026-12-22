/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.HilbertLions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact

/-!
# Wasserstein differentiability along transport paths and optimal couplings

Establishes intrinsic quadratic-Wasserstein (`W₂`) differentiability on `P₂(H)` for any
separable real Hilbert space `H` (`20.21`), connecting Hilbert Lions lifts (`HilbertLions.lean`)
to directional transport rays, differentiable `L²` curves, and intrinsic `W₂` Taylor
expansions along optimal transport couplings:

- Linear transport rays `transportPath μ V t := (id + t • V)# μ` with speed bound
  `dist (transportPath μ V t) μ ≤ |t| * ‖V‖`, directional `HasDerivAt`, and `o(t)`
  Taylor expansion (`wasserstein_taylor_transport`).
- `L²`-curve chain rule `hilbert_lions_chain_rule_l2_curve` for any sample space `(Ω, P)`.
- Optimal-coupling `W₂` Taylor differentiability `wasserstein_taylor_of_uniform_lift`
  (`|U ν - U μ - ∫ ⟨g(x), y - x⟩ dπ| = o(W₂(μ, ν))` along every optimal coupling `π`),
  plus explicit `O(W₂(μ, ν)²)` optimal-coupling Taylor bounds for second moment,
  `C^{1,1}` potential energy (`potential_energy_wasserstein_taylor`), and `C^{1,1}`
  pairwise interaction energy (`interaction_energy_wasserstein_taylor`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace OptimizationDynamics.WassersteinDifferentiability

open OptimizationDynamics.HilbertLions

section TransportPaths

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Affine perturbation `x + t • V(x)` in `L²(μ; H)` for `V ∈ L²(μ; H)`. -/
def affineField (μ : WassersteinTwoProbability (0 : H))
    (V : L2Variable H μ.toProbabilityMeasure H) (t : ℝ) :
    L2Variable H μ.toProbabilityMeasure H :=
  identityVariable μ + t • V

/-- Transport path `t ↦ (id + t • V)# μ` inside `P₂(H)`. -/
def transportPath (μ : WassersteinTwoProbability (0 : H))
    (V : L2Variable H μ.toProbabilityMeasure H) (t : ℝ) :
    WassersteinTwoProbability (0 : H) :=
  law μ.toProbabilityMeasure (affineField μ V t)

theorem transportPath_zero (μ : WassersteinTwoProbability (0 : H))
    (V : L2Variable H μ.toProbabilityMeasure H) :
    transportPath μ V 0 = μ := by
  simp [transportPath, affineField, law_identityVariable]

theorem transportPath_toMeasure (μ : WassersteinTwoProbability (0 : H))
    (V : L2Variable H μ.toProbabilityMeasure H) (t : ℝ) :
    ((transportPath μ V t).toProbabilityMeasure : Measure H) =
      (μ.toProbabilityMeasure : Measure H).map (fun x : H ↦ x + t • V x) := by
  rw [transportPath, law_toMeasure]
  refine Measure.map_congr ?_
  filter_upwards [Lp.coeFn_add (identityVariable μ) (t • V), identityVariable_ae μ,
    Lp.coeFn_smul t V] with x hadd hid hsmul
  dsimp only [affineField]
  rw [hadd]
  change (identityVariable μ x) + (t • V) x = x + t • V x
  rw [hid, id_eq, hsmul]
  rfl

/-- Quantitative `W₂` speed bound `W₂((id + t • V)# μ, μ) ≤ |t| ‖V‖_{L²(μ)}`. -/
theorem transportPath_dist_le [StandardBorelSpace H]
    (μ : WassersteinTwoProbability (0 : H))
    (V : L2Variable H μ.toProbabilityMeasure H) (t : ℝ) :
    dist (transportPath μ V t) μ ≤ |t| * ‖V‖ := by
  have hed := law_edist_le μ.toProbabilityMeasure (affineField μ V t) (identityVariable μ)
  rw [← transportPath, law_identityVariable] at hed
  have hsub : affineField μ V t - identityVariable μ = t • V := by
    simp [affineField]
  have hdist : dist (transportPath μ V t) μ ≤ dist (affineField μ V t) (identityVariable μ) := by
    rw [dist_edist, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top _ _) hed
  calc dist (transportPath μ V t) μ
      ≤ dist (affineField μ V t) (identityVariable μ) := hdist
    _ = ‖affineField μ V t - identityVariable μ‖ := dist_eq_norm _ _
    _ = ‖t • V‖ := by rw [hsub]
    _ = |t| * ‖V‖ := by rw [norm_smul, Real.norm_eq_abs]

omit [SecondCountableTopology H] in
/-- Lift Fréchet differentiability yields exact directional derivatives along affine paths. -/
theorem hasDerivAt_affine {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {U : WassersteinTwoProbability (0 : H) → ℝ}
    {X G : L2Variable Ω P H} (hU : HasLiftDerivativeAt P U X G) (V : L2Variable Ω P H) :
    HasDerivAt (fun t : ℝ ↦ U (law P (X + t • V))) (pairing P G V) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ X + t • V) V 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add X
  unfold HasLiftDerivativeAt at hU
  have hU' : HasFDerivAt (fun Y : L2Variable Ω P H ↦ U (law P Y)) (pairing P G)
      (X + (0 : ℝ) • V) := by
    simpa only [zero_smul, add_zero] using hU
  exact hU'.comp_hasDerivAt 0 hcurve

/-- Coherent Hilbert Lions differentiability implies directional differentiability along every
`L²(μ; H)` transport ray `(id + t • V)# μ`. -/
theorem hasDerivAt_transport
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {μ : WassersteinTwoProbability (0 : H)} {g : H → H}
    (hU : HasHilbertLionsDerivativeAt U μ g)
    (V : L2Variable H μ.toProbabilityMeasure H) :
    HasDerivAt (fun t : ℝ ↦ U (transportPath μ V t))
      (∫ x : H, inner ℝ (g x) (V x) ∂(μ.toProbabilityMeasure : Measure H)) 0 := by
  obtain ⟨G, hG, dG⟩ :=
    hU.lift μ.toProbabilityMeasure (identityVariable μ) (law_identityVariable μ)
  have hd := hasDerivAt_affine μ.toProbabilityMeasure dG V
  have hpair : pairing μ.toProbabilityMeasure G V =
      ∫ x : H, inner ℝ (g x) (V x) ∂(μ.toProbabilityMeasure : Measure H) := by
    rw [pairing, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG, identityVariable_ae μ] with x hxG hxid
    rw [hxG, hxid, id_eq]
  simpa only [transportPath, affineField, hpair] using hd

/-- **Wasserstein directional Taylor expansion along transport rays (`20.21`, `[ambrosio2008]`).**
For any coherent Hilbert Lions derivative `g` of `U` at `μ ∈ P₂(H)` and any displacement field
`V ∈ L²(μ; H)`, `U((id + t • V)# μ) = U(μ) + t ∫ ⟨g(x), V(x)⟩ dμ(x) + o(t)`.
This differs from `[ambrosio2008]` by deriving the expansion on an arbitrary separable Hilbert
space `H` via the `L²(μ; H)` Lions lift rather than Euclidean optimal-transport maps. -/
@[main_result, cite ambrosio2008 "Proposition 10.3.18 (Directional Wasserstein derivative)"
  (relation := adapted)]
theorem wasserstein_taylor_transport
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {μ : WassersteinTwoProbability (0 : H)} {g : H → H}
    (hU : HasHilbertLionsDerivativeAt U μ g)
    (V : L2Variable H μ.toProbabilityMeasure H) :
    (fun t : ℝ ↦ U (transportPath μ V t) - U μ -
      t * ∫ x : H, inner ℝ (g x) (V x) ∂(μ.toProbabilityMeasure : Measure H))
      =o[𝓝 (0 : ℝ)] id := by
  have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_transport hU V)
  rw [Asymptotics.isLittleO_iff] at hd ⊢
  intro c hc
  simpa only [zero_add, transportPath_zero, smul_eq_mul, id_eq] using hd hc

omit [SecondCountableTopology H] in
/-- **Chain rule along differentiable `L²` curves (`20.21`, `[carmona2018]`).**
For any probability space `(Ω, P)` and differentiable `L²(Ω, P; H)` curve `t ↦ X(t)` passing
through `law P (X t₀) = μ` with velocity `V`,
`d/dt U(law P (X t))|_{t₀} = ∫ ⟨g(X t₀), V⟩ dP`.
This differs from `[carmona2018]` by working directly in an arbitrary separable Hilbert space
`H` without requiring `Ω` to be atomless. -/
@[main_result, cite carmona2018 "Proposition 5.26 (Chain rule along L² curves)"
  (relation := adapted)]
theorem hilbert_lions_chain_rule_l2_curve {Ω : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω)
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {μ : WassersteinTwoProbability (0 : H)} {g : H → H}
    (hU : HasHilbertLionsDerivativeAt U μ g)
    {X : ℝ → L2Variable Ω P H} {V : L2Variable Ω P H} {t₀ : ℝ}
    (hX : HasDerivAt X V t₀) (hμ : law P (X t₀) = μ) :
    HasDerivAt (fun t : ℝ ↦ U (law P (X t)))
      (∫ ω : Ω, inner ℝ (g (X t₀ ω)) (V ω) ∂(P : Measure Ω)) t₀ := by
  obtain ⟨G, hG, dG⟩ := hU.lift P (X t₀) hμ
  have hcomp : HasDerivAt (fun t : ℝ ↦ U (law P (X t))) (pairing P G V) t₀ :=
    dG.comp_hasDerivAt t₀ hX
  have hpair : pairing P G V =
      ∫ ω : Ω, inner ℝ (g (X t₀ ω)) (V ω) ∂(P : Measure Ω) := by
    rw [pairing, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG] with ω hω
    rw [hω]
  rwa [hpair] at hcomp

end TransportPaths

section OptimalCouplingTaylor

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- An optimal quadratic Wasserstein (`W₂`) coupling between `μ, ν ∈ P₂(H)`. -/
def IsOptimalWassersteinTwoCoupling (μ ν : WassersteinTwoProbability (0 : H))
    (π : Measure (H × H)) : Prop :=
  IsCoupling π (μ.toProbabilityMeasure : Measure H) (ν.toProbabilityMeasure : Measure H) ∧
    (∫⁻ p : H × H, edist p.1 p.2 ^ 2 ∂π) =
      wassersteinTwoCost (μ.toProbabilityMeasure : Measure H)
        (ν.toProbabilityMeasure : Measure H)

omit [InnerProductSpace ℝ H] in
/-- Optimal `W₂` couplings always exist on separable complete Hilbert spaces. -/
theorem exists_optimal_wasserstein_coupling [CompleteSpace H]
    (μ ν : WassersteinTwoProbability (0 : H)) :
    ∃ π : Measure (H × H), IsOptimalWassersteinTwoCoupling μ ν π :=
  exists_optimal_wassersteinTwoCoupling (μ.toProbabilityMeasure : Measure H)
    (ν.toProbabilityMeasure : Measure H)

omit [InnerProductSpace ℝ H] [BorelSpace H] [SecondCountableTopology H] in
private lemma isProbabilityMeasure_of_isCoupling {μ ν : WassersteinTwoProbability (0 : H)}
    {π : Measure (H × H)}
    (hπ : IsCoupling π (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H)) :
    IsProbabilityMeasure π := by
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
    hπ.map_fst, measure_univ]

omit [InnerProductSpace ℝ H] in
private lemma memLp_fst_of_isCoupling {μ ν : WassersteinTwoProbability (0 : H)}
    {π : Measure (H × H)}
    (hπ : IsCoupling π (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H)) :
    MemLp (Prod.fst : H × H → H) 2 π := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    measurable_fst.aestronglyMeasurable).mpr ?_
  have htr := lintegral_map (μ := π)
    (by fun_prop : Measurable fun x : H ↦ (‖x‖ₑ) ^ (2 : ℝ)) measurable_fst
  rw [hπ.map_fst] at htr
  rw [ENNReal.toReal_ofNat, ← htr]
  simpa only [edist_zero_right, ENNReal.rpow_two] using μ.finiteMoment

omit [InnerProductSpace ℝ H] in
private lemma memLp_snd_of_isCoupling {μ ν : WassersteinTwoProbability (0 : H)}
    {π : Measure (H × H)}
    (hπ : IsCoupling π (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H)) :
    MemLp (Prod.snd : H × H → H) 2 π := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    measurable_snd.aestronglyMeasurable).mpr ?_
  have htr := lintegral_map (μ := π)
    (by fun_prop : Measurable fun x : H ↦ (‖x‖ₑ) ^ (2 : ℝ)) measurable_snd
  rw [hπ.map_snd] at htr
  rw [ENNReal.toReal_ofNat, ← htr]
  simpa only [edist_zero_right, ENNReal.rpow_two] using ν.finiteMoment

omit [InnerProductSpace ℝ H] in
/-- For any optimal `W₂` coupling `π` between `μ` and `ν`, `∫ ‖y - x‖² dπ = W₂(μ, ν)²`. -/
theorem integral_disp_sq_of_optimal [StandardBorelSpace H]
    {μ ν : WassersteinTwoProbability (0 : H)} {π : Measure (H × H)}
    (hπ : IsOptimalWassersteinTwoCoupling μ ν π) :
    ∫ p : H × H, ‖p.2 - p.1‖ ^ 2 ∂π = dist μ ν ^ 2 := by
  have hi : Integrable (fun p : H × H ↦ ‖p.2 - p.1‖ ^ 2) π :=
    ((memLp_snd_of_isCoupling hπ.1).sub (memLp_fst_of_isCoupling hπ.1)).norm.integrable_sq
  have hofReal : (∫ p : H × H, ‖p.2 - p.1‖ ^ 2 ∂π) =
      (∫⁻ p : H × H, edist p.1 p.2 ^ 2 ∂π).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hi.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [edist_dist, dist_eq_norm, norm_sub_rev, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hofReal, hπ.2, WassersteinTwoProbability.dist_sq_eq_cost]

/-- Shared `L²(H × H, π; H)` decomposition for any optimal coupling `π` between `μ` and `ν`. -/
private lemma exists_optimal_coupling_L2_decomp [StandardBorelSpace H]
    {μ ν : WassersteinTwoProbability (0 : H)} {π : Measure (H × H)}
    (hπ : IsOptimalWassersteinTwoCoupling μ ν π) :
    ∃ (hP : IsProbabilityMeasure π)
      (X₀ Z : L2Variable (H × H) (@Measure.toProbabilityMeasure _ _ π hP) H),
      (∀ᵐ p ∂π, X₀ p = p.1) ∧
      (∀ᵐ p ∂π, Z p = p.2 - p.1) ∧
      law (@Measure.toProbabilityMeasure _ _ π hP) X₀ = μ ∧
      law (@Measure.toProbabilityMeasure _ _ π hP) (X₀ + Z) = ν ∧
      ‖Z‖ = dist μ ν := by
  have hP : IsProbabilityMeasure π := isProbabilityMeasure_of_isCoupling hπ.1
  let πP : ProbabilityMeasure (H × H) := @Measure.toProbabilityMeasure _ _ π hP
  have hfst := memLp_fst_of_isCoupling hπ.1
  have hsnd := memLp_snd_of_isCoupling hπ.1
  have hdisp := hsnd.sub hfst
  let X₀ : L2Variable (H × H) πP H := hfst.toLp Prod.fst
  let X₁ : L2Variable (H × H) πP H := hsnd.toLp Prod.snd
  let Z : L2Variable (H × H) πP H := hdisp.toLp (fun p : H × H ↦ p.2 - p.1)
  have hX₀_ae : ∀ᵐ p ∂π, X₀ p = p.1 := hfst.coeFn_toLp
  have hZ_ae : ∀ᵐ p ∂π, Z p = p.2 - p.1 := hdisp.coeFn_toLp
  have hX₁_ae : ∀ᵐ p ∂π, X₁ p = p.2 := hsnd.coeFn_toLp
  have hlaw₀ : law πP X₀ = μ := by
    apply WassersteinTwoProbability.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [law_toMeasure]
    change π.map X₀ = (μ.toProbabilityMeasure : Measure H)
    rw [Measure.map_congr hX₀_ae]
    exact hπ.1.map_fst
  have hadd_eq : X₀ + Z = X₁ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add X₀ Z, hX₀_ae, hZ_ae, hX₁_ae] with p hadd h0 hz h1
    rw [hadd]
    change X₀ p + Z p = X₁ p
    rw [h0, hz, h1]
    abel
  have hlaw₁ : law πP (X₀ + Z) = ν := by
    rw [hadd_eq]
    apply WassersteinTwoProbability.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [law_toMeasure]
    change π.map X₁ = (ν.toProbabilityMeasure : Measure H)
    rw [Measure.map_congr hX₁_ae]
    exact hπ.1.map_snd
  have hZ_sq : ‖Z‖ ^ 2 = dist μ ν ^ 2 := by
    rw [← integral_disp_sq_of_optimal hπ, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hZ_ae] with p hp
    change inner ℝ (Z p) (Z p) = ‖p.2 - p.1‖ ^ 2
    rw [hp, real_inner_self_eq_norm_sq]
  have hZ_norm : ‖Z‖ = dist μ ν := by
    nlinarith [norm_nonneg Z, dist_nonneg (x := μ) (y := ν)]
  exact ⟨hP, X₀, Z, hX₀_ae, hZ_ae, hlaw₀, hlaw₁, hZ_norm⟩

/-- Uniform `L²`-Fréchet differentiability across coupling probability spaces on `H × H`.
Every uniformly `L²`-differentiable Hilbert Lions lift satisfies this property. -/
def HasUniformLiftDerivativeAt (U : WassersteinTwoProbability (0 : H) → ℝ)
    (μ : WassersteinTwoProbability (0 : H)) (g : H → H) : Prop :=
  MemLp g 2 (μ.toProbabilityMeasure : Measure H) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ (π : Measure (H × H)) [IsProbabilityMeasure π]
      (X G Z : L2Variable (H × H) π.toProbabilityMeasure H),
      law π.toProbabilityMeasure X = μ →
      (∀ᵐ p ∂π, G p = g (X p)) →
      ‖Z‖ < δ →
      ‖U (law π.toProbabilityMeasure (X + Z)) - U μ -
        pairing π.toProbabilityMeasure G Z‖ ≤ ε * ‖Z‖

/-- **Intrinsic `W₂` Wasserstein differentiability from uniform `L²`-differentiability (`20.21`,
`[carmona2018]`).**
Under uniform `L²`-Fréchet differentiability at `μ`, `U` admits an intrinsic optimal-coupling `W₂`
first-order Taylor expansion: for every `ε > 0`, there exists `δ > 0` such that for all `ν ∈ P₂(H)`
with `W₂(ν, μ) < δ` and every optimal coupling `π` between `μ` and `ν`,
`|U ν - U μ - ∫ ⟨g(x), y - x⟩ dπ(x, y)| ≤ ε · W₂(ν, μ)`.
This differs from `[carmona2018]` by phrasing the coupling expansion directly over
`IsOptimalWassersteinTwoCoupling` on an arbitrary separable Hilbert space `H`. -/
@[main_result, cite carmona2018 "Lemma 5.45 / Intrinsic W₂ differentiability"
  (relation := adapted)]
theorem wasserstein_taylor_of_uniform_lift [StandardBorelSpace H]
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {μ : WassersteinTwoProbability (0 : H)} {g : H → H}
    (hU : HasUniformLiftDerivativeAt U μ g) :
    ∀ ε > 0, ∃ δ > 0, ∀ (ν : WassersteinTwoProbability (0 : H)) (π : Measure (H × H)),
      IsOptimalWassersteinTwoCoupling μ ν π → dist ν μ < δ →
      |U ν - U μ - ∫ p : H × H, inner ℝ (g p.1) (p.2 - p.1) ∂π| ≤ ε * dist ν μ := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hU.2 ε hε
  refine ⟨δ, hδ_pos, fun ν π hπ hdist ↦ ?_⟩
  obtain ⟨hP, X₀, Z, hX₀_ae, hZ_ae, hlaw₀, hlaw₁, hZ_norm⟩ :=
    exists_optimal_coupling_L2_decomp hπ
  let πP : ProbabilityMeasure (H × H) := @Measure.toProbabilityMeasure _ _ π hP
  have hMP : MeasurePreserving Prod.fst π (μ.toProbabilityMeasure : Measure H) :=
    ⟨measurable_fst, hπ.1.map_fst⟩
  have hg_mem : MemLp (fun p : H × H ↦ g (X₀ p)) 2 π :=
    (hU.1.comp_measurePreserving hMP).ae_eq (hX₀_ae.mono fun p hp ↦ congrArg g hp.symm)
  let G : L2Variable (H × H) πP H := hg_mem.toLp (fun p : H × H ↦ g (X₀ p))
  have hpair : pairing πP G Z = ∫ p : H × H, inner ℝ (g p.1) (p.2 - p.1) ∂π := by
    rw [pairing, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp, hX₀_ae, hZ_ae] with p hg h0 hz
    dsimp only [G]
    change inner ℝ ((hg_mem.toLp (fun p : H × H ↦ g (X₀ p))) p) (Z p) =
      inner ℝ (g p.1) (p.2 - p.1)
    rw [hg, h0, hz]
  have hbound := hδ π X₀ G Z hlaw₀ hg_mem.coeFn_toLp (by rwa [hZ_norm, dist_comm])
  rw [hlaw₁, hpair, hZ_norm, dist_comm, Real.norm_eq_abs] at hbound
  exact hbound

/-- Exact quadratic optimal-coupling Taylor identity for the second moment `∫ ‖x‖² dμ`:
`∫ ‖y‖² dν - ∫ ‖x‖² dμ - ∫ ⟨2x, y - x⟩ dπ = W₂(μ, ν)²` (`20.21`). -/
theorem secondMoment_wasserstein_taylor [StandardBorelSpace H]
    {μ ν : WassersteinTwoProbability (0 : H)} {π : Measure (H × H)}
    (hπ : IsOptimalWassersteinTwoCoupling μ ν π) :
    secondMoment ν - secondMoment μ -
      ∫ p : H × H, inner ℝ ((2 : ℝ) • p.1) (p.2 - p.1) ∂π = dist μ ν ^ 2 := by
  have hfst := memLp_fst_of_isCoupling hπ.1
  have hsnd := memLp_snd_of_isCoupling hπ.1
  have hdisp := hsnd.sub hfst
  have hi_fst : Integrable (fun p : H × H ↦ ‖p.1‖ ^ 2) π := hfst.norm.integrable_sq
  have hi_snd : Integrable (fun p : H × H ↦ ‖p.2‖ ^ 2) π := hsnd.norm.integrable_sq
  have hi_lin : Integrable (fun p : H × H ↦ inner ℝ ((2 : ℝ) • p.1) (p.2 - p.1)) π := by
    have h2 : MemLp (fun p : H × H ↦ (2 : ℝ) • p.1) 2 π := hfst.const_smul (2 : ℝ)
    have hmeas : AEStronglyMeasurable
        (fun p : H × H ↦ inner ℝ ((2 : ℝ) • p.1) (p.2 - p.1)) π :=
      h2.aestronglyMeasurable.inner hdisp.aestronglyMeasurable
    have hdom : Integrable (fun p : H × H ↦ ‖(2 : ℝ) • p.1‖ ^ 2 + ‖p.2 - p.1‖ ^ 2) π :=
      h2.norm.integrable_sq.add hdisp.norm.integrable_sq
    refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |inner ℝ ((2 : ℝ) • p.1) (p.2 - p.1)|
        ≤ ‖(2 : ℝ) • p.1‖ * ‖p.2 - p.1‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(2 : ℝ) • p.1‖ ^ 2 + ‖p.2 - p.1‖ ^ 2 := by
          have hd := sq_nonneg (‖(2 : ℝ) • p.1‖ - ‖p.2 - p.1‖)
          have h1 := sq_nonneg ‖(2 : ℝ) • p.1‖
          have h2 := sq_nonneg ‖p.2 - p.1‖
          nlinarith [hd]
  have hsm_μ : secondMoment μ = ∫ p : H × H, ‖p.1‖ ^ 2 ∂π := by
    unfold secondMoment
    rw [← hπ.1.map_fst, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have hsm_ν : secondMoment ν = ∫ p : H × H, ‖p.2‖ ^ 2 ∂π := by
    unfold secondMoment
    rw [← hπ.1.map_snd, integral_map measurable_snd.aemeasurable (by fun_prop)]
  have h12 : (∫ p : H × H, ‖p.2‖ ^ 2 ∂π) - (∫ p : H × H, ‖p.1‖ ^ 2 ∂π) =
      ∫ p : H × H, (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) ∂π := (integral_sub hi_snd hi_fst).symm
  have h123 : (∫ p : H × H, (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) ∂π) -
        (∫ p : H × H, inner ℝ ((2 : ℝ) • p.1) (p.2 - p.1) ∂π) =
      ∫ p : H × H, ((‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) - inner ℝ ((2 : ℝ) • p.1) (p.2 - p.1)) ∂π :=
    (integral_sub (hi_snd.sub hi_fst) hi_lin).symm
  rw [hsm_ν, hsm_μ, h12, h123, ← integral_disp_sq_of_optimal hπ]
  congr 1; ext p
  have h1 : ‖p.2‖ ^ 2 = inner ℝ p.2 p.2 := (real_inner_self_eq_norm_sq p.2).symm
  have h2 : ‖p.1‖ ^ 2 = inner ℝ p.1 p.1 := (real_inner_self_eq_norm_sq p.1).symm
  have h3 : ‖p.2 - p.1‖ ^ 2 = inner ℝ (p.2 - p.1) (p.2 - p.1) :=
    (real_inner_self_eq_norm_sq (p.2 - p.1)).symm
  rw [h1, h2, h3]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_comm p.2 p.1]
  ring

/-- **Optimal-coupling `W₂` Taylor bound for `C^{1,1}` potential energy (`20.21`,
`[ambrosio2008]`).**
For any `C^{1,1}` potential `V : H → ℝ` with `L`-Lipschitz gradient `∇V`, any `μ, ν ∈ P₂(H)` and
any optimal `W₂` coupling `π` between `μ` and `ν`,
`|∫ V dν - ∫ V dμ - ∫ ⟨∇V(x), y - x⟩ dπ(x, y)| ≤ L · W₂(μ, ν)²`.
This differs from `[ambrosio2008]` by proving the bound on arbitrary separable Hilbert spaces
`H` directly from the `L²(H × H, π; H)` Lions lift remainder estimate. -/
@[main_result, cite ambrosio2008 "Example 10.3.2 / Potential energy W₂ Taylor bound"
  (relation := adapted)]
theorem potential_energy_wasserstein_taylor [StandardBorelSpace H]
    {V : H → ℝ} {gradV : H → H} {L : NNReal}
    (hV : ∀ x : H, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hgradV : LipschitzWith L gradV)
    {μ ν : WassersteinTwoProbability (0 : H)} {π : Measure (H × H)}
    (hπ : IsOptimalWassersteinTwoCoupling μ ν π) :
    |(∫ x : H, V x ∂(ν.toProbabilityMeasure : Measure H)) -
      (∫ x : H, V x ∂(μ.toProbabilityMeasure : Measure H)) -
      ∫ p : H × H, inner ℝ (gradV p.1) (p.2 - p.1) ∂π| ≤ (L : ℝ) * dist μ ν ^ 2 := by
  obtain ⟨hP, X₀, Z, hX₀_ae, hZ_ae, hlaw₀, hlaw₁, hZ_norm⟩ :=
    exists_optimal_coupling_L2_decomp hπ
  let πP : ProbabilityMeasure (H × H) := @Measure.toProbabilityMeasure _ _ π hP
  have hgrad_mem : MemLp (fun p : H × H ↦ gradV (X₀ p)) 2 π := by
    have hmeas : AEStronglyMeasurable (fun p : H × H ↦ gradV (X₀ p)) π :=
      hgradV.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X₀)
    have hc : MemLp (fun _ : H × H ↦ ‖gradV 0‖) 2 π := memLp_const _
    have hdom : MemLp (fun p : H × H ↦ ‖gradV 0‖ + (L : ℝ) * ‖X₀ p‖) 2 π :=
      hc.add ((Lp.memLp X₀).norm.const_mul (L : ℝ))
    refine hdom.mono hmeas (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h0 := hgradV.dist_le_mul (X₀ p) 0
    rw [dist_eq_norm, dist_zero_right] at h0
    calc ‖gradV (X₀ p)‖ = ‖(gradV (X₀ p) - gradV 0) + gradV 0‖ := by simp
      _ ≤ ‖gradV (X₀ p) - gradV 0‖ + ‖gradV 0‖ := norm_add_le _ _
      _ ≤ ‖gradV 0‖ + (L : ℝ) * ‖X₀ p‖ := by linarith
  let G : L2Variable (H × H) πP H := hgrad_mem.toLp (fun p : H × H ↦ gradV (X₀ p))
  have hbound := potentialEnergy_lift_error_le hV hgradV πP X₀ G Z hgrad_mem.coeFn_toLp
  have hpair : pairing πP G Z = ∫ p : H × H, inner ℝ (gradV p.1) (p.2 - p.1) ∂π := by
    rw [pairing, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_mem.coeFn_toLp, hX₀_ae, hZ_ae] with p hg h0 hz
    dsimp only [G]
    change inner ℝ ((hgrad_mem.toLp (fun p : H × H ↦ gradV (X₀ p))) p) (Z p) =
      inner ℝ (gradV p.1) (p.2 - p.1)
    rw [hg, h0, hz]
  rw [hlaw₁, hlaw₀, hpair, hZ_norm, Real.norm_eq_abs] at hbound
  exact hbound

/-- **Optimal-coupling `W₂` Taylor bound for `C^{1,1}` interaction energy (`20.21`,
`[ambrosio2008]`).**
For any `C^{1,1}` interaction kernel `W : H → ℝ` with `L`-Lipschitz gradient `gradW`, any
`μ, ν ∈ P₂(H)` and any optimal `W₂` coupling `π` between `μ` and `ν`,
`|interactionEnergy W ν - interactionEnergy W μ - ∫ ⟨g_μ(x), y - x⟩ dπ(x, y)| ≤ 4 L · W₂(μ, ν)²`
where `g_μ(x) = ∫ (gradW (x - y) - gradW (y - x)) dμ(y)`.
This differs from `[ambrosio2008]` by proving the explicit `4 L · W₂²` bound via the coherent
Hilbert Lions lift over `L²(H × H, π; H)`. -/
@[main_result, cite ambrosio2008 "Example 10.3.2 / Interaction energy W₂ Taylor bound"
  (relation := adapted)]
theorem interaction_energy_wasserstein_taylor [CompleteSpace H] [StandardBorelSpace H]
    {W : H → ℝ} {gradW : H → H} {L : NNReal}
    (hW : ∀ u : H, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW : LipschitzWith L gradW)
    {μ ν : WassersteinTwoProbability (0 : H)} {π : Measure (H × H)}
    (hπ : IsOptimalWassersteinTwoCoupling μ ν π) :
    |interactionEnergy W ν - interactionEnergy W μ -
      ∫ p : H × H, inner ℝ
        (∫ y : H, (gradW (p.1 - y) - gradW (y - p.1))
          ∂(μ.toProbabilityMeasure : Measure H))
        (p.2 - p.1) ∂π| ≤ 4 * (L : ℝ) * dist μ ν ^ 2 := by
  obtain ⟨hP, X₀, Z, hX₀_ae, hZ_ae, hlaw₀, hlaw₁, hZ_norm⟩ :=
    exists_optimal_coupling_L2_decomp hπ
  let πP : ProbabilityMeasure (H × H) := @Measure.toProbabilityMeasure _ _ π hP
  obtain ⟨G, hG, _⟩ := (hasHilbertLionsDerivativeAt_interactionEnergy hW hgradW μ).lift
    πP X₀ hlaw₀
  have hbound := interactionEnergy_lift_error_le hW hgradW μ πP X₀ G Z hlaw₀ hG
  have hpair : pairing πP G Z =
      ∫ p : H × H, inner ℝ
        (∫ y : H, (gradW (p.1 - y) - gradW (y - p.1))
          ∂(μ.toProbabilityMeasure : Measure H))
        (p.2 - p.1) ∂π := by
    rw [pairing, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG, hX₀_ae, hZ_ae] with p hg h0 hz
    change inner ℝ (G p) (Z p) = _
    rw [hg, h0, hz]
  rw [hlaw₁, hlaw₀, hpair, hZ_norm, Real.norm_eq_abs] at hbound
  exact hbound

end OptimalCouplingTaylor

end OptimizationDynamics.WassersteinDifferentiability
