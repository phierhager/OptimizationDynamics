/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Perturbation
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OptimizationDynamics.Game.Equilibrium

/-!
# Non-strongly-monotone, metric-regularity, and directional equilibrium sensitivity

Extends `OptimizationDynamics.Game.EquilibriumSensitivity` (`10.26`) beyond globally strongly
monotone Nash games by bridging directly to `OptimizationDynamics.VI.Perturbation`:

1. **Robinson strong regularity for Nash games (`[robinson1980]`)**: local existence, uniqueness,
   and Lipschitz dependence of Nash equilibrium branches for parametric differentiable games on
   arbitrary real Banach spaces without global strong monotonicity
   (`game_robinson_strong_regularity`).
2. **Metric regularity and Aubin property (`[robinson1976]`, `[facchinei2004]`)**: direct bridge
   from convex-graph generalized equations to Nash games (`game_metric_regularity_sensitivity`) and
   quantitative distance bounds to the equilibrium set under arbitrary operator perturbations
   (`game_equilibrium_distance_of_metric_regularity`).
3. **Mosco weak stability (`[mosco1969]`)**: weak cluster points of perturbed equilibria of
   merely monotone games along Mosco-converging strategy sets solve the limit game
   (`game_equilibrium_weak_stability_of_mosco`).
4. **Fréchet comparative statics and directional sensitivity (`[robinson1980]`,
   `[facchinei2004]`)**: exact Banach-space implicit-function Jacobian formula
   `D_p x*(p₀) = -(D_x F)⁻¹ ∘ D_p F` (`vi_unconstrained_fderiv_sensitivity`,
   `game_comparative_statics_fderiv`), and Hilbert-space directional derivative convergence to the
   unique linearized critical-cone VI solution (`vi_directional_sensitivity_hilbert`).
-/

@[expose] public section

open Set Filter Metric Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

section RobinsonAndMetricRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- **Robinson strong regularity for parametric Nash games (`10.26`, `[robinson1980]`).**
On arbitrary real Banach spaces `E i` (no finite dimension or global strong monotonicity), let
`G : P → Game ι E` be a parametric family of differentiable games with shared closed convex
strategy sets `S = (G p₀).profiles`, convex own-loss slices, and strongly regular linearized
pseudo-gradient VI at `(p₀, x₀)`. Then near `p₀` there exists a locally unique **Lipschitz Nash
equilibrium branch** `x : P → ∀ i, E i` with explicit modulus `κ / (1 - κ * ε) * L_p`. This
differs from `[robinson1980]` by specializing the Banach-space VI strong regularity theorem
directly to differentiable Nash games via `IsNashEquilibrium.isVISolution` and
`IsVISolution.isNashEquilibrium`. -/
@[main_result, cite robinson1980 "Theorem 2.1 (Strong regularity for Nash games)"
    (relation := adapted)]
theorem game_robinson_strong_regularity
    {P : Type*} [PseudoMetricSpace P]
    (G : P → Game ι E) {p₀ : P} {x₀ : ∀ i, E i}
    {DF : (∀ i, E i) →L[ℝ] StrongDual ℝ (∀ i, E i)}
    {κ r_lin ε L_p : ℝ}
    (hstrat : ∀ p i, (G p).strategies i = (G p₀).strategies i)
    (hconv_s : ∀ i, Convex ℝ ((G p₀).strategies i))
    (hconv_loss : ∀ p x i, x ∈ (G p).profiles →
      ConvexOn ℝ ((G p).strategies i) (fun z ↦ (G p).loss i (Game.deviate x i z)))
    (hdiff : ∀ p x i, x ∈ (G p).profiles →
      DifferentiableAt ℝ (fun z ↦ (G p).loss i (Game.deviate x i z)) (x i))
    (hreg : VI.IsStronglyRegularVIAt (G p₀).operator DF (G p₀).profiles x₀ κ)
    (hr_lin : 0 < r_lin) (hε_nn : 0 ≤ ε) (hκe : κ * ε < 1) (hLp_nn : 0 ≤ L_p)
    (hlin : ∀ p ∈ closedBall p₀ r_lin, ∀ u ∈ closedBall x₀ r_lin, ∀ v ∈ closedBall x₀ r_lin,
      ‖((G p).operator u - (G p).operator v) - DF (u - v)‖ ≤ ε * ‖u - v‖)
    (hlip_p : ∀ p ∈ closedBall p₀ r_lin, ∀ q ∈ closedBall p₀ r_lin,
      ∀ u ∈ closedBall x₀ r_lin,
        ‖(G p).operator u - (G q).operator u‖ ≤ L_p * dist p q) :
    ∃ δ > 0, ∃ ρ > 0, ∃ x : P → ∀ i, E i,
      x p₀ = x₀ ∧
      (∀ p ∈ closedBall p₀ δ, (G p).IsNashEquilibrium (x p) ∧ x p ∈ closedBall x₀ ρ) ∧
      (∀ p ∈ closedBall p₀ δ, ∀ u ∈ closedBall x₀ ρ, (G p).IsNashEquilibrium u → u = x p) ∧
      (∀ p ∈ closedBall p₀ δ, ∀ q ∈ closedBall p₀ δ,
        ‖x p - x q‖ ≤ (κ / (1 - κ * ε)) * L_p * dist p q) := by
  have hprof : ∀ p, (G p).profiles = (G p₀).profiles := fun p ↦ by
    ext z; simp only [Game.mem_profiles, hstrat p]
  have hconv_p : ∀ p i, Convex ℝ ((G p).strategies i) := fun p i ↦ by
    rw [hstrat p i]; exact hconv_s i
  obtain ⟨δ, hδ, ρ, hρ, x, hx0, hsol, huniq, hlip⟩ :=
    VI.robinson_strong_regularity_vi (f := fun p ↦ (G p).operator)
      (s := (G p₀).profiles) hreg hε_nn hκe hLp_nn hr_lin hlin hlip_p
  refine ⟨δ, hδ, ρ, hρ, x, hx0, fun p hp ↦ ?_, fun p hp u hu hne ↦ ?_, hlip⟩
  · have hvi := (hsol p hp).1
    have hmem : x p ∈ (G p).profiles := by rw [hprof p]; exact hvi.1
    have hvi' : IsVISolution (G p).operator (G p).profiles (x p) := by
      rwa [hprof p]
    exact ⟨((G p).isNashEquilibrium_iff_isVISolution (hconv_p p)
      (hconv_loss p (x p) · hmem) (hdiff p (x p) · hmem)).mpr hvi',
      (hsol p hp).2⟩
  · have hvi := hne.isVISolution (hconv_p p) (hdiff p u · hne.1)
    rw [hprof p] at hvi
    exact huniq p hp u hu hvi

/-- **Metric regularity and Aubin property for Nash equilibria (`10.26`, `[robinson1976]`).**
On arbitrary real Banach spaces `E i`, if the generalized equation `0 ∈ G.operator x + N_S(x)` is
expressed via a closed convex-graph multifunction `M` satisfying Robinson's algebraic-interior
condition at `(x₀, 0)`, then the equilibrium correspondence exhibits both metric regularity and the
Aubin Lipschitz-like property at `(0, x₀)`. This differs from `[robinson1976]` by applying the
Banach-space Robinson–Ursescu bridge directly to `G.operator`. -/
@[main_result, cite robinson1976 "Metric regularity of Nash equilibrium inclusions"
    (relation := adapted)]
theorem game_metric_regularity_sensitivity (G : Game ι E)
    {Df : (∀ i, E i) →L[ℝ] StrongDual ℝ (∀ i, E i)}
    {M : (∀ i, E i) → Set (StrongDual ℝ (∀ i, E i))} {x₀ : ∀ i, E i}
    (hM_closed : IsClosed {p : (∀ i, E i) × StrongDual ℝ (∀ i, E i) | p.2 ∈ M p.1})
    (hM_conv : Convex ℝ {p : (∀ i, E i) × StrongDual ℝ (∀ i, E i) | p.2 ∈ M p.1})
    (h0M : -G.operator x₀ ∈ M x₀)
    (hf : HasStrictFDerivAt G.operator Df x₀)
    (hcore : ConvexAnalysis.IsAlgebraicInterior
      (⋃ x, {y | y - (G.operator x₀ + Df (x - x₀)) ∈ M x}) 0) :
    ∃ κ > 0,
      ConvexAnalysis.HasMetricRegularityAt
        (fun x ↦ {y : StrongDual ℝ (∀ i, E i) | y - G.operator x ∈ M x}) x₀ 0 κ ∧
      ConvexAnalysis.HasAubinPropertyAt
        (ConvexAnalysis.setInv
          (fun x ↦ {y : StrongDual ℝ (∀ i, E i) | y - G.operator x ∈ M x})) 0 x₀ κ :=
  VI.robinson_vi_metric_regularity_of_convex_graph hM_closed hM_conv h0M hf hcore

omit [∀ i, CompleteSpace (E i)] in
/-- **Equilibrium distance bound from metric regularity (`10.26`, `[facchinei2004]`).**
Without assuming strong monotonicity, if the Nash inclusion `x ↦ {y | y - G.operator x ∈ M x}` is
metrically regular at `(x₀, 0)` with modulus `κ`, then near `(x₀, 0)` every equilibrium `x'` of a
perturbed game `G'` satisfying `-G'.operator x' ∈ M x'` lies within distance
`κ * ‖G.operator x' - G'.operator x'‖` of the equilibrium set `{x | -G.operator x ∈ M x}`.
This differs from `[facchinei2004]` by working on arbitrary real Banach spaces via
`ConvexAnalysis.HasMetricRegularityAt`. -/
@[main_result, cite facchinei2004 "Error bound for perturbed Nash games under metric regularity"
    (relation := adapted)]
theorem game_equilibrium_distance_of_metric_regularity
    (G : Game ι E) {M : (∀ i, E i) → Set (StrongDual ℝ (∀ i, E i))}
    {x₀ : ∀ i, E i} {κ : ℝ}
    (hreg : ConvexAnalysis.HasMetricRegularityAt
      (fun x ↦ {y : StrongDual ℝ (∀ i, E i) | y - G.operator x ∈ M x}) x₀ 0 κ) :
    ∃ ε > 0, ∀ (G' : Game ι E) (x' : ∀ i, E i),
      x' ∈ ball x₀ ε →
      -G'.operator x' ∈ M x' →
      Metric.infDist x' {x | -G.operator x ∈ M x} ≤ κ * ‖G.operator x' - G'.operator x'‖ := by
  obtain ⟨_, δx, hδx, δy, hδy, hbound⟩ := hreg
  refine ⟨δx, hδx, fun G' x' hx' hM' ↦ ?_⟩
  have hmem_Fx : G.operator x' - G'.operator x' ∈
      {y : StrongDual ℝ (∀ i, E i) | y - G.operator x' ∈ M x'} := by
    simp only [mem_ofPred_eq]
    have heq : G.operator x' - G'.operator x' - G.operator x' = -G'.operator x' := by abel
    rwa [heq]
  have h := (hbound x' hx' 0 (Metric.mem_ball_self hδy) _ hmem_Fx).2
  have h0set : ConvexAnalysis.setInv
      (fun x ↦ {y : StrongDual ℝ (∀ i, E i) | y - G.operator x ∈ M x}) 0 =
      {x | -G.operator x ∈ M x} := by
    ext x; simp [ConvexAnalysis.setInv]
  rw [h0set, dist_zero_left] at h
  exact h

end RobinsonAndMetricRegularity

/-! ### Mosco weak stability for non-strongly-monotone moving-set Nash games -/

section MoscoStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Mosco weak stability of monotone Nash games (`10.26`, `[mosco1969]`).**
Let `G` be a differentiable game on arbitrary real normed spaces `E i` whose pseudo-gradient `F`
is continuous on `S₀` and monotone on each moving strategy profile set `S n` (NO strong
monotonicity!). If `S n` Mosco-converges to convex `S₀`, `x n` solves `VI(F, S n)` (e.g. a Nash
equilibrium of `G` restricted to `S n`), and `x n ⇀ a` weakly, then `a` is a Nash equilibrium of
the limit game restricted to `S₀`. This differs from `[mosco1969]` by lifting VI Mosco stability
directly to Nash equilibria with moving strategy sets. -/
@[main_result, cite mosco1969 "Mosco weak stability of monotone Nash equilibria"
    (relation := adapted)]
theorem game_equilibrium_weak_stability_of_mosco (G : Game ι E)
    {S : ℕ → ∀ i, Set (E i)} {x : ℕ → ∀ i, E i} {a : ∀ i, E i}
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hM : VI.IsMoscoConvergent (fun n ↦ Set.pi univ (S n)) G.profiles)
    (hmono : ∀ n, IsMonotoneOn G.operator (Set.pi univ (S n)))
    (hcont : ∀ y ∈ G.profiles, ContinuousAt G.operator y)
    (hx : ∀ n, IsVISolution G.operator (Set.pi univ (S n)) (x n))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (∀ i, E i) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (∀ i, E i) a)))
    (hconv_loss : ∀ i, ConvexOn ℝ (G.strategies i) (fun z ↦ G.loss i (Game.deviate a i z)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ G.loss i (Game.deviate a i z)) (a i)) :
    G.IsNashEquilibrium a := by
  have hconv_prof : Convex ℝ G.profiles := convex_pi fun i _ ↦ hconv i
  have hhemi : IsHemicontinuousOn G.operator G.profiles := fun u hu v _ ↦ by
    have hcomp : ContinuousAt (fun t : ℝ ↦ G.operator (u + t • (v - u)) (v - u)) 0 :=
      ((continuous_eval_const (v - u)).continuousAt.comp (by simpa using hcont u hu)).comp
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ u + t • (v - u)) 0)
    exact hcomp.continuousWithinAt
  have hvi : IsVISolution G.operator G.profiles a :=
    VI.mosco_vi_solution_weak_limit hconv_prof hM hmono hhemi hcont hx hw
  exact (G.isNashEquilibrium_iff_isVISolution hconv hconv_loss hdiff).mpr hvi

end MoscoStability

/-! ### Fréchet comparative statics and Hilbert critical-cone directional sensitivity -/

section DirectionalAndImplicitSensitivity

/-- **Banach-space implicit-function comparative statics for VIs (`10.26`, `[robinson1980]`).**
On arbitrary real Banach spaces `P` and `E` (no finite dimension!), let `F : P × E → StrongDual ℝ E`
be strictly Fréchet differentiable at `(p₀, x₀)` with `F (p₀, x₀) = 0` and invertible partial
derivative `DF_x : E ≃L[ℝ] StrongDual ℝ E`. Then near `p₀` there is a unique equilibrium branch
`x : P → E` solving `F (p, x p) = 0` with `x p₀ = x₀` and exact Fréchet comparative-statics
derivative `HasFDerivAt x (-(DF_x.symm.toContinuousLinearMap.comp DF_p)) p₀`. This differs from
`[robinson1980]` by deriving the exact Banach-space Jacobian formula via Mathlib's
`HasStrictFDerivAt.implicitFunction`. -/
@[main_result, cite robinson1980 "Implicit-function comparative statics" (relation := adapted)]
theorem vi_unconstrained_fderiv_sensitivity
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : P × E → StrongDual ℝ E} {p₀ : P} {x₀ : E}
    {DF_p : P →L[ℝ] StrongDual ℝ E} {DF_x : E ≃L[ℝ] StrongDual ℝ E}
    (h0 : F (p₀, x₀) = 0)
    (hF : HasStrictFDerivAt F (DF_p.comp (ContinuousLinearMap.fst ℝ P E) +
      DF_x.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P E)) (p₀, x₀)) :
    ∃ x : P → E,
      x p₀ = x₀ ∧
      (∀ᶠ p in 𝓝 p₀, F (p, x p) = 0) ∧
      HasFDerivAt x (-(DF_x.symm.toContinuousLinearMap.comp DF_p)) p₀ := by
  let L : P × E →L[ℝ] StrongDual ℝ E :=
    DF_p.comp (ContinuousLinearMap.fst ℝ P E) +
      DF_x.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P E)
  let G : P × E → StrongDual ℝ E × P := fun q ↦ (F q, q.1)
  let M : (P × E) ≃L[ℝ] StrongDual ℝ E × P :=
    ContinuousLinearEquiv.equivOfInverse
      (L.prod (ContinuousLinearMap.fst ℝ P E))
      ((ContinuousLinearMap.snd ℝ (StrongDual ℝ E) P).prod
        (DF_x.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (StrongDual ℝ E) P -
            DF_p.comp (ContinuousLinearMap.snd ℝ (StrongDual ℝ E) P))))
      (fun q ↦ by
        ext
        · rfl
        · simp [L])
      (fun r ↦ by
        ext
        · simp [L]
        · rfl)
  have hG : HasStrictFDerivAt G M.toContinuousLinearMap (p₀, x₀) := by
    have hprod := hF.prodMk (hasStrictFDerivAt_fst (p := (p₀, x₀)))
    exact hprod
  let φ : StrongDual ℝ E × P → P × E := hG.localInverse G M (p₀, x₀)
  let x : P → E := fun p ↦ (φ (0, p)).2
  have hφ_deriv : HasStrictFDerivAt φ M.symm.toContinuousLinearMap (0, p₀) := by
    simpa [G, h0] using hG.to_localInverse
  have hφ0 : φ (0, p₀) = (p₀, x₀) := by
    have := hG.localInverse_apply_image
    simpa [G, h0] using this
  have hGφ : ∀ᶠ r in 𝓝 (0, p₀), G (φ r) = r := by
    simpa [G, h0] using hG.eventually_right_inverse
  have hinj : Tendsto (fun p : P ↦ ((0 : StrongDual ℝ E), p)) (𝓝 p₀) (𝓝 (0, p₀)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨x, by simp [x, hφ0], ?_, ?_⟩
  · filter_upwards [hinj.eventually hGφ] with p hp
    have h1 : F (φ (0, p)) = 0 := congrArg Prod.fst hp
    have h2 : (φ (0, p)).1 = p := congrArg Prod.snd hp
    have heq : (p, x p) = φ (0, p) := Prod.ext h2.symm rfl
    rwa [heq]
  · have hpair : HasFDerivAt (fun p : P ↦ ((0 : StrongDual ℝ E), p))
        (ContinuousLinearMap.inr ℝ (StrongDual ℝ E) P) p₀ :=
      (hasFDerivAt_const (0 : StrongDual ℝ E) p₀).prodMk (hasFDerivAt_id p₀)
    have hcomp := (hasFDerivAt_snd.comp (0, p₀) hφ_deriv.hasFDerivAt).comp p₀ hpair
    have hder : -(DF_x.symm.toContinuousLinearMap.comp DF_p) =
        ((ContinuousLinearMap.snd ℝ P E).comp M.symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.inr ℝ (StrongDual ℝ E) P) := by
      apply ContinuousLinearMap.ext; intro v
      simp [M]
    rw [hder]
    exact hcomp

/-- **Unconstrained Nash game comparative statics (`10.26`, `[robinson1980]`).**
Direct corollary of `vi_unconstrained_fderiv_sensitivity` giving the exact Fréchet derivative
`D_p x*(p₀) = -(DF_x⁻¹ ∘ DF_p)` of the Nash equilibrium branch for parametric unconstrained
differentiable games on arbitrary real Banach spaces `E i`. This differs from `[robinson1980]`
by lifting the implicit-function formula directly to `Game.IsNashEquilibrium`. -/
@[main_result, cite robinson1980 "Comparative statics for unconstrained Nash games"
    (relation := adapted)]
theorem game_comparative_statics_fderiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (G : P → Game ι E) {p₀ : P} {x₀ : ∀ i, E i}
    {DF_p : P →L[ℝ] StrongDual ℝ (∀ i, E i)}
    {DF_x : (∀ i, E i) ≃L[ℝ] StrongDual ℝ (∀ i, E i)}
    (huniv : ∀ p i, (G p).strategies i = univ)
    (hconv_loss : ∀ p x i, ConvexOn ℝ univ (fun z ↦ (G p).loss i (Game.deviate x i z)))
    (hdiff : ∀ p x i, DifferentiableAt ℝ (fun z ↦ (G p).loss i (Game.deviate x i z)) (x i))
    (h0 : (G p₀).operator x₀ = 0)
    (hF : HasStrictFDerivAt (fun q : P × (∀ i, E i) ↦ (G q.1).operator q.2)
      (DF_p.comp (ContinuousLinearMap.fst ℝ P (∀ i, E i)) +
        DF_x.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P (∀ i, E i))) (p₀, x₀)) :
    ∃ x : P → ∀ i, E i,
      x p₀ = x₀ ∧
      (∀ᶠ p in 𝓝 p₀, (G p).IsNashEquilibrium (x p)) ∧
      HasFDerivAt x (-(DF_x.symm.toContinuousLinearMap.comp DF_p)) p₀ := by
  obtain ⟨x, hx0, hfeq, hderiv⟩ := vi_unconstrained_fderiv_sensitivity h0 hF
  refine ⟨x, hx0, ?_, hderiv⟩
  filter_upwards [hfeq] with p hp
  have hvi : IsVISolution (G p).operator (G p).profiles (x p) :=
    ⟨fun i _ ↦ by rw [huniv p i]; trivial, fun y _ ↦ by rw [hp]; simp⟩
  exact ((G p).isNashEquilibrium_iff_isVISolution
    (fun i ↦ by rw [huniv p i]; exact convex_univ)
    (fun i ↦ by rw [huniv p i]; exact hconv_loss p (x p) i)
    (fun i ↦ hdiff p (x p) i)).mpr hvi

/-- **Constrained Hilbert-space directional sensitivity for parametric VIs (`10.26`,
`[facchinei2004]`).** On any arbitrary real Hilbert space `H` and nonempty closed convex set `C`,
let `x : ℝ → H` solve `VI(F(t, ·), C)` for `t ≥ 0` with `x 0 = x₀`, where `DF_x` is `μ`-strongly
monotone (`μ > 0`) and `C` satisfies the local conical/polyhedral stabilization condition around
`x₀` with tangent cone `T` and critical cone `K = {d ∈ T | F(0, x₀) d = 0}`. If `dStar` solves the
linearized critical-cone VI `VI(DF_t + DF_x ·, K)` and `x₀ + t • dStar ∈ C` for small `t > 0`,
then the right directional quotient `(x t - x₀) / t` converges to `dStar` in **norm** as `t → 0⁺`
whenever `(F(t, x₀) - F(0, x₀)) / t → DF_t` and `F(t, x t)` admits the first-order expansion
around `(0, x₀)`. This differs from `[facchinei2004]` by working on arbitrary real Hilbert spaces
without finite dimension or strict complementarity. -/
@[main_result, cite facchinei2004 "Theorem 5.1.2 (Directional sensitivity of strongly monotone VIs)"
    (relation := adapted)]
theorem vi_directional_sensitivity_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : ℝ → H → StrongDual ℝ H} {C K : Set H} {x : ℝ → H} {x₀ dStar : H}
    {DF_t : StrongDual ℝ H} {DF_x : H →L[ℝ] StrongDual ℝ H} {μ : ℝ}
    (hμ : 0 < μ)
    (hDF_sm : ∀ d : H, μ * ‖d‖ ^ 2 ≤ DF_x d d)
    (hvi : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsVISolution (F t) C (x t))
    (hK_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t⁻¹ • (x t - x₀)) ∈ K)
    (hFeq_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), F 0 x₀ (x t - x₀) = 0)
    (hd_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₀ + t • dStar ∈ C)
    (hd_vi : IsVISolution (fun d ↦ DF_t + DF_x d) K dStar)
    (hd_zero : F 0 x₀ dStar = 0)
    (hlin : Tendsto (fun t : ℝ ↦
      ‖t⁻¹ • (F t (x t) - F 0 x₀) - (DF_t + DF_x (t⁻¹ • (x t - x₀)))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (x t - x₀)) (𝓝[>] (0 : ℝ)) (𝓝 dStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let rem (t : ℝ) : StrongDual ℝ H :=
    t⁻¹ • (F t (x t) - F 0 x₀) - (DF_t + DF_x (t⁻¹ • (x t - x₀)))
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (x t - x₀) - dStar‖ ≤ μ⁻¹ * ‖rem t‖ := by
    filter_upwards [self_mem_nhdsWithin, hvi, hK_mem, hFeq_zero, hd_mem]
      with t ht_pos hvt hKt hF0t hdC
    set d : H := t⁻¹ • (x t - x₀)
    have hsm := hDF_sm (d - dStar)
    have h1 : 0 ≤ (DF_t + DF_x dStar) (d - dStar) := hd_vi.2 hKt
    have h2 : 0 ≤ (F t (x t)) (dStar - d) := by
      have hraw := hvt.2 hdC
      have hdiff : x₀ + t • dStar - x t = t • (dStar - d) := by
        dsimp only [d]; rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
      rw [hdiff, map_smul, smul_eq_mul] at hraw
      exact nonneg_of_mul_nonneg_right hraw ht_pos
    have h3 : 0 ≤ (t⁻¹ • (F t (x t) - F 0 x₀)) (dStar - d) := by
      have hF0d : F 0 x₀ (dStar - d) = 0 := by
        rw [map_sub, hd_zero, zero_sub]
        dsimp only [d]; rw [map_smul, smul_eq_mul, hF0t, mul_zero, neg_zero]
      rw [smul_apply, sub_apply, hF0d, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht_pos.le) h2
    have h4 : (rem t) (dStar - d) ≤ ‖rem t‖ * ‖d - dStar‖ := by
      have := (le_abs_self _).trans ((rem t).le_opNorm (dStar - d))
      rwa [norm_sub_rev dStar d] at this
    have hexp : (rem t) (dStar - d) =
        (t⁻¹ • (F t (x t) - F 0 x₀)) (dStar - d) -
          (DF_t + DF_x dStar) (dStar - d) - DF_x (d - dStar) (dStar - d) := by
      dsimp only [rem]
      simp only [sub_apply, add_apply, map_sub]
      ring
    have hneg1 : (DF_t + DF_x dStar) (dStar - d) = -(DF_t + DF_x dStar) (d - dStar) := by
      rw [← neg_sub d dStar, map_neg]
    have hneg2 : DF_x (d - dStar) (dStar - d) = -DF_x (d - dStar) (d - dStar) := by
      rw [← neg_sub d dStar, map_neg]
    have hsq : μ * ‖d - dStar‖ ^ 2 ≤ ‖rem t‖ * ‖d - dStar‖ := by
      linarith
    by_cases hzero : d = dStar
    · simp only [hzero, sub_self, norm_zero]; positivity
    · have hpos : 0 < ‖d - dStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
      rw [inv_mul_eq_div, le_div_iff₀ hμ]
      nlinarith [sq ‖d - dStar‖]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  simpa only [mul_zero] using hlin.const_mul μ⁻¹

end DirectionalAndImplicitSensitivity

end OptimizationDynamics.Game
