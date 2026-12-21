/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.MetricRegularityCoderivative
public import OptimizationDynamics.Prox.MoscoEpiConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance

/-! # Parametric Optimization and Equilibrium Sensitivity (`2.18`)

Formalizes quantitative stability and sensitivity theorems for parametric optimization and
parametric generalized equations ([bonnans2000], [robinson1980]), reusing
`HasMetricRegularityAt`, `HasAubinPropertyAt`, `lyusternik_graves_metric_regularity`, and
`MoscoConverges`:
- `parametric_value_and_argmin_stability`: continuity of the optimal value function and
  subsequential Mosco stability of approximate minimizers along parameter sequences in reflexive
  real Banach spaces.
- `danskin_directional_value_sensitivity`: exact right directional derivative (Danskin–envelope
  formula) of `v(p) = ⨅ x ∈ K, f x p` over arbitrary compact spaces `K` and real normed parameter
  spaces `P`.
- `parametric_argmin_holder_half_stability`: sharp `O(√(dist p p₀))` Hölder-`1/2` argmin stability
  under quadratic growth and local Lipschitz dependence in `p` on arbitrary real normed spaces.
- `parametric_argmin_lipschitz_strongly_convex`: sharp `(L_p / μ)`-Lipschitz argmin stability
  under strong convexity and Lipschitz gradient dependence in `p` on arbitrary real inner product
  spaces.
- `parametric_ge_aubin_lipschitz_sensitivity`: quantitative Aubin/Lipschitz sensitivity bound
  `infDist x₁ (S p₂) ≤ (κ * L_p / (1 - κ * L_x)) * dist p₁ p₂` for parametric generalized equations
  `0 ∈ G x + g x p` via `lyusternik_graves_metric_regularity`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.ConvexAnalysis

section ValueAndArgmin

/-- **Parametric optimization value and weak argmin stability under Mosco convergence**
([bonnans2000]).
On any reflexive real Banach space `E`, if a parameter sequence `pₙ → p₀` induces Mosco
convergence `f (·, pₙ) →M f (·, p₀)` and `(xₙ)` is a norm-bounded sequence of `εₙ`-minimizers
(`εₙ → 0`), then every weak cluster point `x₀` is a global minimizer at `p₀` and optimal values
converge along the subsequence. -/
@[main_result, cite bonnans2000
  "Section 4.2, Value continuity and argmin stability under variational convergence"]
theorem parametric_value_and_argmin_stability
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsReflexive ℝ E]
    {f : P → E → EReal} {p : ℕ → P} {p₀ : P}
    (hM : MoscoConverges (fun n ↦ f (p n)) (f p₀))
    {x : ℕ → E} {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n z, f (p n) (x n) ≤ f (p n) z + (ε n : EReal)) :
    (∃ (φ : ℕ → ℕ) (x₀ : E), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E x₀)) ∧
      (∀ z, f p₀ x₀ ≤ f p₀ z) ∧
      Tendsto (fun k ↦ f (p (φ k)) (x (φ k))) atTop (𝓝 (f p₀ x₀))) := by
  obtain ⟨⟨φ, x₀, hφ, hlim⟩, hall⟩ :=
    mosco_argmin_weak_stability_reflexive hM hR hε_lim hmin
  obtain ⟨hopt, hval⟩ := hall φ x₀ hφ hlim
  exact ⟨φ, x₀, hφ, hlim, hopt, hval⟩

end ValueAndArgmin

section Danskin

/-- **Danskin directional derivative (envelope theorem) for parametric minimization**
([bonnans2000]).
Let `K` be a nonempty compact topological space and `P` a real normed space. For a jointly
continuous objective `f : K → P → ℝ` whose partial Fréchet derivative `D_p f x p` exists near `p₀`
and is jointly continuous in `(x, p)` on `K × ball p₀ δ`, the optimal value function
`v(p) := ⨅ x : K, f x p` has exact right directional derivative at `p₀` in every direction `d : P`:
`Tendsto (fun t ↦ (v (p₀ + t • d) - v p₀) / t) (𝓝[>] 0) (𝓝 (sInf ((fun x ↦ Df x p₀ d) '' S₀)))`,
where `S₀ := {x : K | f x p₀ = v p₀}` is the nonempty compact argmin set at `p₀`. -/
@[main_result, cite bonnans2000
  "Theorem 4.13, Danskin directional derivative of the optimal value function"]
theorem danskin_directional_value_sensitivity
    {K P : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : K → P → ℝ} {Df : K → P → StrongDual ℝ P} {p₀ d : P}
    (hf_cont : Continuous (fun z : K × P ↦ f z.1 z.2))
    (hDf_cont : Continuous (fun z : K × P ↦ Df z.1 z.2))
    (hδ : ∃ δ > 0, ∀ x : K, ∀ p ∈ ball p₀ δ, HasFDerivAt (f x) (Df x p) p) :
    let v : P → ℝ := fun p ↦ ⨅ x : K, f x p
    let S₀ : Set K := {x : K | f x p₀ = v p₀}
    S₀.Nonempty ∧
    Tendsto (fun t : ℝ ↦ (v (p₀ + t • d) - v p₀) / t) (𝓝[>] 0)
      (𝓝 (sInf ((fun x ↦ Df x p₀ d) '' S₀))) := by
  intro v S₀
  obtain ⟨δ, hδ_pos, hderiv⟩ := hδ
  have hf_p : ∀ p : P, Continuous (fun x : K ↦ f x p) := fun p ↦
    hf_cont.comp (continuous_id.prodMk continuous_const)
  have hbd_all : ∀ p : P, BddBelow (range fun y : K ↦ f y p) := fun p ↦ by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hf_p p).continuousOn
    exact ⟨f x p, by rintro _ ⟨y, rfl⟩; exact hx (mem_univ y)⟩
  have hS₀_att : ∀ p : P, ∃ x : K, f x p = v p := fun p ↦ by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hf_p p).continuousOn
    have hle : ∀ y : K, f x p ≤ f y p := fun y ↦ hx (mem_univ y)
    exact ⟨x, le_antisymm (le_ciInf hle) (ciInf_le (hbd_all p) x)⟩
  have hS₀_ne : S₀.Nonempty := hS₀_att p₀
  have hS₀_cl : IsClosed S₀ := isClosed_eq (hf_p p₀) continuous_const
  have hDf_c : Continuous (fun x : K ↦ Df x p₀ d) :=
    (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp
      (hDf_cont.comp (continuous_id.prodMk continuous_const))
  have hinf_att : ∃ x₀ ∈ S₀, ∀ x ∈ S₀, Df x₀ p₀ d ≤ Df x p₀ d := by
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS₀_cl.isCompact.exists_isMinOn hS₀_ne hDf_c.continuousOn
    exact ⟨x₀, hx₀S, fun x hx ↦ hx₀min hx⟩
  obtain ⟨x₀, hx₀S, hx₀min⟩ := hinf_att
  let g_val : ℝ := sInf ((fun x ↦ Df x p₀ d) '' S₀)
  have hg_eq : g_val = Df x₀ p₀ d := by
    have hbd : BddBelow ((fun x : K ↦ Df x p₀ d) '' S₀) :=
      ⟨Df x₀ p₀ d, by rintro _ ⟨x, hx, rfl⟩; exact hx₀min x hx⟩
    exact le_antisymm (csInf_le hbd ⟨x₀, hx₀S, rfl⟩)
      (le_csInf (hS₀_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀min x hx))
  refine ⟨hS₀_ne, ?_⟩
  have h_mvt : ∀ (x : K) (t : ℝ), 0 < t → t * ‖d‖ < δ →
      ∃ s ∈ Icc (0 : ℝ) t, f x (p₀ + t • d) - f x p₀ = t * Df x (p₀ + s • d) d := by
    intro x t ht htd
    have h_line : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt (fun τ : ℝ ↦ f x (p₀ + τ • d)) (Df x (p₀ + s • d) d) s := fun s hs ↦ by
      have hp_b : p₀ + s • d ∈ ball p₀ δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)).trans_lt htd
      have hcomp := (hderiv x _ hp_b).comp_hasDerivAt s
        ((hasDerivAt_const s p₀).add ((hasDerivAt_id s).smul_const d))
      exact by simpa [Function.comp_def] using hcomp
    have hc : ContinuousOn (fun τ : ℝ ↦ f x (p₀ + τ • d)) (Icc 0 t) :=
      fun s hs ↦ (h_line s hs).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivAt (fun τ : ℝ ↦ f x (p₀ + τ • d)) (Df x (p₀ + s • d) d) s :=
      fun s hs ↦ h_line s (Ioo_subset_Icc_self hs)
    obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ f x (p₀ + τ • d))
      (fun τ ↦ Df x (p₀ + τ • d) d) ht hc hd
    refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
    simp only [zero_smul, add_zero, sub_zero] at hms
    have := (eq_div_iff ht.ne').mp hms
    simpa [mul_comm] using this.symm
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let t₀ : ℝ := δ / (2 * (‖d‖ + 1))
  have ht₀ : 0 < t₀ := by positivity
  let ψ : K × ℝ → ℝ := fun z ↦ Df z.1 (p₀ + z.2 • d) d
  have hψ_cont : Continuous ψ :=
    (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp
      (hDf_cont.comp (continuous_fst.prodMk
        (continuous_const.add (continuous_snd.smul continuous_const))))
  -- Uniform continuity at `s = 0` via the generalized tube lemma (no metric needed on `K`).
  have h_unif_s : ∃ η₁ > 0, η₁ ≤ t₀ ∧
      ∀ x : K, ∀ s ∈ Icc (0 : ℝ) η₁, |Df x (p₀ + s • d) d - Df x p₀ d| ≤ ε / 2 := by
    let W : Set (K × ℝ) := {z : K × ℝ | |ψ z - ψ (z.1, 0)| < ε / 2}
    have hW_open : IsOpen W := isOpen_lt
      ((hψ_cont.sub (hψ_cont.comp (continuous_fst.prodMk continuous_const))).abs) continuous_const
    have hW_sub : (univ : Set K) ×ˢ ({0} : Set ℝ) ⊆ W := by
      rintro ⟨x, s⟩ ⟨_, rfl⟩; simp [W, half_pos hε]
    obtain ⟨U', V', _, hV'_open, hU'_sub, hV'_sub, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hW_sub
    obtain ⟨γ, hγ, hγb⟩ := Metric.isOpen_iff.mp hV'_open 0 (hV'_sub rfl)
    refine ⟨min t₀ (γ / 2), lt_min ht₀ (half_pos hγ), min_le_left _ _, fun x s hs ↦ ?_⟩
    have hs_b : s ∈ ball (0 : ℝ) γ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (half_lt_self hγ)
    have hmemW : (x, s) ∈ W := hUV ⟨hU'_sub (mem_univ x), hγb hs_b⟩
    have hlt : |Df x (p₀ + s • d) d - Df x p₀ d| < ε / 2 := by simpa [W, ψ] using hmemW
    exact hlt.le
  obtain ⟨η₁, hη₁, hη₁_t₀, h_diff_s⟩ := h_unif_s
  let U : Set K := {x : K | Df x₀ p₀ d - ε / 2 < Df x p₀ d}
  have hU_open : IsOpen U := isOpen_lt continuous_const hDf_c
  have hS₀_sub : S₀ ⊆ U := fun x hx ↦ by
    change Df x₀ p₀ d - ε / 2 < Df x p₀ d
    linarith [hx₀min x hx]
  have h_gap : ∃ γ > 0, ∀ x : K, f x p₀ < v p₀ + γ → x ∈ U := by
    by_cases hUc : Uᶜ.Nonempty
    · obtain ⟨x_bad, hx_bad_mem, hx_bad_min⟩ :=
        hU_open.isClosed_compl.isCompact.exists_isMinOn hUc (hf_p p₀).continuousOn
      have hgt : v p₀ < f x_bad p₀ := by
        have hge : v p₀ ≤ f x_bad p₀ := ciInf_le (hbd_all p₀) x_bad
        have hne : f x_bad p₀ ≠ v p₀ := fun heq ↦ hx_bad_mem (hS₀_sub heq)
        exact lt_of_le_of_ne hge hne.symm
      refine ⟨f x_bad p₀ - v p₀, sub_pos.mpr hgt, fun x hx ↦ ?_⟩
      by_contra hnot
      have hmin_le : f x_bad p₀ ≤ f x p₀ := hx_bad_min (mem_compl hnot)
      linarith
    · exact ⟨1, zero_lt_one, fun x _ ↦ by by_contra hnot; exact hUc ⟨x, hnot⟩⟩
  obtain ⟨γ, hγ, hγ_sub⟩ := h_gap
  -- Uniform continuity of `f` at `t = 0` via the generalized tube lemma.
  have h_unif_f : ∃ η₂ > 0, η₂ ≤ η₁ ∧
      ∀ x : K, ∀ t ∈ Icc (0 : ℝ) η₂, |f x (p₀ + t • d) - f x p₀| < γ / 2 := by
    let φ : K × ℝ → ℝ := fun z ↦ f z.1 (p₀ + z.2 • d)
    have hφ_c : Continuous φ :=
      hf_cont.comp (continuous_fst.prodMk
        (continuous_const.add (continuous_snd.smul continuous_const)))
    let W : Set (K × ℝ) := {z : K × ℝ | |φ z - φ (z.1, 0)| < γ / 2}
    have hW_open : IsOpen W := isOpen_lt
      ((hφ_c.sub (hφ_c.comp (continuous_fst.prodMk continuous_const))).abs) continuous_const
    have hW_sub : (univ : Set K) ×ˢ ({0} : Set ℝ) ⊆ W := by
      rintro ⟨x, t⟩ ⟨_, rfl⟩; simp [W, half_pos hγ]
    obtain ⟨U', V', _, hV'_open, hU'_sub, hV'_sub, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hW_sub
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp hV'_open 0 (hV'_sub rfl)
    refine ⟨min η₁ (r / 2), lt_min hη₁ (half_pos hr), min_le_left _ _, fun x t ht ↦ ?_⟩
    have ht_b : t ∈ ball (0 : ℝ) r := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hr)
    have hmemW : (x, t) ∈ W := hUV ⟨hU'_sub (mem_univ x), hrb ht_b⟩
    simpa [W, φ] using hmemW
  obtain ⟨η₂, hη₂, hη₂_η₁, h_diff_f⟩ := h_unif_f
  refine ⟨η₂, hη₂, fun t ht_pos ht_dist ↦ ?_⟩
  have ht_pos' : 0 < t := ht_pos
  have ht_lt : t < η₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos'] at ht_dist; exact ht_dist
  have htd : t * ‖d‖ < δ := by
    have : t < t₀ := ht_lt.trans_le (hη₂_η₁.trans hη₁_t₀)
    calc t * ‖d‖ ≤ t * (‖d‖ + 1) := by nlinarith
      _ < t₀ * (‖d‖ + 1) := mul_lt_mul_of_pos_right this (by positivity)
      _ = δ / 2 := by dsimp only [t₀]; field_simp
      _ < δ := by linarith
  -- Upper bound using `x₀`.
  have h_upper : (v (p₀ + t • d) - v p₀) / t ≤ g_val + ε / 2 := by
    have hv_le : v (p₀ + t • d) ≤ f x₀ (p₀ + t • d) := ciInf_le (hbd_all (p₀ + t • d)) x₀
    obtain ⟨s, hs, hms⟩ := h_mvt x₀ t ht_pos' htd
    have hs_η₁ : s ∈ Icc (0 : ℝ) η₁ := ⟨hs.1, hs.2.trans (ht_lt.le.trans hη₂_η₁)⟩
    have hds := (abs_le.mp (h_diff_s x₀ s hs_η₁)).2
    have h1 : (v (p₀ + t • d) - v p₀) / t ≤ Df x₀ (p₀ + s • d) d := by
      rw [div_le_iff₀ ht_pos', ← hx₀S]
      linarith
    rw [hg_eq]; linarith
  -- Lower bound using an exact minimizer `x_t` at `p₀ + t • d`.
  have h_lower : g_val - ε < (v (p₀ + t • d) - v p₀) / t := by
    obtain ⟨xt, hxt⟩ := hS₀_att (p₀ + t • d)
    have h_fxt_lt : f xt p₀ < v p₀ + γ := by
      have h1 : f xt (p₀ + t • d) ≤ f x₀ (p₀ + t • d) := by
        rw [hxt]
        exact ciInf_le (hbd_all (p₀ + t • d)) x₀
      have h2 := (abs_lt.mp (h_diff_f xt t ⟨ht_pos'.le, ht_lt.le⟩)).1
      have h3 := (abs_lt.mp (h_diff_f x₀ t ⟨ht_pos'.le, ht_lt.le⟩)).2
      rw [← hx₀S]; linarith
    have hxt_U : Df x₀ p₀ d - ε / 2 < Df xt p₀ d := hγ_sub xt h_fxt_lt
    obtain ⟨s, hs, hms⟩ := h_mvt xt t ht_pos' htd
    have hs_η₁ : s ∈ Icc (0 : ℝ) η₁ := ⟨hs.1, hs.2.trans (ht_lt.le.trans hη₂_η₁)⟩
    have hds := (abs_le.mp (h_diff_s xt s hs_η₁)).1
    have h_vx : v p₀ ≤ f xt p₀ := ciInf_le (hbd_all p₀) xt
    have h1 : Df xt (p₀ + s • d) d ≤ (v (p₀ + t • d) - v p₀) / t := by
      rw [le_div_iff₀ ht_pos', ← hxt]
      linarith
    rw [hg_eq]; linarith
  rw [Real.dist_eq, abs_lt]
  change -ε < (v (p₀ + t • d) - v p₀) / t - g_val ∧ (v (p₀ + t • d) - v p₀) / t - g_val < ε
  constructor <;> linarith

end Danskin

section QuantitativeStability

/-- **Hölder-`1/2` argmin stability under quadratic growth** ([bonnans2000]).
On any real normed space `E` and pseudometric parameter space `P`, if `x₀ ∈ C` satisfies quadratic
growth `f x p₀ - f x₀ p₀ ≥ (μ / 2) * ‖x - x₀‖ ^ 2` (`μ > 0`) on `C`, and `f` is uniformly
`L`-Lipschitz in `p` on `C` (i.e., `|f x p - f x p₀| ≤ L * dist p p₀`), then every minimizer
`x_p ∈ C` at `p` satisfies `‖x_p - x₀‖ ≤ √(4 * L / μ) * √(dist p p₀)`. -/
@[main_result, cite bonnans2000
  "Proposition 4.32, Hölder-1/2 stability of minimizers under quadratic growth"]
theorem parametric_argmin_holder_half_stability
    {E P : Type*} [NormedAddCommGroup E] [PseudoMetricSpace P]
    {C : Set E} {f : E → P → ℝ} {x₀ x_p : E} {p₀ p : P} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hx₀ : x₀ ∈ C) (hx_p : x_p ∈ C)
    (hqg : ∀ x ∈ C, μ / 2 * ‖x - x₀‖ ^ 2 ≤ f x p₀ - f x₀ p₀)
    (hmin : f x_p p ≤ f x₀ p)
    (hlip : ∀ x ∈ C, |f x p - f x p₀| ≤ L * dist p p₀) :
    ‖x_p - x₀‖ ≤ Real.sqrt (4 * L / μ) * Real.sqrt (dist p p₀) := by
  have h1 : f x_p p₀ - f x_p p ≤ L * dist p p₀ := (abs_le.mp (by
    rw [abs_sub_comm]; exact hlip x_p hx_p)).2
  have h2 : f x₀ p - f x₀ p₀ ≤ L * dist p p₀ := (abs_le.mp (hlip x₀ hx₀)).2
  have h3 : μ / 2 * ‖x_p - x₀‖ ^ 2 ≤ 2 * L * dist p p₀ := by linarith [hqg x_p hx_p]
  have hsq : ‖x_p - x₀‖ ^ 2 ≤ (4 * L / μ) * dist p p₀ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  calc ‖x_p - x₀‖ = Real.sqrt (‖x_p - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((4 * L / μ) * dist p p₀) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (4 * L / μ) * Real.sqrt (dist p p₀) := Real.sqrt_mul (by positivity) _

/-- **Lipschitz argmin stability under strong convexity** ([bonnans2000]).
On any real inner product space `H` and pseudometric parameter space `P`, if `x₀ ∈ C` satisfies
the first-order optimality inequality `⟪g₀, x - x₀⟫ ≥ 0` on `C`, `x_p ∈ C` satisfies
`⟪g_p, x - x_p⟫ ≥ 0` on `C`, the gradient map at `p₀` is `μ`-strongly monotone
(`μ * ‖x_p - x₀‖ ^ 2 ≤ ⟪g_p₀ - g₀, x_p - x₀⟫`), and `‖g_p - g_p₀‖ ≤ L_p * dist p p₀`, then
`‖x_p - x₀‖ ≤ (L_p / μ) * dist p p₀`. -/
@[main_result, cite bonnans2000
  "Proposition 4.32, Lipschitz stability of strongly convex minimizers"]
theorem parametric_argmin_lipschitz_strongly_convex
    {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [PseudoMetricSpace P]
    {C : Set H} {x₀ x_p g₀ g_p g_p₀ : H} {p₀ p : P} {μ L_p : ℝ}
    (hμ : 0 < μ) (_hx₀ : x₀ ∈ C) (_hx_p : x_p ∈ C)
    (hopt₀ : 0 ≤ ⟪g₀, x_p - x₀⟫)
    (hopt_p : 0 ≤ ⟪g_p, x₀ - x_p⟫)
    (hsmon : μ * ‖x_p - x₀‖ ^ 2 ≤ ⟪g_p₀ - g₀, x_p - x₀⟫)
    (hlip : ‖g_p - g_p₀‖ ≤ L_p * dist p p₀) :
    ‖x_p - x₀‖ ≤ (L_p / μ) * dist p p₀ := by
  have h1 : ⟪g_p₀ - g₀, x_p - x₀⟫ ≤ ⟪g_p₀ - g_p, x_p - x₀⟫ := by
    have hsplit : ⟪g_p₀ - g₀, x_p - x₀⟫ - ⟪g_p₀ - g_p, x_p - x₀⟫ =
        -(⟪g₀, x_p - x₀⟫ + ⟪g_p, x₀ - x_p⟫) := by
      rw [← inner_sub_left, show g_p₀ - g₀ - (g_p₀ - g_p) = g_p - g₀ by abel,
        inner_sub_left, show x₀ - x_p = -(x_p - x₀) by abel, inner_neg_right]
      ring
    linarith
  have h2 : ⟪g_p₀ - g_p, x_p - x₀⟫ ≤ ‖g_p - g_p₀‖ * ‖x_p - x₀‖ := by
    calc ⟪g_p₀ - g_p, x_p - x₀⟫ ≤ ‖g_p₀ - g_p‖ * ‖x_p - x₀‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = ‖g_p - g_p₀‖ * ‖x_p - x₀‖ := by rw [norm_sub_rev]
  have hsq : μ * ‖x_p - x₀‖ ^ 2 ≤ L_p * dist p p₀ * ‖x_p - x₀‖ := by
    have h3 : ‖g_p - g_p₀‖ * ‖x_p - x₀‖ ≤ L_p * dist p p₀ * ‖x_p - x₀‖ :=
      mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    linarith
  by_cases h0 : ‖x_p - x₀‖ = 0
  · rw [h0]
    have hL_nn : 0 ≤ L_p * dist p p₀ :=
      (norm_nonneg _).trans hlip
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  · have hpos : 0 < ‖x_p - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : μ * ‖x_p - x₀‖ ≤ L_p * dist p p₀ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith

/-- **Robinson–Aubin Lipschitz sensitivity of parametric generalized equations**
([robinson1980]).
On a complete metric space `X`, real normed space `Y`, and pseudometric parameter space `P`,
consider the parametric equilibrium/generalized equation
`S(p) := {x : X | 0 ∈ G x + g x p}`.
If `G` has locally closed graph near `(x₀, -g x₀ p₀)` and is metrically regular there with modulus
`κ > 0`, and `g` is uniformly `L_x`-Lipschitz in `x` (`κ * L_x < 1`) and `L_p`-Lipschitz in `p`
near `(x₀, p₀)`, then the solution map `S` is locally nonempty and satisfies the sharp
Aubin/Lipschitz sensitivity bound:
`infDist x₁ (S p₂) ≤ (κ * L_p / (1 - κ * L_x)) * dist p₁ p₂`
for all `p₁, p₂` near `p₀` and `x₁ ∈ S p₁` near `x₀`. -/
@[main_result, cite robinson1980
  "Theorem 2.1, Sensitivity of strongly regular generalized equations"]
theorem parametric_ge_aubin_lipschitz_sensitivity
    {X Y P : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [PseudoMetricSpace P]
    {G : X → Set Y} {g : X → P → Y} {x₀ : X} {p₀ : P} {κ L_x L_p : ℝ}
    (hκ : 0 < κ) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hκL : κ * L_x < 1)
    (hsol₀ : -g x₀ p₀ ∈ G x₀)
    (hclosed : ∃ R > 0, IsClosed (setGraph G ∩ closedBall (x₀, -g x₀ p₀) R))
    (hreg : HasMetricRegularityAt G x₀ (-g x₀ p₀) κ)
    (hg_x : ∃ δx > 0, ∃ δp > 0, ∀ p ∈ ball p₀ δp, ∀ x₁ ∈ ball x₀ δx, ∀ x₂ ∈ ball x₀ δx,
      ‖g x₁ p - g x₂ p‖ ≤ L_x * dist x₁ x₂)
    (hg_p : ∃ δx > 0, ∃ δp > 0, ∀ x ∈ ball x₀ δx, ∀ p₁ ∈ ball p₀ δp, ∀ p₂ ∈ ball p₀ δp,
      ‖g x p₁ - g x p₂‖ ≤ L_p * dist p₁ p₂) :
    let S : P → Set X := fun p ↦ {x : X | 0 ∈ addSingleValued G (fun x ↦ g x p) x}
    ∃ δx > 0, ∃ δp > 0, ∀ p₁ ∈ ball p₀ δp, ∀ p₂ ∈ ball p₀ δp, ∀ x₁ ∈ S p₁ ∩ ball x₀ δx,
      (S p₂).Nonempty ∧
      infDist x₁ (S p₂) ≤ (κ * L_p / (1 - κ * L_x)) * dist p₁ p₂ := by
  intro S
  obtain ⟨R, hR, hcl⟩ := hclosed
  obtain ⟨_, δx₁, hδx₁, δy₁, hδy₁, hFreg⟩ := hreg
  obtain ⟨δgx, hδgx, δgp, hδgp, hgx⟩ := hg_x
  obtain ⟨δpx, hδpx, δpp, hδpp, hgp⟩ := hg_p
  obtain ⟨r₀, hr₀, hLG_unif⟩ := lyusternik_graves_uniform_radii hκ hLx hκL hsol₀ hR hcl
    hδx₁ hδy₁ hδgx hFreg
  let δx : ℝ := min r₀ δpx
  let δp : ℝ := min (min δgp δpp) (r₀ / (L_p + 1))
  have hδx : 0 < δx := lt_min hr₀ hδpx
  have hδp : 0 < δp := lt_min (lt_min hδgp hδpp) (by positivity)
  refine ⟨δx, hδx, δp, hδp, fun p₁ hp₁ p₂ hp₂ x₁ hx₁ ↦ ?_⟩
  obtain ⟨⟨y₁, hy₁G, hy₁_eq⟩, hx₁_b⟩ := hx₁
  have hx₁_r₀ : x₁ ∈ ball x₀ r₀ := ball_subset_ball (min_le_left _ _) hx₁_b
  have hx₁_px : x₁ ∈ ball x₀ δpx := ball_subset_ball (min_le_right _ _) hx₁_b
  have hp₁_pp : p₁ ∈ ball p₀ δpp :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp₁
  have hp₂_gp : p₂ ∈ ball p₀ δgp :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp₂
  have hp₂_pp : p₂ ∈ ball p₀ δpp :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp₂
  have hw_b : (0 : Y) ∈ ball (-g x₀ p₀ + g x₀ p₂) r₀ := by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg,
      show -g x₀ p₀ + g x₀ p₂ = g x₀ p₂ - g x₀ p₀ by abel]
    have h1 := hgp x₀ (mem_ball_self hδpx) p₂ hp₂_pp p₀ (mem_ball_self hδpp)
    have h2 : dist p₂ p₀ < r₀ / (L_p + 1) := (mem_ball.mp hp₂).trans_le (min_le_right _ _)
    calc ‖g x₀ p₂ - g x₀ p₀‖ ≤ L_p * dist p₂ p₀ := h1
      _ ≤ (L_p + 1) * dist p₂ p₀ := by nlinarith [dist_nonneg (x := p₂) (y := p₀)]
      _ < (L_p + 1) * (r₀ / (L_p + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = r₀ := by field_simp
  have hz₁_mem : y₁ + g x₁ p₂ ∈ addSingleValued G (fun x ↦ g x p₂) x₁ := ⟨y₁, hy₁G, rfl⟩
  have hres := hLG_unif (fun x ↦ g x p₂) (hgx p₂ hp₂_gp) x₁ hx₁_r₀ 0 hw_b (y₁ + g x₁ p₂) hz₁_mem
  have hdist_wz : dist (0 : Y) (y₁ + g x₁ p₂) ≤ L_p * dist p₁ p₂ := by
    have h1 : y₁ + g x₁ p₂ = g x₁ p₂ - g x₁ p₁ := by
      have : y₁ = -g x₁ p₁ := by
        dsimp only at hy₁_eq; exact eq_neg_of_add_eq_zero_left hy₁_eq
      rw [this]; abel
    rw [dist_eq_norm, zero_sub, norm_neg, h1, norm_sub_rev]
    exact hgp x₁ hx₁_px p₁ hp₁_pp p₂ hp₂_pp
  refine ⟨hres.1, hres.2.trans ?_⟩
  have hden : 0 < 1 - κ * L_x := sub_pos.mpr hκL
  have hκ' : 0 ≤ κ / (1 - κ * L_x) := div_nonneg hκ.le hden.le
  calc (κ / (1 - κ * L_x)) * dist (0 : Y) (y₁ + g x₁ p₂)
      ≤ (κ / (1 - κ * L_x)) * (L_p * dist p₁ p₂) := mul_le_mul_of_nonneg_left hdist_wz hκ'
    _ = (κ * L_p / (1 - κ * L_x)) * dist p₁ p₂ := by ring

end QuantitativeStability

end OptimizationDynamics.ConvexAnalysis
