/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.EvolutionaryDynamics
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Game.Hodge.HarmonicFlow
public import OptimizationDynamics.Probability.GlobalWienerSDE
import OptimizationDynamics.Dynamics.Recurrence
import OptimizationDynamics.Probability.GlobalWienerAttraction
import OptimizationDynamics.Probability.GlobalWienerLyapunov

/-!
# Convergence, Stability, Extinction, and Recurrence in Evolutionary and Harmonic Games

This file proves the core Section `11.17`–`11.21` theorems:
* `11.17` Folk theorems for payoff-monotonic and payoff-positive evolutionary dynamics
  (`[hofbauer1998]`).
* `11.18` Uniform invasion barrier and local asymptotic stability of evolutionarily stable
  strategies (`[maynard1973]`, `[hofbauer1998]`).
* `11.19` Existence and KL convergence of replicator–mutator dynamics in stable population games
  (`[hofbauer1998]`, `[komarova2004]`).
* `11.20` Global extinction/invasion bounds and almost-sure interior convergence of constructed
  stochastic replicator Wiener SDEs (`[fudenberg1992]`, `[imhof2005]`).
* `11.21` Poincaré recurrence for skew-symmetric linear harmonic flows and harmonic-game FTRL
  flows on conserved relative-entropy sublevel sets (`[legacci2024]`, `[mertikopoulos2018]`).
-/

@[expose] public section

open Finset Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace OptimizationDynamics.Game

section PayoffMonotoneFolk

variable {ι : Type*} [Fintype ι]

/-- **First Folk Theorem for payoff-monotonic dynamics (`11.17`).** Every population Nash
equilibrium `p` is a rest point (`F p = 0`) of any payoff-monotonic evolutionary vector field `F`
([hofbauer1998]). -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Folk Theorem, Nash implies rest point)"
    (relation := exact),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := subsequential)]
theorem payoffMonotone_nash_is_rest {v F : (ι → ℝ) → ι → ℝ} (hF : IsPayoffMonotoneField v F)
    {p : ι → ℝ} (hnash : IsPopulationNash v p) :
    F p = 0 := by
  classical
  have hp := hnash.1
  have hv_le : ∀ i, 0 < p i → v p i ≤ ∑ k, p k * v p k := fun i _ ↦ by
    have hq := hnash.2 (single_mem_simplex i)
    simpa [Pi.single_apply] using hq
  have hv_eq : ∀ i, 0 < p i → v p i = ∑ k, p k * v p k := fun i hi ↦ by
    by_contra hne
    have hlt : v p i < ∑ k, p k * v p k := lt_of_le_of_ne (hv_le i hi) hne
    have hsum_lt : ∑ k, p k * v p k < ∑ k, p k * (∑ m, p m * v p m) := by
      refine sum_lt_sum (fun k _ ↦ ?_) ⟨i, mem_univ i, mul_lt_mul_of_pos_left hlt hi⟩
      by_cases hk : 0 < p k
      · exact mul_le_mul_of_nonneg_left (hv_le k hk) (hp.1 k)
      · have hk0 : p k = 0 := le_antisymm (not_lt.mp hk) (hp.1 k)
        simp [hk0]
    rw [← sum_mul, hp.2, one_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < p i₀ := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ i, p i ≤ 0 := sum_nonpos fun i _ ↦ hnone i
    linarith [hp.2]
  have hconst : ∀ i, 0 < p i → F p i / p i = F p i₀ / p i₀ := fun i hi ↦ by
    have hveq : v p i = v p i₀ := (hv_eq i hi).trans (hv_eq i₀ hi₀).symm
    exact le_antisymm
      ((hF.growth_le_iff p hp i i₀ hi hi₀).mpr hveq.le)
      ((hF.growth_le_iff p hp i₀ i hi₀ hi).mpr hveq.symm.le)
  have hc0 : F p i₀ / p i₀ = 0 := by
    have hsum_eq : ∑ i, F p i = (F p i₀ / p i₀) * ∑ i, p i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 < p i
      · rw [← hconst i hi, div_mul_cancel₀ _ hi.ne']
      · have hi0 : p i = 0 := le_antisymm (not_lt.mp hi) (hp.1 i)
        rw [hF.vanish_zero p hp i hi0, hi0, mul_zero]
    rw [hF.sum_zero p hp, hp.2, mul_one] at hsum_eq
    exact hsum_eq.symm
  funext i
  by_cases hi : 0 < p i
  · have hdiv : F p i / p i = 0 := (hconst i hi).trans hc0
    exact (div_eq_zero_iff.mp hdiv).resolve_right hi.ne'
  · exact hF.vanish_zero p hp i (le_antisymm (not_lt.mp hi) (hp.1 i))

/-- **Second Folk Theorem for payoff-monotonic dynamics (`11.17`).** Every strictly interior rest
point `p ∈ positiveSimplex ι` of a payoff-monotonic vector field is a population Nash equilibrium
([hofbauer1998]). -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Folk Theorem, interior rest is Nash)"
    (relation := exact),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := subsequential)]
theorem payoffMonotone_interior_rest_is_nash {v F : (ι → ℝ) → ι → ℝ}
    (hF : IsPayoffMonotoneField v F) {p : ι → ℝ} (hp : p ∈ positiveSimplex ι)
    (hrest : F p = 0) :
    IsPopulationNash v p := by
  have hps : p ∈ simplex ι := positiveSimplex_subset_simplex hp
  refine ⟨hps, fun q hq ↦ ?_⟩
  have hzero : ∀ i, F p i / p i = 0 := fun i ↦ by rw [congr_fun hrest i, Pi.zero_apply, zero_div]
  have hle_const : ∀ i j, v p i ≤ v p j := fun i j ↦
    (hF.growth_le_iff p hps i j (hp.1 i) (hp.1 j)).mp (by rw [hzero i, hzero j])
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < p i₀ := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ i, p i ≤ 0 := sum_nonpos fun i _ ↦ hnone i
    linarith [hp.2]
  have hv_all : ∀ i, v p i = v p i₀ := fun i ↦ le_antisymm (hle_const i i₀) (hle_const i₀ i)
  refine le_of_eq ?_
  calc ∑ i, q i * v p i = ∑ i, q i * v p i₀ := sum_congr rfl fun i _ ↦ by rw [hv_all i]
    _ = v p i₀ := by rw [← sum_mul, hq.2, one_mul]
    _ = ∑ i, p i * v p i₀ := by rw [← sum_mul, hps.2, one_mul]
    _ = ∑ i, p i * v p i := sum_congr rfl fun i _ ↦ by rw [hv_all i]

/-- **Interior convergence Folk Theorem for payoff-monotonic dynamics (`11.17`).** If an
interior trajectory of a continuous payoff-monotonic dynamic converges to an interior point `p*`,
then `p*` is a population Nash equilibrium ([hofbauer1998]). -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Folk Theorem, interior limit is Nash)"
    (relation := exact),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem payoffMonotone_interior_limit_is_nash {v F : (ι → ℝ) → ι → ℝ}
    (hF : IsPayoffMonotoneField v F) {x : ℝ → ι → ℝ}
    (hderiv : ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ x s i) (F (x t) i) (Ici 0) t)
    {p : ι → ℝ} (hp : p ∈ positiveSimplex ι) (hFcont : ContinuousAt F p)
    (htend : Tendsto x atTop (𝓝 p)) :
    IsPopulationNash v p := by
  refine payoffMonotone_interior_rest_is_nash hF hp (funext fun i ↦ ?_)
  have hmvt : ∀ n : ℕ, ∃ t ∈ Ioo (n : ℝ) (n + 1 : ℝ),
      F (x t) i = x ((n + 1 : ℕ) : ℝ) i - x (n : ℝ) i := fun n ↦ by
    have hcont : ContinuousOn (fun s ↦ x s i) (Icc (n : ℝ) (n + 1)) := fun s hs ↦
      (hderiv s (le_trans (Nat.cast_nonneg n) hs.1) i).continuousWithinAt.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (Nat.cast_nonneg n)))
    have hdiff : ∀ s ∈ Ioo (n : ℝ) (n + 1),
        HasDerivAt (fun τ ↦ x τ i) (F (x s) i) s := fun s hs ↦
      (hderiv s (le_trans (Nat.cast_nonneg n) hs.1.le) i).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt (Nat.cast_nonneg n) hs.1))
    obtain ⟨t, ht, hteq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ x s i) (fun s ↦ F (x s) i)
      (by linarith : (n : ℝ) < n + 1) hcont hdiff
    have hden : (n + 1 : ℝ) - n = 1 := by ring
    rw [hden, div_one] at hteq
    refine ⟨t, ht, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hteq
  choose t ht_mem ht_eq using hmvt
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦
      ⟨Nat.ceil (max B 0), fun n hn ↦ by
        have hBn : B ≤ n := (le_max_left B 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
        exact hBn.trans (ht_mem n).1.le⟩
  have hFx : Tendsto (fun n ↦ F (x (t n)) i) atTop (𝓝 (F p i)) :=
    ((continuous_apply i).continuousAt.comp hFcont).tendsto.comp (htend.comp ht_top)
  have hdiff_tend : Tendsto (fun n : ℕ ↦ x ((n + 1 : ℕ) : ℝ) i - x (n : ℝ) i) atTop (𝓝 0) := by
    have hxi : Tendsto (fun n : ℕ ↦ x (n : ℝ) i) atTop (𝓝 (p i)) :=
      ((continuous_apply i).continuousAt.tendsto.comp htend).comp tendsto_natCast_atTop_atTop
    have hxi1 : Tendsto (fun n : ℕ ↦ x ((n + 1 : ℕ) : ℝ) i) atTop (𝓝 (p i)) :=
      hxi.comp (tendsto_add_atTop_nat 1)
    simpa [sub_self] using hxi1.sub hxi
  have hEq_fun : (fun n ↦ F (x (t n)) i) = fun n ↦ x ((n + 1 : ℕ) : ℝ) i - x (n : ℝ) i :=
    funext ht_eq
  rw [hEq_fun] at hFx
  exact tendsto_nhds_unique hFx hdiff_tend

/-- **General Folk Theorem for payoff-positive dynamics (`11.17`).** Under any continuous
payoff-positive growth dynamic `x' = x * g(x)`, EVERY limit point `p* ∈ simplex ι` (including
boundary limits) of an interior trajectory `x t ∈ positiveSimplex ι` is a population Nash
equilibrium ([hofbauer1998]). -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Folk Theorem, convergent interior orbit)"
    (relation := exact),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem payoffPositive_convergent_interior_is_nash {v g : (ι → ℝ) → ι → ℝ}
    (hg : IsPayoffPositiveGrowth v g) (hgcont : Continuous g)
    {x : ℝ → ι → ℝ} (hmem : ∀ t ≥ 0, x t ∈ positiveSimplex ι)
    (hderiv : ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ x s i) (x t i * g (x t) i) (Ici 0) t)
    {p : ι → ℝ} (hp : p ∈ simplex ι) (htend : Tendsto x atTop (𝓝 p)) :
    IsPopulationNash v p := by
  refine ⟨hp, fun q hq ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hex : ∃ a, ∑ j, p j * v p j < v p a := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ a, q a * v p a ≤ ∑ a, q a * (∑ j, p j * v p j) :=
      sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hnone a) (hq.1 a)
    rw [← sum_mul, hq.2, one_mul] at hle
    linarith
  obtain ⟨a, ha⟩ := hex
  have hpos_ga : 0 < g p a := hg.pos_above_avg p hp a ha
  have hcont_g : Continuous (fun y : ι → ℝ ↦ g y a) := (continuous_apply a).comp hgcont
  have hev_g : ∀ᶠ t in atTop, g p a / 2 ≤ g (x t) a := by
    have ht_ga : Tendsto (fun t ↦ g (x t) a) atTop (𝓝 (g p a)) :=
      hcont_g.continuousAt.tendsto.comp htend
    exact ht_ga.eventually (Ici_mem_nhds (by linarith))
  rw [eventually_atTop] at hev_g
  obtain ⟨T₀, hT₀⟩ := hev_g
  let T : ℝ := max T₀ 0
  have hTnonneg : 0 ≤ T := le_max_right _ _
  have h_pos_T : 0 < x T a := (hmem T hTnonneg).1 a
  have h_grow_lower : ∀ t ≥ T, (x T a * (g p a / 2)) ≤ x t a * g (x t) a := fun t ht ↦ by
    have hgt : g p a / 2 ≤ g (x t) a := hT₀ t (ht.trans' (le_max_left T₀ 0))
    have hmono_x : x T a ≤ x t a := by
      have hanti : AntitoneOn (fun s ↦ -x s a) (Ici T) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
        · intro s hs
          exact ((hderiv s (hTnonneg.trans hs) a).neg.continuousWithinAt).mono
            (Ici_subset_Ici.mpr hTnonneg)
        · intro s hs
          rw [interior_Ici] at hs
          exact ((hderiv s (hTnonneg.trans hs.le) a).neg).mono
            (interior_subset.trans (Ici_subset_Ici.mpr hTnonneg))
        · intro s hs
          rw [interior_Ici] at hs
          have hgs : g p a / 2 ≤ g (x s) a := hT₀ s (hs.le.trans' (le_max_left T₀ 0))
          have hxs : 0 < x s a := (hmem s (hTnonneg.trans hs.le)).1 a
          linarith [mul_pos hxs (by linarith : 0 < g (x s) a)]
      linarith [hanti (show T ∈ Ici T from le_rfl) ht ht]
    have hge_g : g p a / 2 ≤ g (x t) a := hT₀ t (ht.trans' (le_max_left T₀ 0))
    exact mul_le_mul hmono_x hge_g (by positivity) ((hmem t (hTnonneg.trans ht)).1 a).le
  let c : ℝ := x T a * (g p a / 2)
  have hc_pos : 0 < c := mul_pos h_pos_T (by linarith)
  have h_lin_lower : ∀ t ≥ T, x T a + c * (t - T) ≤ x t a := fun t ht ↦ by
    have hdiff_le : AntitoneOn (fun s ↦ c * (s - T) - x s a) (Ici T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      · intro s hs
        have hd1 : HasDerivWithinAt (fun τ ↦ c * (τ - T)) c (Ici T) s := by
          simpa using ((hasDerivWithinAt_id s (Ici T)).sub_const T).const_mul c
        have hd2 := (hderiv s (hTnonneg.trans hs) a).mono (Ici_subset_Ici.mpr hTnonneg)
        exact (hd1.sub hd2).continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hd1 : HasDerivWithinAt (fun τ ↦ c * (τ - T)) c (Ici T) s := by
          simpa using ((hasDerivWithinAt_id s (Ici T)).sub_const T).const_mul c
        have hd2 := (hderiv s (hTnonneg.trans hs.le) a).mono (Ici_subset_Ici.mpr hTnonneg)
        exact (hd1.sub hd2).mono interior_subset
      · intro s hs
        rw [interior_Ici] at hs
        dsimp only [c]
        linarith [h_grow_lower s hs.le]
    have hval := hdiff_le (show T ∈ Ici T from le_rfl) ht ht
    simp only [sub_self, mul_zero, zero_sub] at hval
    linarith
  let tBig : ℝ := T + (1 - x T a + 1) / c
  have htBig : T ≤ tBig := by
    have hle1 : x T a ≤ 1 := by
      calc x T a ≤ ∑ j, x T j := single_le_sum (fun j _ ↦ ((hmem T hTnonneg).1 j).le) (mem_univ a)
        _ = 1 := (hmem T hTnonneg).2
    have hpos_num : 0 ≤ 1 - x T a + 1 := by linarith
    dsimp [tBig]
    linarith [div_nonneg hpos_num hc_pos.le]
  have hgt1 : 1 < x tBig a := by
    have h1 := h_lin_lower tBig htBig
    have heq : x T a + c * (tBig - T) = 2 := by
      dsimp [tBig]
      field_simp [hc_pos.ne']
      ring
    linarith
  have hle1 : x tBig a ≤ 1 := by
    calc x tBig a ≤ ∑ j, x tBig j :=
          single_le_sum (fun j _ ↦ ((hmem tBig (hTnonneg.trans htBig)).1 j).le) (mem_univ a)
      _ = 1 := (hmem tBig (hTnonneg.trans htBig)).2
  linarith

end PayoffMonotoneFolk

section ESSStability

variable {ι : Type*} [Fintype ι]

/-- **Uniform invasion barrier of an evolutionarily stable strategy (`11.18`).** Every ESS
`p ∈ simplex ι` strictly outperforms all sufficiently nearby mutant profiles `q ∈ simplex ι \ {p}`
against `q` itself ([maynard1973], [hofbauer1998]). -/
@[main_result, cite hofbauer1998 "Theorem 7.2.4 (Uniform invasion barrier of ESS)"
    (relation := exact),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := subsequential)]
theorem ess_implies_uniform_invasion_barrier {A : Matrix ι ι ℝ} {p : ι → ℝ} (hp : IsESS A p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ simplex ι, q ≠ p → dist q p < δ →
      symmetricExpectedPayoff A q q < symmetricExpectedPayoff A p q := by
  classical
  by_contra hnone
  push Not at hnone
  have hex : ∀ n : ℕ, ∃ q ∈ simplex ι, q ≠ p ∧ dist q p < (n + 1 : ℝ)⁻¹ ∧
      symmetricExpectedPayoff A p q ≤ symmetricExpectedPayoff A q q := fun n ↦
    hnone ((n + 1 : ℝ)⁻¹) (by positivity)
  choose q hqs hqp hdist hpay using hex
  let z : ℕ → ι → ℝ := fun n ↦ (dist (q n) p)⁻¹ • (q n - p)
  have hz_sphere : ∀ n : ℕ, z n ∈ Metric.sphere (0 : ι → ℝ) 1 := fun n ↦ by
    have hd_pos : 0 < dist (q n) p := dist_pos.mpr (hqp n)
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm]
    exact inv_mul_cancel₀ hd_pos.ne'
  have hcomp_sphere : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨zLim, hzLim_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_sphere.tendsto_subseq hz_sphere
  have hzLim_norm : ‖zLim‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hzLim_mem
  have hzLim_ne : zLim ≠ 0 := fun h0 ↦ by simp [h0] at hzLim_norm
  have hzLim_sum : ∑ i, zLim i = 0 := by
    have hzn_sum (n : ℕ) : ∑ i, z n i = 0 := by
      simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib,
        (hqs n).2, hp.1.2, sub_self, mul_zero]
    have ht_sum : Tendsto (fun n ↦ ∑ i, z (φ n) i) atTop (𝓝 (∑ i, zLim i)) :=
      (continuous_finsetSum univ fun i _ ↦ continuous_apply i).continuousAt.tendsto.comp hφ_tend
    have hzero_seq : (fun n ↦ ∑ i, z (φ n) i) = fun _ ↦ 0 := funext fun n ↦ hzn_sum (φ n)
    rw [hzero_seq] at ht_sum
    exact tendsto_nhds_unique ht_sum tendsto_const_nhds
  have hzLim_nonneg_zero : ∀ i, p i = 0 → 0 ≤ zLim i := fun i hpi0 ↦ by
    have hzn_nn (n : ℕ) : 0 ≤ z (φ n) i := by
      have hd_pos : 0 ≤ dist (q (φ n)) p := dist_nonneg
      simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hpi0, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr hd_pos) ((hqs (φ n)).1 i)
    exact ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hφ_tend)
      (Eventually.of_forall hzn_nn)
  have huniv_ne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ i, p i = 0 := by simp [Finset.univ_eq_empty_iff.mp h]
    linarith [hp.1.2]
  let δ : ℝ :=
    (Finset.univ.inf' huniv_ne fun i ↦ if p i = 0 then 1 else p i) / (‖zLim‖ + 1)
  have hδ_pos : 0 < δ := by
    have hinf_pos : 0 < Finset.univ.inf' huniv_ne (fun i ↦ if p i = 0 then 1 else p i) := by
      rw [Finset.lt_inf'_iff]
      intro i _
      split_ifs with h
      · exact one_pos
      · exact lt_of_le_of_ne (hp.1.1 i) (Ne.symm h)
    positivity
  let r : ι → ℝ := p + δ • zLim
  have hr_mem : r ∈ simplex ι := by
    refine mem_simplex.mpr ⟨fun i ↦ ?_, ?_⟩
    · by_cases hpi0 : p i = 0
      · simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpi0, zero_add]
        exact mul_nonneg hδ_pos.le (hzLim_nonneg_zero i hpi0)
      · have hinf_le : Finset.univ.inf' huniv_ne (fun j ↦ if p j = 0 then 1 else p j) ≤ p i := by
          have hle := Finset.inf'_le (fun j ↦ if p j = 0 then 1 else p j) (mem_univ i)
          split_ifs at hle
          exact hle
        have hzi : |zLim i| ≤ ‖zLim‖ := norm_le_pi_norm zLim i
        have hneg : -δ * |zLim i| ≥ -p i := by
          have hle1 : δ * |zLim i| ≤ δ * (‖zLim‖ + 1) :=
            mul_le_mul_of_nonneg_left (hzi.trans (le_add_of_nonneg_right zero_le_one)) hδ_pos.le
          have hmul_eq : δ * (‖zLim‖ + 1) =
              Finset.univ.inf' huniv_ne (fun j ↦ if p j = 0 then 1 else p j) := by
            dsimp [δ]
            field_simp [show ‖zLim‖ + 1 ≠ 0 by positivity]
          linarith
        have h1 : r i = p i + δ * zLim i := by simp [r]
        have hmul_neg : -(δ * |zLim i|) ≤ δ * zLim i := by
          nlinarith [neg_abs_le (zLim i), hδ_pos]
        linarith
    · simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        hzLim_sum, mul_zero, add_zero, hp.1.2]
  have hr_ne : r ≠ p := fun h ↦ by
    have hsm : δ • zLim = 0 := by
      have hr0 : r - p = 0 := by rw [h, sub_self]
      simpa [r] using hr0
    exact hzLim_ne ((smul_eq_zero.mp hsm).resolve_left hδ_pos.ne')
  have hd_tend : Tendsto (fun n ↦ dist (q (φ n)) p) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist (φ n)).le) hinv
  have hzn_Ap_nonpos (n : ℕ) : symmetricExpectedPayoff A (z (φ n)) p ≤ 0 := by
    have hd_pos : 0 < dist (q (φ n)) p := dist_pos.mpr (hqp (φ n))
    have hle : symmetricExpectedPayoff A (q (φ n)) p ≤ symmetricExpectedPayoff A p p :=
      (hp.2 (q (φ n)) (hqs (φ n)) (hqp (φ n))).1
    have heq : symmetricExpectedPayoff A (z (φ n)) p =
        (dist (q (φ n)) p)⁻¹ *
          (symmetricExpectedPayoff A (q (φ n)) p - symmetricExpectedPayoff A p p) := by
      unfold symmetricExpectedPayoff
      simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le) (sub_nonpos.mpr hle)
  have hquad_le (n : ℕ) :
      -symmetricExpectedPayoff A (z (φ n)) p ≤
        dist (q (φ n)) p * symmetricExpectedPayoff A (z (φ n)) (z (φ n)) := by
    have hd_pos : 0 < dist (q (φ n)) p := dist_pos.mpr (hqp (φ n))
    have hsub : 0 ≤ symmetricExpectedPayoff A (q (φ n)) (q (φ n)) -
        symmetricExpectedPayoff A p (q (φ n)) := sub_nonneg.mpr (hpay (φ n))
    have hid : symmetricExpectedPayoff A (q (φ n)) (q (φ n)) -
        symmetricExpectedPayoff A p (q (φ n)) =
        dist (q (φ n)) p * symmetricExpectedPayoff A (z (φ n)) p +
          dist (q (φ n)) p ^ 2 * symmetricExpectedPayoff A (z (φ n)) (z (φ n)) := by
      have hq_eq : ∀ i, q (φ n) i = p i + dist (q (φ n)) p * z (φ n) i := fun i ↦ by
        simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        ring
      unfold symmetricExpectedPayoff
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [hq_eq i, hq_eq j]
      ring
    rw [hid] at hsub
    have hdiv := div_nonneg hsub hd_pos.le
    have hsimp : (dist (q (φ n)) p * symmetricExpectedPayoff A (z (φ n)) p +
        dist (q (φ n)) p ^ 2 * symmetricExpectedPayoff A (z (φ n)) (z (φ n))) /
          dist (q (φ n)) p =
        symmetricExpectedPayoff A (z (φ n)) p +
          dist (q (φ n)) p * symmetricExpectedPayoff A (z (φ n)) (z (φ n)) := by
      field_simp [hd_pos.ne']
    linarith
  have hcont_lin : Continuous (fun u : ι → ℝ ↦ symmetricExpectedPayoff A u p) :=
    continuous_finsetSum univ fun i _ ↦ continuous_finsetSum univ fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul continuous_const
  have hcont_quad : Continuous (fun u : ι → ℝ ↦ symmetricExpectedPayoff A u u) :=
    continuous_finsetSum univ fun i _ ↦ continuous_finsetSum univ fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  have ht_zAp : Tendsto (fun n ↦ symmetricExpectedPayoff A (z (φ n)) p) atTop
      (𝓝 (symmetricExpectedPayoff A zLim p)) :=
    hcont_lin.continuousAt.tendsto.comp hφ_tend
  have ht_prod : Tendsto (fun n ↦ dist (q (φ n)) p * symmetricExpectedPayoff A (z (φ n)) (z (φ n)))
      atTop (𝓝 (0 * symmetricExpectedPayoff A zLim zLim)) :=
    hd_tend.mul (hcont_quad.continuousAt.tendsto.comp hφ_tend)
  rw [zero_mul] at ht_prod
  have hzLim_Ap_nonpos : symmetricExpectedPayoff A zLim p ≤ 0 :=
    le_of_tendsto ht_zAp (Eventually.of_forall hzn_Ap_nonpos)
  have hzLim_Ap_nonneg : 0 ≤ symmetricExpectedPayoff A zLim p := by
    have h := le_of_tendsto_of_tendsto ht_zAp.neg ht_prod (Eventually.of_forall hquad_le)
    linarith
  have hzLim_Ap_zero : symmetricExpectedPayoff A zLim p = 0 :=
    le_antisymm hzLim_Ap_nonpos hzLim_Ap_nonneg
  have hzLim_A_zLim_nonneg : 0 ≤ symmetricExpectedPayoff A zLim zLim := by
    have hnonneg_n (n : ℕ) : 0 ≤ symmetricExpectedPayoff A (z (φ n)) (z (φ n)) := by
      have hnonneg1 : 0 ≤ -symmetricExpectedPayoff A (z (φ n)) p :=
        neg_nonneg.mpr (hzn_Ap_nonpos n)
      have hd_pos : 0 < dist (q (φ n)) p := dist_pos.mpr (hqp (φ n))
      nlinarith [hquad_le n]
    exact ge_of_tendsto (hcont_quad.continuousAt.tendsto.comp hφ_tend)
      (Eventually.of_forall hnonneg_n)
  have hr_Ap : symmetricExpectedPayoff A r p = symmetricExpectedPayoff A p p := by
    have hlin : symmetricExpectedPayoff A r p - symmetricExpectedPayoff A p p =
        δ * symmetricExpectedPayoff A zLim p := by
      unfold symmetricExpectedPayoff
      simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    rw [hzLim_Ap_zero, mul_zero] at hlin
    linarith
  have hr_pay_le : symmetricExpectedPayoff A p r ≤ symmetricExpectedPayoff A r r := by
    have hsub : symmetricExpectedPayoff A r r - symmetricExpectedPayoff A p r =
        δ * symmetricExpectedPayoff A zLim p + δ ^ 2 * symmetricExpectedPayoff A zLim zLim := by
      unfold symmetricExpectedPayoff
      simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    rw [hzLim_Ap_zero, mul_zero, zero_add] at hsub
    have hsq_nonneg : 0 ≤ δ ^ 2 * symmetricExpectedPayoff A zLim zLim :=
      mul_nonneg (sq_nonneg δ) hzLim_A_zLim_nonneg
    linarith
  have hr_strict := (hp.2 r hr_mem hr_ne).2 hr_Ap
  linarith

/-- **Local asymptotic stability of ESS under the replicator dynamic (`11.18`).** If `p` is an
ESS of `A`, then there is a KL neighborhood `{q ∈ positiveSimplex ι | relativeEntropy p q < r}`
from which every interior replicator trajectory stays within the invasion barrier, has
monotonically decreasing `relativeEntropy p (x t)`, and converges to `p` as `t → ∞`
([hofbauer1998]). -/
@[main_result, cite hofbauer1998 "Theorem 7.2.4 (ESS local asymptotic stability under replicator)"
    (relation := exact),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem ess_replicator_local_asymptotic_stability {A : Matrix ι ι ℝ} {p : ι → ℝ} (hp : IsESS A p) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {x : ℝ → ι → ℝ}, (∀ t ≥ 0, x t ∈ positiveSimplex ι) →
        (∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ x s i)
          (x t i * replicatorGrowth (fun y j ↦ ∑ k, A j k * y k) (x t) i) (Ici 0) t) →
        relativeEntropy p (x 0) < r →
        (AntitoneOn (fun t ↦ relativeEntropy p (x t)) (Ici 0) ∧
          Tendsto x atTop (𝓝 p)) := by
  classical
  obtain ⟨δ, hδ_pos, hbarrier⟩ := ess_implies_uniform_invasion_barrier hp
  let r : ℝ := (δ / 4) ^ 2
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, fun {x} hmem hderiv hx0 ↦ ?_⟩
  let v : (ι → ℝ) → ι → ℝ := fun y j ↦ ∑ k, A j k * y k
  have hderiv_kl : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ relativeEntropy p (x s))
      (symmetricExpectedPayoff A (x t) (x t) - symmetricExpectedPayoff A p (x t)) (Ici 0) t := by
    intro t ht
    have heq : (fun s ↦ relativeEntropy p (x s)) =
        fun s ↦ ∑ i, (p i * Real.log (p i) - p i * Real.log (x s i)) := by
      funext s
      simp only [relativeEntropy, mul_sub]
    have hterm (i : ι) : HasDerivWithinAt (fun s ↦ p i * Real.log (p i) - p i * Real.log (x s i))
        (-(p i * (replicatorGrowth v (x t) i))) (Ici 0) t := by
      have hxs : x t i ≠ 0 := ((hmem t ht).1 i).ne'
      have hlog : HasDerivWithinAt (fun s ↦ Real.log (x s i))
          ((x t i * replicatorGrowth v (x t) i) / x t i) (Ici 0) t :=
        (hderiv t ht i).log hxs
      have hmul := (hasDerivWithinAt_const t (Ici 0) (p i * Real.log (p i))).sub
        (hlog.const_mul (p i))
      refine hmul.congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hxs, zero_sub]
    have hsum_deriv :
        ∑ i, -(p i * replicatorGrowth v (x t) i) =
          symmetricExpectedPayoff A (x t) (x t) - symmetricExpectedPayoff A p (x t) := by
      simp only [replicatorGrowth, v, mul_sub, sum_sub_distrib, sum_neg_distrib]
      have h1 : -(∑ i, p i * ∑ k, A i k * x t k) = -symmetricExpectedPayoff A p (x t) := by
        unfold symmetricExpectedPayoff
        simp only [mul_sum, mul_assoc]
      have h2 : ∑ i, p i * ∑ j, x t j * ∑ k, A j k * x t k =
          symmetricExpectedPayoff A (x t) (x t) := by
        rw [← sum_mul, hp.1.2, one_mul]
        unfold symmetricExpectedPayoff
        simp only [mul_sum, mul_assoc]
      linarith
    rw [heq]
    simpa only [hsum_deriv] using HasDerivWithinAt.fun_sum (u := univ) (fun i _ ↦ hterm i)
  have hdist_of_kl : ∀ {q : ι → ℝ}, q ∈ positiveSimplex ι → relativeEntropy p q < r →
      dist p q < δ / 2 := fun {q} hq hkl ↦ by
    have hpi (i : ι) : |p i - q i| < δ / 2 := by
      have hsq : (p i - q i) ^ 2 < (δ / 2) ^ 2 := by
        have h4 := sq_sub_le_four_mul_relativeEntropy hp.1 hq i
        have h4r : 4 * relativeEntropy p q < 4 * r := by linarith
        have hr4 : 4 * r = (δ / 2) ^ 2 := by dsimp [r]; ring
        linarith
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by linarith : 0 ≤ δ / 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [dist_pi_lt_iff (by positivity)]
    intro i
    simpa only [Real.dist_eq] using hpi i
  have hstay : ∀ t ≥ 0, relativeEntropy p (x t) ≤ relativeEntropy p (x 0) := by
    intro t ht
    by_contra hbad
    push Not at hbad
    let S : Set ℝ := {s ∈ Icc 0 t | relativeEntropy p (x 0) < relativeEntropy p (x s)}
    have hS_ne : S.Nonempty := ⟨t, ⟨⟨ht, le_rfl⟩, hbad⟩⟩
    let t₁ : ℝ := sInf S
    have hcont_kl : ContinuousOn (fun s ↦ relativeEntropy p (x s)) (Icc 0 t) := fun s hs ↦
      (hderiv_kl s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hS_sub : S ⊆ Icc 0 t := fun s hs ↦ hs.1
    have ht₁_mem : t₁ ∈ Icc 0 t :=
      ⟨le_csInf hS_ne fun s hs ↦ hs.1.1,
        csInf_le (bddBelow_Icc.mono hS_sub) ⟨⟨ht, le_rfl⟩, hbad⟩⟩
    have hle_below : ∀ s ∈ Ico 0 t₁, relativeEntropy p (x s) ≤ relativeEntropy p (x 0) := by
      intro s hs
      by_contra hs_gt
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩, not_le.mp hs_gt⟩
      exact (not_le_of_gt hs.2) (csInf_le (bddBelow_Icc.mono hS_sub) hsS)
    have ht₁_eq : relativeEntropy p (x t₁) ≤ relativeEntropy p (x 0) := by
      rcases eq_or_lt_of_le ht₁_mem.1 with h0 | hpos
      · rw [← h0]
      · have hcl : t₁ ∈ closure (Ico 0 t₁) := by
          rw [closure_Ico hpos.ne]
          exact ⟨hpos.le, le_rfl⟩
        have hne_bot : (𝓝[Ico 0 t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have htend_l : Tendsto (fun s ↦ relativeEntropy p (x s)) (𝓝[Ico 0 t₁] t₁)
            (𝓝 (relativeEntropy p (x t₁))) :=
          (hcont_kl t₁ ht₁_mem).tendsto.mono_left
            (nhdsWithin_mono t₁ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₁_mem.2)))
        exact le_of_tendsto htend_l (eventually_nhdsWithin_of_forall fun s hs ↦ hle_below s hs)
    have ht₁_lt_t : t₁ < t := by
      refine lt_of_le_of_ne ht₁_mem.2 fun hteq ↦ ?_
      rw [hteq] at ht₁_eq
      linarith
    have hdist_t₁ : dist (x t₁) p < δ / 2 := by
      rw [dist_comm]
      exact hdist_of_kl (hmem t₁ ht₁_mem.1) (ht₁_eq.trans_lt hx0)
    have hcont_x : ContinuousWithinAt x (Ici 0) t₁ :=
      continuousWithinAt_pi.mpr fun i ↦ (hderiv t₁ ht₁_mem.1 i).continuousWithinAt
    have hev_ball : ∀ᶠ s in 𝓝[Ici 0] t₁, dist (x s) p < δ / 2 := by
      have hev₀ : ∀ᶠ s in 𝓝[Ici 0] t₁, dist (x s) (x t₁) < δ / 2 - dist (x t₁) p :=
        hcont_x.tendsto (Metric.ball_mem_nhds (x t₁) (by linarith : 0 < δ / 2 - dist (x t₁) p))
      filter_upwards [hev₀] with s hs
      have htri : dist (x s) p ≤ dist (x s) (x t₁) + dist (x t₁) p := dist_triangle _ _ _
      linarith
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev_ball
    let u := min (t₁ + η / 2) t
    have hu_gt : t₁ < u := lt_min (by linarith) ht₁_lt_t
    have hu_ball : ∀ s ∈ Icc t₁ u, dist (x s) p < δ := fun s hs ↦ by
      have hds : s ∈ Metric.ball t₁ η ∩ Ici 0 := by
        refine ⟨?_, ht₁_mem.1.trans hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2.trans (min_le_left _ _)]
      exact (hη_ball hds).trans (by linarith)
    have hu_anti : AntitoneOn (fun s ↦ relativeEntropy p (x s)) (Icc t₁ u) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ u)
      · intro s hs
        exact (hderiv_kl s (ht₁_mem.1.trans hs.1)).continuousWithinAt.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁_mem.1))
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv_kl s (ht₁_mem.1.trans hs.1.le)).mono
          (interior_subset.trans (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁_mem.1)))
      · intro s hs
        rw [interior_Icc] at hs
        have hbs := hu_ball s (Ioo_subset_Icc_self hs)
        by_cases hxp : x s = p
        · simp [hxp]
        · exact sub_nonpos.mpr
            ((hbarrier (x s) (positiveSimplex_subset_simplex
              (hmem s (ht₁_mem.1.trans hs.1.le))) hxp hbs).le)
    have hS_lower : ∀ s ∈ S, u ≤ s := fun s hs ↦ by
      by_contra hs_lt
      have hs_lt' : s < u := not_le.mp hs_lt
      rcases le_or_gt t₁ s with hge | hlt_t₁
      · have hle_u := hu_anti ⟨le_rfl, hu_gt.le⟩ ⟨hge, hs_lt'.le⟩ hge
        linarith [hs.2, ht₁_eq]
      · exact (not_le_of_gt hlt_t₁) (csInf_le (bddBelow_Icc.mono hS_sub) hs)
    linarith [le_csInf hS_ne hS_lower]
  have hball_all : ∀ t ≥ 0, dist (x t) p < δ / 2 := fun t ht ↦ by
    rw [dist_comm]
    exact hdist_of_kl (hmem t ht) ((hstay t ht).trans_lt hx0)
  have hanti : AntitoneOn (fun t ↦ relativeEntropy p (x t)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · intro t ht; exact (hderiv_kl t ht).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv_kl t ht.le).mono interior_subset
    · intro t ht
      rw [interior_Ici] at ht
      have hbt : dist (x t) p < δ := lt_trans (hball_all t ht.le) (by linarith)
      by_cases hxp : x t = p
      · simp [hxp]
      · exact sub_nonpos.mpr
          ((hbarrier (x t) (positiveSimplex_subset_simplex (hmem t ht.le)) hxp hbt).le)
  refine ⟨hanti, ?_⟩
  have hkl_tend0 : Tendsto (fun t ↦ relativeEntropy p (x t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnone
    push Not at hnone
    have hge_all : ∀ t ≥ 0, ε ≤ relativeEntropy p (x t) := fun t ht ↦ by
      obtain ⟨s, hst, hs_gt⟩ := hnone t
      have hs_abs : ε ≤ |relativeEntropy p (x s)| := by
        simpa [Real.dist_eq, sub_zero] using hs_gt
      have hs_nn : 0 ≤ relativeEntropy p (x s) :=
        relativeEntropy_nonneg_of_mem hp.1 (hmem s (ht.trans hst))
      rw [abs_of_nonneg hs_nn] at hs_abs
      exact hs_abs.trans (hanti ht (ht.trans hst) hst)
    have hcont_at_p := continuousAt_relativeEntropy_self hp.1
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.continuousAt_iff.mp hcont_at_p ε hε
    let ρ := min ρ₀ (δ / 2)
    have hρ_pos : 0 < ρ := lt_min hρ₀_pos (by linarith)
    have hdist_ge : ∀ t ≥ 0, ρ ≤ dist (x t) p := fun t ht ↦ by
      by_contra hlt
      have hlt0 : dist (x t) p < ρ₀ := (not_le.mp hlt).trans_le (min_le_left _ _)
      have hkl_lt := hρ₀ hlt0
      rw [relativeEntropy_self, Real.dist_eq, sub_zero,
        abs_of_nonneg (relativeEntropy_nonneg_of_mem hp.1 (hmem t ht))] at hkl_lt
      linarith [hge_all t ht]
    let K : Set (ι → ℝ) := simplex ι ∩ {q | ρ ≤ dist q p ∧ dist q p ≤ δ / 2}
    have hK_comp : IsCompact K := by
      refine isCompact_simplex.inter_right ((isClosed_le continuous_const
        (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    let g : (ι → ℝ) → ℝ :=
      fun q ↦ symmetricExpectedPayoff A p q - symmetricExpectedPayoff A q q
    have hg_cont : Continuous g := by
      have h1 : Continuous (fun q ↦ symmetricExpectedPayoff A p q) :=
        continuous_finsetSum univ fun i _ ↦ continuous_finsetSum univ fun j _ ↦
          continuous_const.mul (continuous_apply j)
      have h2 : Continuous (fun q ↦ symmetricExpectedPayoff A q q) :=
        continuous_finsetSum univ fun i _ ↦ continuous_finsetSum univ fun j _ ↦
          ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
      exact h1.sub h2
    by_cases hK_ne : K.Nonempty
    · obtain ⟨q₀, hq₀K, hq₀_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
      have hq₀_ne : q₀ ≠ p := fun hpeq ↦ by
        have hdp := hq₀K.2.1
        rw [hpeq, dist_self] at hdp
        linarith
      have hm_pos : 0 < g q₀ :=
        sub_pos.mpr (hbarrier q₀ hq₀K.1 hq₀_ne (hq₀K.2.2.trans_lt (by linarith)))
      let m := g q₀
      let T : ℝ := (relativeEntropy p (x 0) + 1) / m
      have hT_nonneg : 0 ≤ T := by
        have h0 := relativeEntropy_nonneg_of_mem hp.1 (hmem 0 le_rfl)
        positivity
      have hlin_anti : AntitoneOn (fun s ↦ relativeEntropy p (x s) + m * s) (Ici 0) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        · intro s hs
          exact ((hderiv_kl s hs).add
            ((hasDerivWithinAt_id s (Ici 0)).const_mul m)).continuousWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          exact ((hderiv_kl s hs.le).add
            ((hasDerivWithinAt_id s (Ici 0)).const_mul m)).mono interior_subset
        · intro s hs
          rw [interior_Ici] at hs
          have hsK : x s ∈ K :=
            ⟨positiveSimplex_subset_simplex (hmem s hs.le),
              hdist_ge s hs.le, (hball_all s hs.le).le⟩
          have hgs : m ≤ g (x s) := hq₀_min hsK
          have hderiv_s :
              symmetricExpectedPayoff A (x s) (x s) -
                symmetricExpectedPayoff A p (x s) + m ≤ 0 := by
            dsimp only [g, m] at hgs
            linarith
          simpa only [mul_one] using hderiv_s
      have hdrop := hlin_anti (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) hT_nonneg hT_nonneg
      have hval : relativeEntropy p (x T) ≤ -1 := by
        have hprod : m * T = relativeEntropy p (x 0) + 1 := by
          dsimp [T]
          exact mul_div_cancel₀ _ hm_pos.ne'
        linarith [hdrop]
      linarith [relativeEntropy_nonneg_of_mem hp.1 (hmem T hT_nonneg)]
    · have h0_mem : x 0 ∈ K :=
        ⟨positiveSimplex_subset_simplex (hmem 0 le_rfl), hdist_ge 0 le_rfl,
          (hball_all 0 le_rfl).le⟩
      exact hK_ne ⟨x 0, h0_mem⟩
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have heps2 : 0 < (ε / 2) ^ 2 / 4 := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hkl_tend0 ((ε / 2) ^ 2 / 4) heps2
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have ht_T₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hkl_lt := hT₀ t ht_T₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (relativeEntropy_nonneg_of_mem hp.1 (hmem t ht_nonneg))] at hkl_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hpi : ∀ i, |x t i - p i| ≤ ε / 2 := fun i ↦ by
    have hsq : (x t i - p i) ^ 2 ≤ (ε / 2) ^ 2 := by
      have h4 := sq_sub_le_four_mul_relativeEntropy hp.1 (hmem t ht_nonneg) i
      linarith [show (x t i - p i) ^ 2 = (p i - x t i) ^ 2 by ring]
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((x t i - p i) ^ 2)
        ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  exact ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ ε / 2)).mpr hpi).trans_lt (by linarith)

end ESSStability

section ReplicatorMutatorConvergence

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Stationary existence and interior positivity for replicator–mutator dynamics (`11.19`).**
Every continuous payoff field with strictly positive mutation kernel `Q` and mutation rate `μ > 0`
admits a strictly interior stationary distribution `p* ∈ positiveSimplex ι` ([hofbauer1998],
[komarova2004]). -/
@[main_result, cite hofbauer1998 "Replicator-mutator stationary existence" (relation := exact),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := subsequential)]
theorem replicatorMutator_stationary_exists_and_interior (v : (ι → ℝ) → ι → ℝ)
    (hv : Continuous v) {Q : ι → ι → ℝ} (hQ : ∀ i, Q i ∈ simplex ι)
    (hQpos : ∀ j i, 0 < Q j i) {μ : ℝ} (hμ : 0 < μ) :
    ∃ p ∈ positiveSimplex ι, replicatorMutatorField v Q μ p = 0 := by
  obtain ⟨p, hp, hstat⟩ := exists_stationary_replicatorMutator v hv Q hQ hμ.le
  exact ⟨p, replicatorMutatorStationary_mem_positiveSimplex v hQpos hμ hp hstat, hstat⟩

/-- **Global KL convergence of replicator–mutator dynamics in stable population games (`11.19`).**
For any stable population game `v`, mutation target `q ∈ positiveSimplex ι` (`Q j i = q i`),
rate `μ > 0`, and interior stationary distribution `p* ∈ positiveSimplex ι`, every interior
trajectory has nonincreasing `relativeEntropy p* (x t)` and converges to `p*` ([hofbauer1998]).

This differs from [hofbauer1998] by deriving global KL Lyapunov descent and convergence directly
for arbitrary stable population games under positive constant-target mutation. -/
@[main_result, cite hofbauer1998 "Replicator-mutator convergence in stable games"
    (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem replicatorMutator_stable_converges {v : (ι → ℝ) → ι → ℝ}
    (hv : IsStablePopulationGame v) {q : ι → ℝ} (hq : q ∈ positiveSimplex ι) {μ : ℝ} (hμ : 0 < μ)
    {p : ι → ℝ} (hp : p ∈ positiveSimplex ι)
    (hstat : replicatorMutatorField v (fun _ ↦ q) μ p = 0)
    {x : ℝ → ι → ℝ} (hmem : ∀ t ≥ 0, x t ∈ positiveSimplex ι)
    (hderiv : ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ x s i)
      (replicatorMutatorField v (fun _ ↦ q) μ (x t) i) (Ici 0) t) :
    AntitoneOn (fun t ↦ relativeEntropy p (x t)) (Ici 0) ∧
      Tendsto x atTop (𝓝 p) := by
  let qmin : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  have hqmin_pos : 0 < qmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hq.1 i
  have hqmin_le (i : ι) : qmin ≤ q i := Finset.inf'_le q (mem_univ i)
  have hderiv_kl : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ relativeEntropy p (x s))
      ((∑ i, (x t i - p i) * (v (x t) i - v p i)) -
        μ * ∑ i, q i * (p i - x t i) ^ 2 / (x t i * p i)) (Ici 0) t := by
    intro t ht
    have hps := positiveSimplex_subset_simplex hp
    have hxs := positiveSimplex_subset_simplex (hmem t ht)
    have hq_simp : q ∈ simplex ι := positiveSimplex_subset_simplex hq
    have hstat_eq (i : ι) :
        v p i - ∑ j, p j * v p j + μ * (q i / p i - 1) = 0 := by
      have hi := congr_fun hstat i
      have hp_pos : p i ≠ 0 := (hp.1 i).ne'
      simp only [replicatorMutatorField, Pi.zero_apply, ← sum_mul, hps.2, one_mul] at hi
      have hdiv := congrArg (· / p i) hi
      rw [zero_div] at hdiv
      rw [← hdiv]
      field_simp [hp_pos]
    have heq : (fun s ↦ relativeEntropy p (x s)) =
        fun s ↦ ∑ i, (p i * Real.log (p i) - p i * Real.log (x s i)) := by
      funext s
      simp only [relativeEntropy, mul_sub]
    have hterm (i : ι) : HasDerivWithinAt (fun s ↦ p i * Real.log (p i) - p i * Real.log (x s i))
        (-(p i * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)))) (Ici 0) t := by
      have hx_ne : x t i ≠ 0 := ((hmem t ht).1 i).ne'
      have hlog : HasDerivWithinAt (fun s ↦ Real.log (x s i))
          ((replicatorMutatorField v (fun _ ↦ q) μ (x t) i) / x t i) (Ici 0) t :=
        (hderiv t ht i).log hx_ne
      have hmul := (hasDerivWithinAt_const t (Ici 0) (p i * Real.log (p i))).sub
        (hlog.const_mul (p i))
      refine hmul.congr_deriv ?_
      simp only [replicatorMutatorField, ← sum_mul, hxs.2, one_mul, zero_sub]
      field_simp [hx_ne]
    have hsum_deriv :
        ∑ i, -(p i * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1))) =
          (∑ i, (x t i - p i) * (v (x t) i - v p i)) -
            μ * ∑ i, q i * (p i - x t i) ^ 2 / (x t i * p i) := by
      have h0x : ∑ i, x t i * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)) = 0 := by
        have hfx : ∑ i, replicatorMutatorField v (fun _ ↦ q) μ (x t) i = 0 :=
          sum_replicatorMutatorField_eq_zero v (fun _ ↦ q) (fun _ ↦ hq_simp) μ hxs
        rw [← hfx]
        refine sum_congr rfl fun i _ ↦ ?_
        have hx_ne : x t i ≠ 0 := ((hmem t ht).1 i).ne'
        simp only [replicatorMutatorField, ← sum_mul, hxs.2, one_mul]
        field_simp [hx_ne]
      have h0p : ∑ i, (p i - x t i) * (v p i - ∑ j, p j * v p j + μ * (q i / p i - 1)) = 0 :=
        sum_eq_zero fun i _ ↦ by rw [hstat_eq i, mul_zero]
      have havg_x : ∑ i, (p i - x t i) * (∑ j, x t j * v (x t) j) = 0 := by
        rw [← sum_mul, sum_sub_distrib, hps.2, hxs.2, sub_self, zero_mul]
      have havg_p : ∑ i, (p i - x t i) * (∑ j, p j * v p j) = 0 := by
        rw [← sum_mul, sum_sub_distrib, hps.2, hxs.2, sub_self, zero_mul]
      have hmain :
          ∑ i, -(p i * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1))) =
            ∑ i, -(p i - x t i) * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)) := by
        linarith [show ∑ i, -(p i - x t i) *
            (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)) =
            (∑ i, -(p i * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)))) +
              ∑ i, x t i * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)) by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ ↦ by ring]
      rw [hmain]
      have hsplit :
          ∑ i, -(p i - x t i) * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)) =
            (∑ i, -(p i - x t i) * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1))) +
              ∑ i, (p i - x t i) * (v p i - ∑ j, p j * v p j + μ * (q i / p i - 1)) := by
        linarith [h0p]
      rw [hsplit, ← sum_add_distrib]
      have hstep1 :
          ∑ i, (-(p i - x t i) * (v (x t) i - ∑ j, x t j * v (x t) j + μ * (q i / x t i - 1)) +
              (p i - x t i) * (v p i - ∑ j, p j * v p j + μ * (q i / p i - 1))) =
            (∑ i, (x t i - p i) * (v (x t) i - v p i)) +
              (∑ i, (p i - x t i) * (∑ j, x t j * v (x t) j)) -
              (∑ i, (p i - x t i) * (∑ j, p j * v p j)) -
              μ * ∑ i, q i * (p i - x t i) ^ 2 / (x t i * p i) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        have hx_ne : x t i ≠ 0 := ((hmem t ht).1 i).ne'
        have hp_ne : p i ≠ 0 := (hp.1 i).ne'
        field_simp [hx_ne, hp_ne]
        ring
      rw [hstep1, havg_x, havg_p, add_zero, sub_zero]
    rw [heq]
    simpa only [hsum_deriv] using HasDerivWithinAt.fun_sum (u := univ) (fun i _ ↦ hterm i)
  have hderiv_le : ∀ t ≥ 0,
      (∑ i, (x t i - p i) * (v (x t) i - v p i)) -
        μ * ∑ i, q i * (p i - x t i) ^ 2 / (x t i * p i) ≤
      -(μ * qmin) * ∑ i, (p i - x t i) ^ 2 := fun t ht ↦ by
    have hst := hv (positiveSimplex_subset_simplex (hmem t ht)) (positiveSimplex_subset_simplex hp)
    have hmut : μ * qmin * ∑ i, (p i - x t i) ^ 2 ≤
        μ * ∑ i, q i * (p i - x t i) ^ 2 / (x t i * p i) := by
      calc μ * qmin * ∑ i, (p i - x t i) ^ 2
          = ∑ i, μ * (qmin * (p i - x t i) ^ 2) := by rw [mul_assoc, mul_sum, mul_sum]
        _ ≤ ∑ i, μ * (q i * (p i - x t i) ^ 2 / (x t i * p i)) := by
            refine sum_le_sum fun i _ ↦ ?_
            have hx_pos : 0 < x t i := (hmem t ht).1 i
            have hp_pos : 0 < p i := hp.1 i
            have hx_le1 : x t i ≤ 1 :=
              le_one_of_mem_simplex (positiveSimplex_subset_simplex (hmem t ht)) i
            have hp_le1 : p i ≤ 1 :=
              le_one_of_mem_simplex (positiveSimplex_subset_simplex hp) i
            have hprod_le1 : x t i * p i ≤ 1 :=
              (mul_le_mul_of_nonneg_right hx_le1 hp_pos.le).trans (by linarith)
            have hinv_ge1 : 1 ≤ (x t i * p i)⁻¹ :=
              one_le_inv₀ (mul_pos hx_pos hp_pos) |>.mpr hprod_le1
            have h1 : qmin * (p i - x t i) ^ 2 ≤ q i * (p i - x t i) ^ 2 :=
              mul_le_mul_of_nonneg_right (hqmin_le i) (sq_nonneg _)
            have h2 : q i * (p i - x t i) ^ 2 ≤ q i * (p i - x t i) ^ 2 / (x t i * p i) := by
              rw [div_eq_mul_inv]
              exact le_mul_of_one_le_right (mul_nonneg (hq.1 i).le (sq_nonneg _)) hinv_ge1
            exact mul_le_mul_of_nonneg_left (h1.trans h2) hμ.le
        _ = μ * ∑ i, q i * (p i - x t i) ^ 2 / (x t i * p i) := (mul_sum _ _ _).symm
    linarith
  have hanti : AntitoneOn (fun t ↦ relativeEntropy p (x t)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · intro t ht; exact (hderiv_kl t ht).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv_kl t ht.le).mono interior_subset
    · intro t ht
      rw [interior_Ici] at ht
      have hle := hderiv_le t ht.le
      have hnn : 0 ≤ μ * qmin * ∑ i, (p i - x t i) ^ 2 :=
        mul_nonneg (mul_nonneg hμ.le hqmin_pos.le) (sum_nonneg fun i _ ↦ sq_nonneg _)
      linarith
  refine ⟨hanti, ?_⟩
  have hkl_tend0 : Tendsto (fun t ↦ relativeEntropy p (x t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnone
    push Not at hnone
    have hge_all : ∀ t ≥ 0, ε ≤ relativeEntropy p (x t) := fun t ht ↦ by
      obtain ⟨s, hst, hs_gt⟩ := hnone t
      have hs_abs : ε ≤ |relativeEntropy p (x s)| := by
        simpa [Real.dist_eq, sub_zero] using hs_gt
      have hs_nn : 0 ≤ relativeEntropy p (x s) :=
        relativeEntropy_nonneg_of_mem (positiveSimplex_subset_simplex hp) (hmem s (ht.trans hst))
      rw [abs_of_nonneg hs_nn] at hs_abs
      exact hs_abs.trans (hanti ht (ht.trans hst) hst)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp
      (continuousAt_relativeEntropy_self (positiveSimplex_subset_simplex hp)) ε hε
    have hsum_ge : ∀ t ≥ 0, ρ ^ 2 ≤ ∑ i, (p i - x t i) ^ 2 := fun t ht ↦ by
      have hdist_ge : ρ ≤ dist (x t) p := by
        by_contra hlt
        have hkl_lt := hρ (not_le.mp hlt)
        rw [relativeEntropy_self, Real.dist_eq, sub_zero, abs_of_nonneg
          (relativeEntropy_nonneg_of_mem (positiveSimplex_subset_simplex hp) (hmem t ht))]
          at hkl_lt
        linarith [hge_all t ht]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, ρ ≤ |p i₀ - x t i₀| := by
        by_contra hnone_i
        push Not at hnone_i
        have hlt_pi : dist (x t) p < ρ := (dist_pi_lt_iff hρ_pos).mpr fun i ↦ by
          simpa only [Real.dist_eq, abs_sub_comm] using hnone_i i
        linarith
      have hsq_le : ρ ^ 2 ≤ (p i₀ - x t i₀) ^ 2 := by
        rw [← sq_abs (p i₀ - x t i₀)]
        exact pow_le_pow_left₀ hρ_pos.le hi₀ 2
      exact hsq_le.trans (single_le_sum (fun i _ ↦ sq_nonneg (p i - x t i)) (mem_univ i₀))
    let m : ℝ := μ * qmin * ρ ^ 2
    have hm_pos : 0 < m := by positivity
    let T : ℝ := (relativeEntropy p (x 0) + 1) / m
    have hT_nonneg : 0 ≤ T := by
      have h0 := relativeEntropy_nonneg_of_mem (positiveSimplex_subset_simplex hp) (hmem 0 le_rfl)
      positivity
    have hlin_anti : AntitoneOn (fun s ↦ relativeEntropy p (x s) + m * s) (Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      · intro s hs
        exact ((hderiv_kl s hs).add
          ((hasDerivWithinAt_id s (Ici 0)).const_mul m)).continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        exact ((hderiv_kl s hs.le).add
          ((hasDerivWithinAt_id s (Ici 0)).const_mul m)).mono interior_subset
      · intro s hs
        rw [interior_Ici] at hs
        have h1 := hderiv_le s hs.le
        have h2 := mul_le_mul_of_nonneg_left (hsum_ge s hs.le) (mul_nonneg hμ.le hqmin_pos.le)
        dsimp only [m]
        linarith
    have hdrop := hlin_anti (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) hT_nonneg hT_nonneg
    have hval : relativeEntropy p (x T) ≤ -1 := by
      have hprod : m * T = relativeEntropy p (x 0) + 1 := by
        dsimp [T]
        field_simp [hm_pos.ne']
      linarith [hdrop]
    linarith [relativeEntropy_nonneg_of_mem (positiveSimplex_subset_simplex hp) (hmem T hT_nonneg)]
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have heps2 : 0 < (ε / 2) ^ 2 / 4 := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hkl_tend0 ((ε / 2) ^ 2 / 4) heps2
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have ht_T₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hkl_lt := hT₀ t ht_T₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (relativeEntropy_nonneg_of_mem
    (positiveSimplex_subset_simplex hp) (hmem t ht_nonneg))] at hkl_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hpi : ∀ i, |x t i - p i| ≤ ε / 2 := fun i ↦ by
    have hsq : (x t i - p i) ^ 2 ≤ (ε / 2) ^ 2 := by
      have h4 := sq_sub_le_four_mul_relativeEntropy (positiveSimplex_subset_simplex hp)
        (hmem t ht_nonneg) i
      linarith [show (x t i - p i) ^ 2 = (p i - x t i) ^ 2 by ring]
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((x t i - p i) ^ 2)
        ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  exact ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ ε / 2)).mpr hpi).trans_lt (by linarith)

end ReplicatorMutatorConvergence

section StochasticReplicatorConvergence

/-- **Whole-time invasion probability bound for dominated stochastic replicator (`11.20`).**
For the constructed global log-odds Wiener SDE `dZ_t = (a(sigmoid Z_t) - noiseBias) dt + σ dW_t`,
if `a p - noiseBias ≤ -δ < 0` uniformly, then for `0 < α ≤ 2 δ / (σ² + 1)` and any initial share
`p₀ ∈ (0, 1)` and upper threshold `θ ∈ (0, 1)`, the entire half-line invasion probability satisfies
`P(∃ t : ℝ≥0, θ ≤ sigmoid (Z_t)) ≤ sigmoid (α * logit p₀) / sigmoid (α * logit θ)`
([fudenberg1992], [imhof2005]).

This differs from [fudenberg1992] by constructing the global predictable log-odds Wiener solution
and deriving an explicit whole-half-line exit probability via a bounded `C²` sigmoid generator. -/
@[main_result, cite fudenberg1992 "Stochastic replicator dominance and extinction"
    (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := highProbability)]
theorem stochasticReplicator_dominance_invasion_bound {a : ℝ → ℝ} {La : ℝ≥0}
    (ha : LipschitzWith La a) {noiseBias δ σ α p₀ θ : ℝ}
    (hdom : ∀ p, a p - noiseBias ≤ -δ) (_hδ : 0 < δ)
    (hα_pos : 0 < α) (hα_le : α ≤ 2 * δ / (σ ^ 2 + 1))
    (_hp₀0 : 0 < p₀) (_hp₀1 : p₀ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Z : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (stochasticReplicatorDrift a noiseBias) (fun _ ↦ σ) (logit p₀) Z ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ sigmoid (Z t ω))) ∧
      wienerMeasure.real {ω | ∃ t : ℝ≥0, θ ≤ sigmoid (Z t ω)} ≤
        sigmoid (α * logit p₀) / sigmoid (α * logit θ) := by
  have hb := lipschitzWith_stochasticReplicatorDrift ha noiseBias
  have hσ : LipschitzWith 0 (fun _ : ℝ ↦ σ) := LipschitzWith.const σ
  obtain ⟨Z, hZ, hZcont, _⟩ := exists_unique_global_wiener_lipschitz_sde hb hσ (logit p₀)
  have hG : ∀ z, scalarDiffusionGenerator (stochasticReplicatorDrift a noiseBias) (fun _ ↦ σ)
      (fun x ↦ α * sigmoid (α * x) * (1 - sigmoid (α * x)))
      (fun x ↦ α ^ 2 * sigmoid (α * x) * (1 - sigmoid (α * x)) * (1 - 2 * sigmoid (α * x)))
      z ≤ 0 := fun z ↦ by
    unfold scalarDiffusionGenerator
    have hs_pos := sigmoid_pos (α * z)
    have h1s_pos : 0 < 1 - sigmoid (α * z) := sub_pos.mpr (sigmoid_lt_one (α * z))
    have hfac : 0 ≤ α * sigmoid (α * z) * (1 - sigmoid (α * z)) :=
      mul_nonneg (mul_nonneg hα_pos.le hs_pos.le) h1s_pos.le
    have hid :
        (α * sigmoid (α * z) * (1 - sigmoid (α * z))) *
          stochasticReplicatorDrift a noiseBias z +
          1 / 2 * ((α ^ 2 * sigmoid (α * z) * (1 - sigmoid (α * z)) *
            (1 - 2 * sigmoid (α * z))) * σ ^ 2) =
          (α * sigmoid (α * z) * (1 - sigmoid (α * z))) *
            (stochasticReplicatorDrift a noiseBias z +
              1 / 2 * α * σ ^ 2 * (1 - 2 * sigmoid (α * z))) := by ring
    rw [hid]
    have hbr : stochasticReplicatorDrift a noiseBias z +
        1 / 2 * α * σ ^ 2 * (1 - 2 * sigmoid (α * z)) ≤ 0 := by
      have hdrift : stochasticReplicatorDrift a noiseBias z ≤ -δ := hdom (sigmoid z)
      have h12 : 1 - 2 * sigmoid (α * z) ≤ 1 := by linarith [hs_pos]
      have hquad : 1 / 2 * α * σ ^ 2 * (1 - 2 * sigmoid (α * z)) ≤ 1 / 2 * α * (σ ^ 2 + 1) := by
        have hle1 : 1 / 2 * α * σ ^ 2 * (1 - 2 * sigmoid (α * z)) ≤ 1 / 2 * α * σ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
        linarith [show (0 : ℝ) ≤ 1 / 2 * α by positivity]
      have hmul_α : α * (σ ^ 2 + 1) ≤ 2 * δ := (le_div_iff₀ (by positivity)).mp hα_le
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hfac hbr
  have hmax := hZ.lyapunov_maximal_le hb
    (hasDerivAt_stochasticDominanceLyapunov α)
    (hasDerivAt_stochasticDominanceLyapunov_deriv α)
    (by
      have hs_cont : Continuous (fun x ↦ sigmoid (α * x)) :=
        lipschitzWith_sigmoid.continuous.comp (continuous_const.mul continuous_id)
      exact ((continuous_const.mul hs_cont).mul (continuous_const.sub hs_cont)).mul
        (continuous_const.sub (continuous_const.mul hs_cont)))
    (stochasticDominanceLyapunov_deriv_abs_le hα_pos.le)
    (stochasticDominanceLyapunov_secondDeriv_abs_le α)
    (fun z ↦ (stochasticDominanceLyapunov_bounds α z).1)
    hG
    (sigmoid_pos (α * logit θ))
  refine ⟨Z, hZ, hZcont.mono fun ω hω ↦ lipschitzWith_sigmoid.continuous.comp hω, ?_⟩
  have hsub : {ω | ∃ t : ℝ≥0, θ ≤ sigmoid (Z t ω)} ⊆
      {ω | ∃ t : ℝ≥0, sigmoid (α * logit θ) ≤ stochasticDominanceLyapunov α (Z t ω)} := by
    rintro ω ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hlog_le : logit θ ≤ Z t ω := by
      by_contra hlt
      push Not at hlt
      have hs_lt : sigmoid (Z t ω) < sigmoid (logit θ) := by
        rw [← sub_pos]
        obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope sigmoid _ hlt
          lipschitzWith_sigmoid.continuous.continuousOn (fun y _ ↦ hasDerivAt_sigmoid y)
        have hcpos : 0 < sigmoid c * (1 - sigmoid c) :=
          mul_pos (sigmoid_pos c) (sub_pos.mpr (sigmoid_lt_one c))
        have hden : 0 < logit θ - Z t ω := sub_pos.mpr hlt
        rw [eq_div_iff hden.ne'] at hce
        linarith [mul_pos hcpos hden]
      rw [sigmoid_logit hθ0 hθ1] at hs_lt
      linarith
    have hm_le : α * logit θ ≤ α * Z t ω := mul_le_mul_of_nonneg_left hlog_le hα_pos.le
    rcases eq_or_lt_of_le hm_le with heq | hlt
    · simp [stochasticDominanceLyapunov, heq]
    · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope sigmoid _ hlt
        lipschitzWith_sigmoid.continuous.continuousOn (fun y _ ↦ hasDerivAt_sigmoid y)
      have hcpos : 0 < sigmoid c * (1 - sigmoid c) :=
        mul_pos (sigmoid_pos c) (sub_pos.mpr (sigmoid_lt_one c))
      have hden : 0 < α * Z t ω - α * logit θ := sub_pos.mpr hlt
      rw [eq_div_iff hden.ne'] at hce
      dsimp [stochasticDominanceLyapunov]
      linarith [mul_pos hcpos hden]
  exact (measureReal_mono hsub).trans hmax

/-- **Almost-sure convergence of equilibrium-centered stochastic replicator dynamics (`11.20`).**
For log-odds deviations `dZ_t = -a Z_t dt + c Z_t dW_t` satisfying `c² < 2 a`, the constructed
stochastic strategy share `X_t = sigmoid (logit p* + Z_t)` converges almost surely over the whole
half-line to the interior equilibrium `p* ∈ (0, 1)` ([fudenberg1992], [imhof2005]).

This differs from [imhof2005] by pulling back the constructed global linear Wiener attraction
law through the logistic diffeomorphism on the full probability space. -/
@[main_result, cite imhof2005 "Stochastic replicator almost-sure interior convergence"
    (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := almostSure)]
theorem stochasticReplicator_equilibrium_almost_sure_convergence {a c pStar p₀ : ℝ}
    (hc : c ^ 2 < 2 * a) (hpStar0 : 0 < pStar) (hpStar1 : pStar < 1)
    (_hp0 : 0 < p₀) (_hp1 : p₀ < 1) :
    ∃ Z : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) (logit p₀ - logit pStar) Z ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ sigmoid (logit pStar + Z t ω))) ∧
      (∀ᵐ ω ∂wienerMeasure,
        Tendsto (fun t : ℝ≥0 ↦ sigmoid (logit pStar + Z t ω)) atTop (𝓝 pStar)) := by
  obtain ⟨Z, hZ, hcont, hae, _⟩ :=
    exists_global_wiener_linear_attracting hc (logit p₀ - logit pStar)
  refine ⟨Z, hZ, hcont.mono fun ω hω ↦ lipschitzWith_sigmoid.continuous.comp
    (continuous_const.add hω), ?_⟩
  filter_upwards [hae] with ω hω
  have hadd : Tendsto (fun t : ℝ≥0 ↦ logit pStar + Z t ω) atTop (𝓝 (logit pStar + 0)) :=
    tendsto_const_nhds.add hω
  rw [add_zero] at hadd
  have hsig : Tendsto (fun t : ℝ≥0 ↦ sigmoid (logit pStar + Z t ω)) atTop
      (𝓝 (sigmoid (logit pStar))) :=
    lipschitzWith_sigmoid.continuous.continuousAt.tendsto.comp hadd
  rwa [sigmoid_logit hpStar0 hpStar1] at hsig

end StochasticReplicatorConvergence

section HarmonicRecurrence

/-- **Poincaré recurrence of skew-symmetric linear harmonic flows (`11.21`).** On any
finite-dimensional real inner product space `E`, every skew-symmetric harmonic operator `J`
(`⟪x, J x⟫ = 0`) generates a volume-preserving flow `skewLinearFlow J` that returns almost every
point inside any ball `closedBall 0 R` arbitrarily close to itself at unbounded future times
([legacci2024], [mertikopoulos2018]).

This differs from [legacci2024] by proving exact Haar/volume preservation directly for
arbitrary skew-symmetric linear operators on any finite-dimensional real inner product space. -/
@[main_result, cite legacci2024 "Poincare recurrence of harmonic game flows" (relation := adapted),
  convergence (problem := harmonic) (algorithm := mirrorFlow) (mode := nonConvergence)]
theorem skewHarmonic_flow_poincare_recurrence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    {J : E →L[ℝ] E} (hJ : IsSkewHarmonicOperator J) {h R : ℝ} (hh : 0 < h) :
    ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : E) R)),
      ∀ s ∈ 𝓝 x, ∃ᶠ t : ℝ in atTop, skewLinearFlow J t x ∈ s := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact (skewLinearFlow J).poincare_recurrence hh
    (skewLinearFlow_measurePreserving_closedBall hJ h R)

/-- **Poincaré recurrence of nonlinear harmonic-game FTRL flows (`11.21`).** Given a harmonic game
`IsHarmonicFor ℓ m q` (`m > 0`, `q ∈ positiveSimplex`) and a global volume-preserving FTRL
score flow `φ : Flow ℝ (∀ i, A i → ℝ)` whose trajectories satisfy the FTRL score ODE and
preserve zero-sum scores, weighted KL conservation (`relativeEntropy_conserved`) turns
`harmonicKLSublevel m q C` into a bounded invariant finite-measure domain on which `φ` is
almost-everywhere Poincaré recurrent ([legacci2024], [mertikopoulos2018]).

This differs from [legacci2024] by coupling `IsHarmonicFor.relativeEntropy_conserved` with a
constructive `L^∞` bound on zero-sum score sublevel sets and `Flow.poincare_recurrence`. -/
@[main_result,
  cite legacci2024 "Theorem 1 (Harmonic FTRL Poincare recurrence)" (relation := adapted),
  convergence (problem := harmonic) (algorithm := followTheRegularizedLeader)
    (mode := nonConvergence)]
theorem harmonicFTRL_kl_sublevel_poincare_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Nonempty (A i)] {ℓ : ι → (∀ j, A j) → ℝ} {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {q : ∀ i, A i → ℝ} (hq : ∀ i, q i ∈ positiveSimplex (A i))
    (hharm : IsHarmonicFor ℓ m q)
    (φ : Flow ℝ (∀ i, A i → ℝ))
    (hode : ∀ y₀ i t, 0 ≤ t → HasDerivWithinAt (fun s ↦ φ s y₀ i)
      (-lossVector ℓ i (fun k ↦ softmax (φ t y₀ k))) (Ici 0) t)
    (hsum0 : ∀ y₀ t, (∀ i, ∑ a, y₀ i a = 0) → ∀ i, ∑ a, φ t y₀ i a = 0)
    {h C : ℝ} (hh : 0 < h)
    (hvol : MeasurePreserving (φ h) volume volume) :
    ∀ᵐ y ∂(volume.restrict (harmonicKLSublevel m q C)),
      ∀ s ∈ 𝓝 y, ∃ᶠ t : ℝ in atTop, φ t y ∈ s := by
  obtain ⟨R, _, hR⟩ := harmonicKLSublevel_bounded hm hq C
  have hsub_ball : harmonicKLSublevel m q C ⊆ Metric.closedBall (0 : ∀ i, A i → ℝ) R :=
    fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR y hy
  have hfin : IsFiniteMeasure (volume.restrict (harmonicKLSublevel m q C)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsub_ball).trans_lt measure_closedBall_lt_top⟩
  have hcons : ∀ y₀, ∀ t ≥ 0,
      ∑ i, m i * relativeEntropy (q i) (softmax (φ t y₀ i)) =
        ∑ i, m i * relativeEntropy (q i) (softmax (y₀ i)) := fun y₀ t ht ↦ by
    let sp (i : ι) : (A i → ℝ) →L[ℝ] StrongDual ℝ (A i → ℝ) :=
      ∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a)
    have hsp_eq (i : ι) (g : A i → ℝ) : sp i g = simplexPairing g := by
      ext v
      simp only [sp, simplexPairing, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul]
    let y : (i : ι) → ℝ → StrongDual ℝ (A i → ℝ) := fun i s ↦ simplexPairing (φ s y₀ i)
    have hy_deriv : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i)
        (-simplexPairing (lossVector ℓ i (entropicProfile y t))) (Ici 0) t := fun i t ht ↦ by
      have hent : entropicProfile y t = fun k ↦ softmax (φ t y₀ k) := by
        funext k a
        simp [entropicProfile, entropyMirrorMap, y, simplexScore, simplexPairing_apply,
          Pi.single_apply]
      rw [hent, ← hsp_eq i]
      have hcomp := (sp i).hasFDerivAt.comp_hasDerivWithinAt t (hode y₀ i t ht)
      have hcomp' : HasDerivWithinAt (fun s ↦ (sp i) (φ s y₀ i))
          (-(sp i) (lossVector ℓ i (fun k ↦ softmax (φ t y₀ k)))) (Ici 0) t :=
        hcomp.congr_deriv (map_neg (sp i) _)
      exact hcomp'.congr (fun s _ ↦ (hsp_eq i (φ s y₀ i)).symm) (hsp_eq i (φ t y₀ i)).symm
    have hc := hharm.relativeEntropy_conserved (fun i ↦ positiveSimplex_subset_simplex (hq i))
      hy_deriv ht
    have hent_eq (s : ℝ) : ∀ i, entropicProfile y s i = softmax (φ s y₀ i) := fun i ↦ by
      funext a
      simp [entropicProfile, entropyMirrorMap, y, simplexScore, simplexPairing_apply,
        Pi.single_apply]
    simpa only [hent_eq t, hent_eq 0, φ.map_zero'] using hc
  have hpre : φ h ⁻¹' harmonicKLSublevel m q C = harmonicKLSublevel m q C := by
    ext y
    constructor
    · intro ⟨hy0, hyC⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hback := hsum0 (φ h y) (-h) hy0 i
        have hzero : φ (-h) (φ h y) = y := by
          rw [← φ.map_add, neg_add_cancel, φ.map_zero']
        simpa [hzero] using hback
      · have hc := hcons y h hh.le
        linarith
    · intro ⟨hy0, hyC⟩
      refine ⟨hsum0 y h hy0, ?_⟩
      have hc := hcons y h hh.le
      linarith
  have hmp : MeasurePreserving (φ h)
      (volume.restrict (harmonicKLSublevel m q C))
      (volume.restrict (harmonicKLSublevel m q C)) := by
    refine ⟨hvol.measurable, ?_⟩
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map hvol.measurable (measurableSet_harmonicKLSublevel m q C),
      hvol.map_eq]
  exact φ.poincare_recurrence hh hmp

end HarmonicRecurrence

end OptimizationDynamics.Game
